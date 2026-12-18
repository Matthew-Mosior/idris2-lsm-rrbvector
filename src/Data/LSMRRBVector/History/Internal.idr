||| Recoverable publication protocol for the optional historical vector
module Data.LSMRRBVector.History.Internal

import public Data.LSMRRBVector.History.Queue
import Data.LSMRRBVector.History.Replay
import Data.LSMRRBVector.Internal as Core
import Data.RRBVector
import Data.RRBVector.Internal
import Data.Linear.Ref1
import Data.SortedMap
import Data.SnocList
import Data.List
import Data.Maybe
import Control.Monad.Elin
import Syntax.T1
import System.Posix.Timer
import System.Posix.Timer.Prim

%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Ops.infixl.(|>)
%default total

||| An immutable value snapshot with its logical publication generation.
|||
public export
record LiveSnapshot a where
  constructor MkLiveSnapshot
  ||| Monotonic logical publication identifier.
  |||
  generation : PublicationVersion
  ||| Ordinary persistent value vector, without embedded identities.
  |||
  tree : RRBVector a

||| Buffered writer state that survives rotation.
|||
record WriterBuffer a where
  constructor MkWriterBuffer
  ||| Next sequence number for this writer.
  |||
  sequence : Nat
  ||| Active append-efficient mutation log.
  |||
  entries : SnocList (Entry a)

||| A rotated input batch retained before sorting or replay begins.
|||
record FrozenInput a where
  constructor MkFrozenInput
  ||| Base snapshot generation.
  |||
  basegeneration : PublicationVersion
  ||| Clock sample taken before rotation.
  |||
  timestamp : PublicationTimestamp
  ||| Immutable extracted per-writer logs.
  |||
  logs : List (SnocList (Entry a))
  ||| Number of entries retained in this frozen input.
  |||
  count : Nat

||| Writer registry and recoverable frozen input, committed atomically.
|||
record Writers a where
  constructor MkWriters
  ||| Generation against which the next frozen batch will be replayed.
  |||
  base : PublicationVersion
  ||| Per-thread active buffers and persistent sequence numbers.
  |||
  registry : SortedMap Int (WriterBuffer a)
  ||| Frozen canonical batch retained until its publication is observed.
  |||
  frozen : Maybe (FrozenInput a)
  ||| Number of active entries not yet frozen.
  |||
  activecount : Nat
  ||| Adaptive threshold for the next live rebuild.
  |||
  batchwindow : Nat

||| Live snapshot and committed outbox share a single CAS boundary.
|||
record LiveState a where
  constructor MkLiveState
  ||| Authoritative reader-visible snapshot.
  |||
  snapshot : LiveSnapshot a
  ||| Committed input retained until history acknowledges it.
  |||
  outbox : HistoryQueue a

||| Opaque optional runtime. Its publication references are not exposed
||| through the public module, preventing unobserved core publication.
|||
export
record LSMRRBVectorWithHistory s a where
  constructor MkLSMRRBVectorWithHistory
  ||| Writer ownership and recoverable input.
  |||
  writers : Ref s (Writers a)
  ||| Atomic snapshot and committed delivery state.
  |||
  live : Ref s (LiveState a)
  ||| Independently published cumulative history.
  |||
  history : Ref s (HistoryState a)
  ||| Runtime capacity and history batching configuration.
  |||
  config : HistoryConfig

||| Construct an empty runtime with explicit core window and checkpoint target.
||| A zero checkpoint target disables periodic historical checkpoints.
|||
export
newConfiguredWithHistory :  Nat
                         -> Nat
                         -> HistoryConfig
                         -> Elin World [Errno] (LSMRRBVectorWithHistory World a)
newConfiguredWithHistory window interval cfg = do
  w <- runIO (ref1 (the (Writers a) (MkWriters 0 Data.SortedMap.empty Nothing 0 (max 1 window))))
  l <- runIO (ref1 (the (LiveState a) (MkLiveState (MkLiveSnapshot 0 Empty) emptyHistoryQueue)))
  h <- runIO (ref1 (the (HistoryState a) ({ checkpointinterval := interval } initialHistoryState)))
  pure (MkLSMRRBVectorWithHistory w l h cfg)

||| Create an empty optional runtime using linear reference allocation.
||| All historical coverage begins at the empty generation-zero boundary.
|||
export
newEmptyWithHistory :  HistoryConfig
                    -> Elin World [Errno] (LSMRRBVectorWithHistory World a)
newEmptyWithHistory cfg = newConfiguredWithHistory 64 1024 cfg

||| Sample the realtime clock before accepting or freezing mutations.
|||
export
sampleTime : Elin World [Errno] PublicationTimestamp
sampleTime = getTime CLOCK_REALTIME

||| Append an operation and assign its sequence in a single writer CAS.
||| The provided timestamp is a pre-enqueue clock sample.
|||
export
enqueueAt :  LSMRRBVectorWithHistory World a
          -> PublicationTimestamp
          -> Int
          -> Operation a
          -> IO ()
enqueueAt v t tid op =
  mod v.writers (\s =>
    let b = fromMaybe (MkWriterBuffer 0 [<]) (Data.SortedMap.lookup tid s.registry)
        e = MkEntry op t tid b.sequence
        b' = MkWriterBuffer (S b.sequence) (b.entries :< e)
     in { registry $= insert tid b', activecount $= S } s)

||| Collect references to nonempty active logs without flattening them.
|||
collectActive :  SortedMap Int (WriterBuffer a)
              -> List (SnocList (Entry a))
collectActive m = map (\b => b.entries) (filter (\b => case b.entries of
                                               [<] => False
                                               _ => True) (values m))

||| Keep sequence counters while replacing active buffers with empty ones.
|||
clearActive :  WriterBuffer a
            -> WriterBuffer a
clearActive b = { entries := [<] } b

||| Freeze and retain immutable input atomically with buffer rotation.
||| No sorting, replay or log flattening is performed inside this CAS.
|||
freezeInput :  LSMRRBVectorWithHistory World a
            -> PublicationTimestamp
            -> IO (Maybe (FrozenInput a))
freezeInput v t = update v.writers (\s =>
  case s.frozen of
    Just b => (s, Just b)
    Nothing => case collectActive s.registry of
      [] => (s, Nothing)
      logs => let b = MkFrozenInput s.base t logs s.activecount
                  s' = { registry $= map clearActive, frozen := Just b, activecount := 0 } s
               in (s', Just b))

||| Construct a canonical batch outside the writer CAS. Interrupted
||| helpers can recover the original input and sort it again identically.
|||
export
preparePublication :  Ord (Entry a)
                   => LSMRRBVectorWithHistory World a
                   -> PublicationTimestamp
                   -> IO (Maybe (PublishedBatch a))
preparePublication v t = do
  raw <- freezeInput v t
  pure (map (\b => MkPublishedBatch b.basegeneration (S b.basegeneration)
                                    b.timestamp (Core.sortEntries (concatMap (\log => the (List (Entry a)) (cast log)) b.logs))) raw)

||| Adapt the next window from the count of the successfully committed batch.
||| Only acknowledgement of the matching frozen input applies this policy.
|||
adaptWindow :  Nat
            -> Nat
            -> Nat
adaptWindow pressure window =
  max 1 (Core.adjustBatchWindow pressure (max 1 window))

||| Read active pressure, adaptive target and recoverable-input status.
|||
export
bufferProgress :  LSMRRBVectorWithHistory World a
               -> IO (Nat, Nat, Bool)
bufferProgress v = do
  s <- readref v.writers
  pure (s.activecount, s.batchwindow, isJust s.frozen)

||| Check whether work is ready by pressure or requires frozen-input recovery.
|||
export
rebuildReady :  LSMRRBVectorWithHistory World a
             -> IO Bool
rebuildReady v = do
  (count, window, frozen) <- bufferProgress v
  pure (frozen || count >= window)

||| Clear a frozen batch only after its generation is known committed.
||| A delayed helper cannot clear a newer frozen batch.
|||
export
acknowledgeFrozen :  LSMRRBVectorWithHistory World a
                  -> PublicationVersion
                  -> IO ()
acknowledgeFrozen v g = mod v.writers (\s =>
  case s.frozen of
    Nothing => s
    Just b => if S b.basegeneration <= g
                 then { base := S b.basegeneration, frozen := Nothing,
                           batchwindow := adaptWindow b.count s.batchwindow } s
                 else s)

||| Capture the live immutable snapshot. A retained Idris value keeps its
||| persistent tree reachable without explicit retired-snapshot storage.
|||
export
readSnapshot :  LSMRRBVectorWithHistory World a
             -> IO (LiveSnapshot a)
readSnapshot v = map snapshot (readref v.live)

||| Capture immutable cumulative history without waiting for it to catch up.
|||
export
readHistoryState :  LSMRRBVectorWithHistory World a
                 -> IO (HistoryState a)
readHistoryState v = readref v.history

||| Replay the exact frozen input using the history-independent core.
|||
replayValues :  PublishedBatch a
             -> LiveSnapshot a
             -> RRBVector a
replayValues b s = Core.replayEntries b.entries s.tree

||| Atomically publish a successor tree and retain its committed batch.
||| A stale helper cannot overwrite a later publication. Capacity is
||| checked inside the CAS transition, not from a stale outbox view.
|||
commitPublication :  LSMRRBVectorWithHistory World a
                  -> PublishedBatch a
                  -> RRBVector a
                  -> IO RebuildResult
commitPublication v b tree =
  let entrycount = length b.entries
   in update v.live (\s =>
        if s.snapshot.generation >= b.generation then
          (s, SnapshotAlreadyPublished b.generation)
        else if s.snapshot.generation /= b.basegeneration || b.generation /= S b.basegeneration then
          (s, PublicationBaseMismatch b.basegeneration s.snapshot.generation)
        else if not (hasCapacity v.config.backpressure entrycount s.outbox) then
          (s, HistoryBackpressured)
        else (MkLiveState (MkLiveSnapshot b.generation tree) (appendCommittedCounted entrycount b s.outbox),
              SnapshotPublished b.generation))

||| Execute or help one recoverable live publication. No historical replay
||| occurs here. Backpressured or interrupted input remains frozen.
|||
export
rebuildOnceAt :  Ord (Entry a)
              => LSMRRBVectorWithHistory World a
              -> PublicationTimestamp
              -> IO RebuildResult
rebuildOnceAt v t = do
  mb <- preparePublication v t
  case mb of
    Nothing => pure NoBufferedWork
    Just b => do
      base <- readSnapshot v
      case base.generation >= b.generation of
        True => do
          acknowledgeFrozen v b.generation
          pure (SnapshotAlreadyPublished b.generation)
        False =>
          case base.generation /= b.basegeneration of
            True =>
              pure (PublicationBaseMismatch b.basegeneration base.generation)
            False => do
              r <- commitPublication v b (replayValues b base)
              case r of
                SnapshotPublished g => acknowledgeFrozen v g
                SnapshotAlreadyPublished g => acknowledgeFrozen v g
                _ => pure ()
              pure r

||| Read a contiguous committed prefix without destructive extraction.
|||
export
pendingBatches :  LSMRRBVectorWithHistory World a
               -> PublicationVersion
               -> IO (List (PublishedBatch a))
pendingBatches v g = do
  s <- readref v.live
  pure (collectCommittedBatches (max 1 v.config.historybatchwindow) g s.outbox)

||| Publish historical state only if its base watermark and physical
||| generation still match. Concurrent helpers may lose the CAS safely.
|||
export
commitHistory :  LSMRRBVectorWithHistory World a
              -> HistoryState a
              -> HistoryState a
              -> IO Bool
commitHistory v base next = update v.history (\h =>
  if h.publicationversion == base.publicationversion &&
     h.historygeneration == base.historygeneration &&
     next.publicationversion > base.publicationversion then
    ({ historygeneration := S h.historygeneration } next, True)
  else (h, False))

||| Remove outbox entries through an already observed history watermark.
|||
export
acknowledgeHistory :  LSMRRBVectorWithHistory World a
                   -> IO ()
acknowledgeHistory v = do
  h <- readHistoryState v
  l <- readref v.live
  if l.outbox.acknowledgedthrough >= h.publicationversion then pure () else
    mod v.live (\s => { outbox $= acknowledgeHistoryBatches h.publicationversion } s)
