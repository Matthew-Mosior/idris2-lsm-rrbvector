||| Pure historical replay of contiguous committed snapshot batches
module Data.LSMRRBVector.History.Replay

import public Data.LSMRRBVector.History.Identity
import Data.RRBVector
import Data.RRBVector.Internal
import Data.LSMRRBVector.Internal as Core
import Data.SortedMap
import Data.List
import Data.Maybe

%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Ops.infixl.(|>)
%default total

||| Empty canonical history, including the generation-zero event range.
|||
export
emptyPublicationHistory : PublicationHistory a
emptyPublicationHistory =
  MkPublicationHistory Data.SortedMap.empty Empty
    (insert 0 (0, 0) Data.SortedMap.empty)
    Data.SortedMap.empty Data.SortedMap.empty
    (insert 0 (MkHistoryCheckpoint 0 0 Empty) Data.SortedMap.empty)

||| Historical state for an initially empty core vector.
|||
export
initialHistoryState : HistoryState a
initialHistoryState =
  MkHistoryState 0 0 emptyIdentitySnapshot emptyPublicationHistory Empty 0 1024

||| Intermediate state for a single batch, tracks only affected identities.
|||
record ReplayState a where
  constructor MkReplayState
  ||| Evolving positional identity projection.
  |||
  shadow : IdentitySnapshotState
  ||| Evolving event stream and indexes.
  |||
  history : PublicationHistory a
  ||| Created or updated identities in this batch.
  |||
  touched : SortedMap ElementId Nat
  ||| True for sparse position tracking, false for final dense traversal.
  |||
  trackpositions : Bool
  ||| Removed identities that existed before this batch.
  |||
  removed : SortedMap ElementId ()

||| Append to a persistent per-identity secondary index.
|||
appendIndex :  ElementId
            -> b
            -> SortedMap ElementId (RRBVector b)
            -> SortedMap ElementId (RRBVector b)
appendIndex eid x m =
  let old = fromMaybe Empty (Data.SortedMap.lookup eid m)
   in insert eid (old |> x) m

||| Record origin metadata only for a newly allocated identity.
|||
recordOrigin :  ElementId
             -> Entry a
             -> PublicationHistory a
             -> PublicationHistory a
recordOrigin eid e h =
  { elementmetadata $= insert eid (MkElementMetadata eid e.timestamp e.threadid e.sequence) } h

||| Record an effective event at its original ordinal.
|||
recordEvent :  PublishedBatch a
            -> Nat
            -> Entry a
            -> ResolvedOperation a
            -> PublicationHistory a
            -> PublicationHistory a
recordEvent b n e op h =
  { events $= (\v => v |> MkHistoryEvent b.generation n b.timestamp
                       e.timestamp e.threadid e.sequence op) } h

||| Shift only touched positions affected by a structural insertion.
|||
shiftInserted :  Nat
              -> SortedMap ElementId Nat
              -> SortedMap ElementId Nat
shiftInserted i = map (\p => if p >= i then S p else p)

||| Shift only touched positions affected by a structural deletion.
|||
shiftDeleted :  Nat
             -> SortedMap ElementId Nat
             -> SortedMap ElementId Nat
shiftDeleted i = map (\p => if p > i then minus p 1 else p)

||| Adjust stored positions only in the sparse tracking mode.
|||
shiftTouched :  Bool
             -> (SortedMap ElementId Nat -> SortedMap ElementId Nat)
             -> SortedMap ElementId Nat
             -> SortedMap ElementId Nat
shiftTouched True f m = f m
shiftTouched False _ m = m

||| Count mutations capable of shifting existing logical positions.
|||
structuralCount :  List (Entry a)
                -> Nat
structuralCount = foldl (\n, e => case e.operation of
  Prepend _ => S n
  Insert _ _ => S n
  Delete _ => S n
  _ => n) 0

||| Choose sparse tracking when the worst-case touched-position work is
||| smaller than a traversal of the live vector plus the input batch.
|||
preferSparse :  List (Entry a)
             -> Nat
             -> Bool
preferSparse entries size =
  let n = length entries
   in n * structuralCount entries <= size + n

||| Advance one mutation, retaining intermediate events but deferring
||| publication and tombstone indexes until the final boundary.
|||
replayOne :  PublishedBatch a
          -> ElementId
          -> Nat
          -> Entry a
          -> ReplayState a
          -> ReplayState a
replayOne b firstFresh n e s =
  case resolveOperation e.operation s.shadow of
    Nothing => s
    Just (op, shadow') =>
      let h  : PublicationHistory a
          h  = recordEvent b n e op s.history
          s' : ReplayState a
          s' = { shadow := shadow'
               , history := h
               } s
       in case op of
            ResolvedPrepend eid _ =>
              { history $= recordOrigin eid e, touched $= (insert eid 0 . shiftTouched s.trackpositions (shiftInserted 0)) } s'
            ResolvedAppend eid _ =>
              { history $= recordOrigin eid e, touched $= insert eid (Data.RRBVector.length s.shadow.identities) } s'
            ResolvedInsert i eid _ =>
              { history $= recordOrigin eid e, touched $= (insert eid i . shiftTouched s.trackpositions (shiftInserted i)) } s'
            ResolvedUpdate i eid _ => { touched $= insert eid i } s'
            ResolvedDelete i eid =>
              let s'' : ReplayState a
                  s'' = { touched $=
                            (shiftTouched
                              s.trackpositions
                              (shiftDeleted i) . delete eid)
                        } s'
                in if eid < firstFresh
                      then { removed $= insert eid () } s''
                      else s''

||| Replay entries in the supplied canonical order, retaining ordinal gaps
||| for ineffective operations.
|||
replayAll :  PublishedBatch a
          -> ElementId
          -> Nat
          -> List (Entry a)
          -> ReplayState a
          -> ReplayState a
replayAll b firstFresh n [] s = s
replayAll b firstFresh n (e :: es) s =
  replayAll b firstFresh (S n) es (replayOne b firstFresh n e s)

||| Record one final publication position in the secondary index.
|||
recordPosition :  PublishedBatch a
               -> ElementId
               -> Nat
               -> PublicationHistory a
               -> PublicationHistory a
recordPosition b eid i h =
  { publications $= appendIndex eid
      (MkPublicationMetadata b.generation b.timestamp i) } h

||| Finalize significant positions without scanning the whole vector for
||| sparse batches. Dense batches use a single sequential tree traversal.
|||
recordPositions :  PublishedBatch a
                -> ReplayState a
                -> PublicationHistory a
recordPositions b s =
  if s.trackpositions then
    foldl (\h, (eid, i) => recordPosition b eid i h)
          s.history (Data.SortedMap.toList s.touched)
  else if isNil (Data.SortedMap.toList s.touched) then s.history
  else snd (Data.RRBVector.foldl (\(i, h), eid =>
          (S i, case Data.SortedMap.lookup eid s.touched of
                  Nothing => h
                  Just _ => recordPosition b eid i h))
          (the Nat 0, s.history) s.shadow.identities)

||| Construct published lifecycle metadata after all intermediate mutations.
|||
finalize :  PublishedBatch a
         -> Nat
         -> ReplayState a
         -> PublicationHistory a
finalize b start s =
  let h = recordPositions b s
      h' = foldl (\acc, (eid, _) =>
                   { tombstones $= appendIndex eid
                       (MkTombstone eid b.generation b.timestamp) } acc)
                 h (Data.SortedMap.toList s.removed)
      end = Data.RRBVector.length h'.events
   in { publicationindex $= insert b.generation (start, end) } h'

||| Reconstruct identity and value together to prevent positional divergence.
|||
export
applyEvent :  HistoryEvent a
           -> RRBVector (ElementId, a)
           -> Either HistoryQueryError (RRBVector (ElementId, a))
applyEvent e tree =
  case e.operation of
    ResolvedPrepend eid x => Right ((eid, x) <| tree)
    ResolvedAppend eid x => Right (tree |> (eid, x))
    ResolvedInsert i eid x =>
      let t = Core.applyOperation (Insert i (eid, x)) tree
       in if Data.RRBVector.length t == S (Data.RRBVector.length tree)
             then Right t else Left (InvalidHistoryEvent e.publicationversion e.ordinal)
    ResolvedDelete i eid =>
      case Data.RRBVector.lookup i tree of
        Just (actual, _) => if eid == actual then Right (Core.applyOperation (Delete i) tree)
                           else Left (InvalidHistoryEvent e.publicationversion e.ordinal)
        Nothing => Left (InvalidHistoryEvent e.publicationversion e.ordinal)
    ResolvedUpdate i eid x =>
      case Data.RRBVector.lookup i tree of
        Just (actual, _) => if eid == actual then Right (Core.applyOperation (Update i (eid, x)) tree)
                           else Left (InvalidHistoryEvent e.publicationversion e.ordinal)
        Nothing => Left (InvalidHistoryEvent e.publicationversion e.ordinal)

||| Replay the canonical prefix through an exclusive event offset.
|||
export
reconstruct :  PublicationVersion
            -> Nat
            -> Nat
            -> RRBVector (HistoryEvent a)
            -> RRBVector (ElementId, a) -> Either HistoryQueryError (RRBVector (ElementId, a))
reconstruct g i Z source acc = Right acc
reconstruct g i (S k) source acc = do
  e <- case Data.RRBVector.lookup i source of
         Nothing => Left (InvalidHistoryEvent g i)
         Just e => Right e
  acc' <- applyEvent e acc
  reconstruct g (S i) k source acc'

||| Creates a persistent historical checkpoint when the configured
||| effective-event interval has been reached.
|||
||| Checkpoints are created only at complete snapshot publication
||| boundaries, ensuring that their value and identity projections
||| correspond to an externally visible logical snapshot.
|||
||| A checkpoint interval of zero disables checkpoint creation.
|||
||| Existing checkpoints and historical events remain immutable.
|||
checkpoint :  HistoryState a
           -> HistoryState a
checkpoint h =
  let end = Data.RRBVector.length h.publicationhistory.events
   in if h.checkpointinterval > 0 &&
         minus end h.checkpointoffset >= h.checkpointinterval
         then
           let cp : HistoryCheckpoint a
               cp = MkHistoryCheckpoint
                      h.publicationversion
                      end
                      h.currentvalues
               history : PublicationHistory a
               history = h.publicationhistory
               history' : PublicationHistory a
               history' =
                 { checkpoints :=
                     insert h.publicationversion
                            cp
                            history.checkpoints
                 } history
            in { checkpointoffset := end
               , publicationhistory := history'
               } h
         else h

||| Replay one committed successor publication. Physical history generation
||| is unchanged until a history service successfully publishes the result.
|||
export
replayHistoryBatch :  PublishedBatch a
                   -> HistoryState a
                   -> Either HistoryQueryError (HistoryState a)
replayHistoryBatch b h =
  if b.basegeneration /= h.publicationversion ||
     b.generation /= S h.publicationversion ||
     h.identitysnapshot.publicationversion /= h.publicationversion
     then Left (NonContiguousPublication (S h.publicationversion) b.generation)
     else let start = Data.RRBVector.length h.publicationhistory.events
              s = MkReplayState h.identitysnapshot h.publicationhistory
                    Data.SortedMap.empty
                    (preferSparse b.entries (Data.RRBVector.length h.identitysnapshot.identities))
                    Data.SortedMap.empty
              r = replayAll b
                            h.identitysnapshot.nextelementid
                            0
                            b.entries
                            s
              shadow' : IdentitySnapshotState
              shadow' = { publicationversion := b.generation
                        } r.shadow
              history' = finalize b start r
              end = Data.RRBVector.length history'.events
           in do
             values' <- reconstruct b.generation start (minus end start)
                                    history'.events h.currentvalues
             pure (checkpoint ({ publicationversion := b.generation,
                                 identitysnapshot := shadow',
                                 publicationhistory := history',
                                 currentvalues := values' } h))

||| Replay a contiguous list of committed publications without re-sorting.
|||
export
replayHistoryBatches :  List (PublishedBatch a)
                     -> HistoryState a
                     -> Either HistoryQueryError (HistoryState a)
replayHistoryBatches [] h = Right h
replayHistoryBatches (b :: bs) h = do
  h' <- replayHistoryBatch b h
  replayHistoryBatches bs h'
