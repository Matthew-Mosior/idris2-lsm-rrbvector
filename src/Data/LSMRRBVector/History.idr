||| Public opt-in historical LSMRRBVector API
module Data.LSMRRBVector.History

import public Data.LSMRRBVector.History.Query
import public Data.LSMRRBVector.History.Queue
import Data.LSMRRBVector.History.Internal as Runtime
import Data.LSMRRBVector.History.Service as Worker
import Data.RRBVector
import Control.Monad.Elin
import Syntax.T1
import IO.Async
import IO.Async.Loop.Poller
import IO.Async.Loop.Posix
import IO.Async.Util
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Opaque history-enabled vector handle.
|||
export
HistoryVector :  Type
              -> Type
HistoryVector a = LSMRRBVectorWithHistory World a

||| Construct an empty history-enabled vector.
|||
export
newEmpty :  HistoryConfig
         -> Elin World [Errno] (HistoryVector a)
newEmpty = Runtime.newEmptyWithHistory

||| Buffer a mutation using a fresh realtime clock sample.
|||
export
enqueue :  HistoryVector a
        -> Int
        -> Operation a
        -> Elin World [Errno] ()
enqueue v tid op = do
  t <- sampleTime
  runIO (ioToF1 (enqueueAt v t tid op))

||| Enqueue directly from an async workload, preserving clock errors in
||| the returned value. This does not wait for either publication worker.
|||
export
enqueueAsync :  HistoryVector a
             -> Int
             -> Operation a
             -> Async e [Errno] (Either ManagedHistoryError ())
enqueueAsync v tid op = do
  result <- liftIO (runElinIO (enqueue v tid op))
  case result of
    Left err => pure (Left (ManagedClockFailure (show err)))
    Right () => pure (Right ())

||| Buffer an append mutation.
|||
export
append :  HistoryVector a
       -> Int
       -> a
       -> Elin World [Errno] ()
append v tid x = enqueue v tid (Append x)

||| Buffer a prepend mutation.
|||
export
prepend :  HistoryVector a
        -> Int
        -> a
        -> Elin World [Errno] ()
prepend v tid x = enqueue v tid (Prepend x)

||| Buffer an insertion at a replay-relative position.
|||
export
insert :  HistoryVector a
       -> Int
       -> Nat
       -> a
       -> Elin World [Errno] ()
insert v tid i x = enqueue v tid (Insert i x)

||| Buffer deletion of a replay-relative position.
|||
export
delete :  HistoryVector a
       -> Int
       -> Nat
       -> Elin World [Errno] ()
delete v tid i = enqueue v tid (Delete i)

||| Buffer an identity-preserving positional update.
|||
export
update :  HistoryVector a
       -> Int
       -> Nat
       -> a
       -> Elin World [Errno] ()
update v tid i x = enqueue v tid (Update i x)

||| Capture a generation and live value vector from one publication.
|||
export
readSnapshotWithGeneration :  HistoryVector a
                           -> IO (PublicationVersion, RRBVector a)
readSnapshotWithGeneration v = do
  s <- Runtime.readSnapshot v
  pure (s.generation, s.tree)

||| Capture the current immutable historical projection.
|||
export
readHistory :  HistoryVector a
            -> IO (HistoryState a)
readHistory = Runtime.readHistoryState

||| Attempt one live publication without waiting for historical replay.
|||
export
rebuild :  Ord (Entry a)
        => HistoryVector a
        -> Elin World [Errno] RebuildResult
rebuild = Worker.rebuildOnce

||| Advance history independently of live publication.
|||
export
rebuildHistory :  HistoryVector a
               -> IO (Either HistoryQueryError HistoryStep)
rebuildHistory = Worker.rebuildHistoryOnce

||| Advance history to a captured logical publication with bounded work.
|||
export
flushHistory :  Nat
             -> PublicationVersion
             -> HistoryVector a
             -> IO (Either HistoryQueryError Bool)
flushHistory = Worker.flushHistoryThrough

||| Run an independently scheduled history worker. The callback supplies
||| a wait/yield policy and decides when the worker should terminate.
|||
export covering
runHistoryWorker :  HistoryVector a
                 -> (HistoryStep -> Async e [Errno] Bool)
                 -> Async e [Errno] (Either HistoryQueryError ())
runHistoryWorker = Worker.runHistoryWorker

||| Return the current live vector length without consulting history.
|||
export
length :  HistoryVector a
       -> IO Nat
length v = do
  (_, tree) <- readSnapshotWithGeneration v
  pure (Data.RRBVector.length tree)

||| Look up a current live value without waiting for history.
|||
export
lookup :  Nat
       -> HistoryVector a
       -> IO (Maybe a)
lookup i v = do
  (_, tree) <- readSnapshotWithGeneration v
  pure (Data.RRBVector.lookup i tree)

||| Return whether the current live snapshot is empty.
|||
export
null :  HistoryVector a
     -> IO Bool
null v = map (== 0) (Data.LSMRRBVector.History.length v)

||| Capture the live generation and history watermark independently.
||| Reading history first and live state second ensures the reported
||| historical watermark cannot exceed the reported live generation.
|||
export
publicationProgress :  HistoryVector a
                    -> IO (PublicationVersion, PublicationVersion)
publicationProgress v = do
  h <- readHistory v
  (g, _) <- readSnapshotWithGeneration v
  pure (g, h.publicationversion)

||| Drive live publication independently of the history worker.
||| The supplied policy controls waiting, clock sampling and termination.
|||
export covering
runCoreWorker :  Ord (Entry a)
              => HistoryVector a
              -> (RebuildResult -> Async e [Errno] (Maybe PublicationTimestamp))
              -> Async e [Errno] ()
runCoreWorker = Worker.runCoreWorker

||| Construct an empty history-enabled vector with explicit managed settings.
|||
export
newManaged :  ManagedHistoryConfig
           -> Elin World [Errno] (HistoryVector a)
newManaged cfg = Runtime.newConfiguredWithHistory cfg.initialwindow
                                                  cfg.checkpointinterval
                                                  cfg.historyconfig

||| Run a history-enabled vector with independently managed background
||| workers, then drain both streams after successful workload completion.
|||
||| The caller constructs the handle using newManaged before running it.
|||
||| Successful completion returns the final publication generation covered
||| by both the live snapshot and historical publication streams.
|||
export covering
runWithHistory :  {0 a : Type}
               -> Ord (Entry a)
               => ManagedHistoryConfig
               -> HistoryVector a
               -> (HistoryVector a -> Async Poll [Errno] ())
               -> Async Poll [Errno] (Either ManagedHistoryError PublicationVersion)
runWithHistory cfg v work =
  Worker.runManaged cfg.maxidleticks v (work v)

||| Explicitly drains a quiescent history-enabled vector and returns
||| the final publication generation covered by both streams.
|||
||| Buffered mutations are published into the live snapshot before
||| historical processing advances through the resulting generation.
|||
||| Concurrent detached writers must not continue submitting mutations
||| if termination of the drain is required.
|||
export covering
flushWithHistory :  {0 a : Type}
                 -> Ord (Entry a)
                 => HistoryVector a
                 -> Async Poll [Errno] (Either ManagedHistoryError PublicationVersion)
flushWithHistory v =
  Worker.flushAll v

||| Read active entry count, adaptive target, and frozen-input status.
|||
export
bufferProgress :  HistoryVector a
               -> IO (Nat, Nat, Bool)
bufferProgress = Runtime.bufferProgress

||| Convert the captured live immutable vector to a list.
|||
export
toList :  HistoryVector a
       -> IO (List a)
toList v = do
  (_, tree) <- readSnapshotWithGeneration v
  pure (Data.RRBVector.toList tree)

||| Constructs and runs a history-enabled vector within one managed
||| asynchronous execution scope.
|||
||| The live snapshot and historical publication workers execute
||| independently while the supplied workload runs.
|||
||| Following successful workload completion, both publication streams
||| are drained before returning the final covered generation.
|||
||| Initialization and managed processing failures are returned explicitly.
|||
export covering
runEmptyWithHistory :  {0 a : Type}
                    -> Ord (Entry a)
                    => ManagedHistoryConfig
                    -> (HistoryVector a -> Async Poll [Errno] ())
                    -> Async Poll [Errno] (Either ManagedHistoryError PublicationVersion)
runEmptyWithHistory cfg work = do
  created <- liftIO (runElinIO (newManaged cfg))
  case created of
    Left err =>
      pure (Left (ManagedInitializationFailure (show err)))
    Right v =>
      runWithHistory cfg v work
