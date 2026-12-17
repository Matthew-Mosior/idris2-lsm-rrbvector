||| Runtime contention and cancellation regressions for optional history.
module LSMRRBVector.HistoryConcurrency

import Data.LSMRRBVector.History.Internal
import Data.LSMRRBVector.History.Service
import Data.LSMRRBVector.History.Query
import Data.RRBVector
import Data.List
import Control.Monad.Elin
import IO.Async
import IO.Async.Loop.Poller
import IO.Async.Loop.Posix
import IO.Async.Posix
import IO.Async.Util
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Enqueue a deterministic range through a shared writer registry.
writeRange : Nat -> Nat -> Int -> PublicationTimestamp ->
             LSMRRBVectorWithHistory World Nat -> Async Poll [Errno] ()
writeRange Z start tid t v = pure ()
writeRange (S n) start tid t v = do
  liftIO (enqueueAt v t tid (Append start))
  writeRange n (S start) tid t v

||| Wait for a real helper to freeze input; bounded to avoid a hanging test.
waitFrozen : Nat -> LSMRRBVectorWithHistory World a -> Async Poll [Errno] Bool
waitFrozen Z v = pure False
waitFrozen (S n) v = do
  (_, _, frozen) <- liftIO (bufferProgress v)
  if frozen then pure True else do
    sleep 1.ms
    waitFrozen n v

||| Cancel a real async helper after rotation and before snapshot commit.
||| The subsequent flush must recover exactly the retained mutation.
export covering
cancellationRegression : Async Poll [Errno] Bool
cancellationRegression = do
  created <- liftIO (runElinIO (the (Elin World [Errno] (LSMRRBVectorWithHistory World Nat))
                         (newEmptyWithHistory (MkHistoryConfig 4 UnboundedPendingHistory))))
  clock <- liftIO (runElinIO sampleTime)
  case (created, clock) of
    (Right v, Right t) => do
      liftIO (enqueueAt v t 0 (Append 42))
      helper <- start $ do
        _ <- liftIO (preparePublication v t)
        the (Async Poll [Errno] ()) never
      ready <- waitFrozen 1000 v
      cancel helper
      done <- flushAll v
      h <- liftIO (readHistoryState v)
      pure (ready && case (done, snapshotAt 1 h) of
        (Right 1, Right tree) => Data.RRBVector.toList tree == [42]
        _ => False)
    _ => pure False

||| Exercise competing publishers, shared-thread sequence assignment and
||| asynchronous history processing, then compare every retained value.
export covering
contentionRegression : Async Poll [Errno] Bool
contentionRegression = do
  created <- liftIO (runElinIO (the (Elin World [Errno] (LSMRRBVectorWithHistory World Nat))
                   (newConfiguredWithHistory 8 16 (MkHistoryConfig 4 (BoundedPendingHistory 32)))))
  clock <- liftIO (runElinIO sampleTime)
  case (created, clock) of
    (Right v, Right t) => do
      _ <- par [writeRange 32 0 1 t v, writeRange 32 32 1 t v,
                writeRange 32 64 2 t v, writeRange 32 96 3 t v,
                ignore (liftIO (rebuildOnceAt v t)),
                ignore (liftIO (rebuildOnceAt v t)),
                ignore (historyWorkerStep v)]
      done <- flushAll v
      h <- liftIO (readHistoryState v)
      live <- liftIO (readSnapshot v)
      let expected = the (List Nat) [0..127]
      pure (case (done, snapshotAt live.generation h) of
        (Right g, Right tree) => g == live.generation &&
          h.publicationversion == g &&
          Data.RRBVector.toList tree == Data.RRBVector.toList live.tree &&
          Data.List.sort (Data.RRBVector.toList tree) == expected
        _ => False)
    _ => pure False

||| Verify automatic service composition drains sub-threshold writes and
||| returns only when the historical watermark reaches the final snapshot.
export covering
managedRegression : Async Poll [Errno] Bool
managedRegression = do
  created <- liftIO (runElinIO (the (Elin World [Errno] (LSMRRBVectorWithHistory World Nat))
                   (newConfiguredWithHistory 128 16 (MkHistoryConfig 4 UnboundedPendingHistory))))
  clock <- liftIO (runElinIO sampleTime)
  case (created, clock) of
    (Right v, Right t) => do
      done <- runManaged 8 v (writeRange 3 1 0 t v)
      h <- liftIO (readHistoryState v)
      s <- liftIO (readSnapshot v)
      pure (case (done, snapshotAt s.generation h) of
        (Right g, Right tree) => g == s.generation && g == h.publicationversion &&
          Data.RRBVector.toList tree == [1,2,3]
        _ => False)
    _ => pure False
