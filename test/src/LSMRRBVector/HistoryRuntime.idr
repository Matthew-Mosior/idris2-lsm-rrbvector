||| Regression tests for outbox and recoverable publication boundaries.
module LSMRRBVector.HistoryRuntime

import Data.LSMRRBVector.History.Query
import Data.LSMRRBVector.History.Queue
import Data.LSMRRBVector.History.Internal
import Data.LSMRRBVector.History.Service
import Data.RRBVector
import Control.Monad.Elin
import Control.Monad.ST
import Syntax.T1
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Verify ordered collection, capacity handling and idempotent ack.
export
queueRegression : PublicationTimestamp -> Bool
queueRegression t =
  let b1 = MkPublishedBatch 0 1 t [MkEntry (Append (the Nat 7)) t 0 0]
      b2 = MkPublishedBatch 1 2 t [MkEntry (Append (the Nat 8)) t 0 1]
      q1 = appendCommitted b1 emptyHistoryQueue
      q2 = appendCommitted b2 q1
      q3 = acknowledgeHistoryBatches 1 q2
      q4 = acknowledgeHistoryBatches 1 q3
   in map generation (collectCommittedBatches 2 0 q2) == [1,2] &&
      map generation (collectCommittedBatches 2 1 q4) == [2] &&
      q4.pendingevents == 1 && not (hasCapacity (BoundedPendingHistory 1) 1 q1)

||| Simulate a rebuilder stopping after rotation, verify that the frozen
||| input is recovered, then exercise lag, backpressure and history catchup.
export
runtimeRegression : Elin World [Errno] Bool
runtimeRegression = do
  v <- the (Elin World [Errno] (LSMRRBVectorWithHistory World Nat))
           (newEmptyWithHistory (MkHistoryConfig 4 (BoundedPendingHistory 1)))
  t <- sampleTime
  runIO (ioToF1 (enqueueAt v t 1 (Append 7)))
  _ <- runIO (ioToF1 (preparePublication v t))
  runIO (ioToF1 (enqueueAt v t 1 (Prepend 9)))
  r1 <- runIO (ioToF1 (rebuildOnceAt v t))
  blocked <- runIO (ioToF1 (rebuildOnceAt v t))
  h0 <- runIO (ioToF1 (readHistoryState v))
  _ <- runIO (ioToF1 (rebuildHistoryOnce v))
  r2 <- runIO (ioToF1 (rebuildOnceAt v t))
  done <- runIO (ioToF1 (flushHistoryThrough 4 2 v))
  h <- runIO (ioToF1 (readHistoryState v))
  s <- runIO (ioToF1 (readSnapshot v))
  let results = case (r1, blocked, r2, done) of
                  (SnapshotPublished 1, HistoryBackpressured,
                   SnapshotPublished 2, Right True) => True
                  _ => False
      historical = case snapshotAt 2 h of
                     Left _ => False
                     Right tree => Data.RRBVector.lookup 0 tree == Just 9 &&
                                   Data.RRBVector.lookup 1 tree == Just 7 &&
                                   Data.RRBVector.length tree == 2
  pure (results && h0.publicationversion == 0 && h.publicationversion == 2 &&
        s.generation == 2 && Data.RRBVector.length s.tree == 2 &&
        Data.RRBVector.lookup 0 s.tree == Just 9 &&
        Data.RRBVector.lookup 1 s.tree == Just 7 && historical)


||| Confirm committed-batch pressure adjusts the window once and preserves
||| entries accepted into the fresh buffer while a batch is frozen.
export
adaptiveRegression : Elin World [Errno] Bool
adaptiveRegression = do
  v <- the (Elin World [Errno] (LSMRRBVectorWithHistory World Nat))
           (newConfiguredWithHistory 8 0 (MkHistoryConfig 4 UnboundedPendingHistory))
  t <- sampleTime
  runIO (ioToF1 (enqueueAt v t 0 (Append 1)))
  runIO (ioToF1 (enqueueAt v t 0 (Append 2)))
  _ <- runIO (ioToF1 (preparePublication v t))
  runIO (ioToF1 (enqueueAt v t 0 (Append 3)))
  before <- runIO (ioToF1 (bufferProgress v))
  _ <- runIO (ioToF1 (rebuildOnceAt v t))
  runIO (ioToF1 (acknowledgeFrozen v 1))
  after <- runIO (ioToF1 (bufferProgress v))
  pure (before == (1, 8, True) && after == (1, 4, False))
