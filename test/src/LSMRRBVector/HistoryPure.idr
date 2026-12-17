||| Pure regression scenarios for optional historical replay.
module LSMRRBVector.HistoryPure

import Data.LSMRRBVector.History.Query
import Data.RRBVector
import Data.RRBVector.Internal
import Data.LSMRRBVector.Internal as Core
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Construct a deterministic buffered mutation for a test publication.
entry : IClock CLOCK_REALTIME -> Nat -> Operation Nat -> Entry Nat
entry t n op = MkEntry op t 0 n

||| Check a historical vector against a list without requiring RRBVector Eq.
vectorEquals : Nat -> List Nat -> RRBVector Nat -> Bool
vectorEquals i [] tree = i == Data.RRBVector.length tree
vectorEquals i (x :: xs) tree =
  Data.RRBVector.lookup i tree == Just x && vectorEquals (S i) xs tree

||| Confirm stable identity, structural shifts, updates, deletion,
||| transient creation, duplicate values, and unavailable generations.
export
historyRegression : IClock CLOCK_REALTIME -> Either HistoryQueryError Bool
historyRegression t = do
  let b1 = MkPublishedBatch 0 1 t [entry t 0 (Append 7), entry t 1 (Append 7)]
      b2 = MkPublishedBatch 1 2 t [entry t 2 (Prepend 9), entry t 3 (Update 1 8)]
      b3 = MkPublishedBatch 2 3 t [entry t 4 (Delete 1), entry t 5 (Append 42),
                                  entry t 6 (Delete 2)]
  h <- replayHistoryBatches [b1, b2, b3] initialHistoryState
  v0 <- snapshotAt 0 h
  v1 <- snapshotAt 1 h
  v2 <- snapshotAt 2 h
  v3 <- snapshotAt 3 h
  p1 <- positionAt 1 0 h
  p2 <- positionAt 2 0 h
  p3 <- positionAt 3 0 h
  p4 <- positionAt 3 1 h
  events <- eventsAtPublication 3 h
  let lag = case snapshotAt 4 h of
              Left (HistoryNotAvailable 4 3) => True
              _ => False
      gap = case replayHistoryBatch (MkPublishedBatch 3 5 t []) h of
              Left (NonContiguousPublication 4 5) => True
              _ => False
  pure (vectorEquals 0 [] v0 && vectorEquals 0 [7, 7] v1 &&
        vectorEquals 0 [9, 8, 7] v2 && vectorEquals 0 [9, 7] v3 &&
        p1 == Just 0 && p2 == Just 1 && p3 == Nothing && p4 == Just 1 &&
        Data.RRBVector.length (elementPublications 0 h) == 2 &&
        Data.RRBVector.length (elementTombstones 0 h) == 1 &&
        Data.RRBVector.length (elementPublications 3 h) == 0 &&
        Data.RRBVector.length (elementTombstones 3 h) == 0 &&
        Data.RRBVector.length events == 3 && lag && gap)

||| Confirm a committed empty or ineffective batch still advances coverage.
export
emptyBatchRegression : IClock CLOCK_REALTIME -> Either HistoryQueryError Bool
emptyBatchRegression t = do
  h <- replayHistoryBatch (MkPublishedBatch 0 1 t [entry t 0 (Delete 0)]) initialHistoryState
  es <- eventsAtPublication 1 h
  pure (historyThrough h == 1 && Data.RRBVector.length es == 0)

||| Compare a checkpoint-enabled reconstruction against replay from zero,
||| including structural changes after an update and a transient identity.
export
checkpointRegression : IClock CLOCK_REALTIME -> Either HistoryQueryError Bool
checkpointRegression t = do
  let bs = [ MkPublishedBatch 0 1 t [entry t 0 (Append 1), entry t 1 (Append 2)]
           , MkPublishedBatch 1 2 t [entry t 2 (Update 1 8), entry t 3 (Prepend 9)]
           , MkPublishedBatch 2 3 t [entry t 4 (Delete 1), entry t 5 (Append 4)]
           , MkPublishedBatch 3 4 t [entry t 6 (Update 1 6)] ]
  checkpointed <- replayHistoryBatches bs ({ checkpointinterval := 2 } initialHistoryState)
  full <- replayHistoryBatches bs ({ checkpointinterval := 0 } initialHistoryState)
  v0 <- historicalSnapshot 0 checkpointed
  v1 <- historicalSnapshot 1 checkpointed
  v2 <- historicalSnapshot 2 checkpointed
  v3 <- historicalSnapshot 3 checkpointed
  v4 <- historicalSnapshot 4 checkpointed
  f0 <- historicalSnapshot 0 full
  f1 <- historicalSnapshot 1 full
  f2 <- historicalSnapshot 2 full
  f3 <- historicalSnapshot 3 full
  f4 <- historicalSnapshot 4 full
  let finalPosition = case Data.RRBVector.lookup 1 (elementPublications 1 checkpointed) of
                        Just p => p.publishedposition == 2
                        Nothing => False
  pure (Data.RRBVector.toList v0 == Data.RRBVector.toList f0 &&
        Data.RRBVector.toList v1 == Data.RRBVector.toList f1 &&
        Data.RRBVector.toList v2 == Data.RRBVector.toList f2 &&
        Data.RRBVector.toList v3 == Data.RRBVector.toList f3 &&
        Data.RRBVector.toList v4 == Data.RRBVector.toList f4 &&
        checkpointed.checkpointoffset == 6 && finalPosition)


||| Dense structural replay must agree with the core and record the final
||| positions of newly created identities, including duplicate values.
export
denseRegression : IClock CLOCK_REALTIME -> Either HistoryQueryError Bool
denseRegression t = do
  let ops = [Append 1, Append 1, Prepend 2, Prepend 3, Insert 2 8,
             Delete 1, Update 0 9, Delete 999, Update 999 0]
      es = map (entry t 0) ops
      b = MkPublishedBatch 0 1 t es
      expected = Core.replayEntries es (the (RRBVector Nat) Empty)
  h <- replayHistoryBatch b initialHistoryState
  actual <- snapshotAt 1 h
  p <- positionAt 1 4 h
  let meta = case Data.RRBVector.lookup 0 (elementPublications 4 h) of
               Just pub => pub.publishedposition == 1
               Nothing => False
  pure (Data.RRBVector.toList actual == Data.RRBVector.toList expected &&
        p == Just 1 && meta && Data.RRBVector.length (elementTombstones 2 h) == 0)
