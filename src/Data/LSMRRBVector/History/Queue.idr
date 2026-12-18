||| Pure committed-publication outbox transitions
module Data.LSMRRBVector.History.Queue

import public Data.LSMRRBVector.History.Types
import Data.SortedMap
import Data.List
import Data.Nat

%default total

||| Capacity policy for committed but unprocessed mutation entries.
|||
public export
data HistoryBackpressure
  = UnboundedPendingHistory
  | BoundedPendingHistory Nat

||| Configuration for explicit, independently driven rebuild steps.
|||
public export
record HistoryConfig where
  constructor MkHistoryConfig
  ||| Maximum number of publications consumed by one history step.
  |||
  historybatchwindow : Nat
  ||| Pending-entry capacity policy.
  |||
  backpressure : HistoryBackpressure

||| One committed batch and its cached input count.
|||
public export
record CommittedBatch a where
  constructor MkCommittedBatch
  ||| Exact canonical publication batch.
  |||
  batch : PublishedBatch a
  ||| Number of input entries in the batch (including ineffective entries).
  |||
  entrycount : Nat

||| Ordered outbox containing only successfully committed publications.
||| Acknowledgement advances the contiguous prefix and never scans later batches.
|||
public export
record HistoryQueue a where
  constructor MkHistoryQueue
  ||| Committed batches indexed by generation.
  |||
  batches : SortedMap PublicationVersion (CommittedBatch a)
  ||| Number of mutation entries retained in the outbox.
  |||
  pendingevents : Nat
  ||| Number of retained committed batches.
  |||
  batchcount : Nat
  ||| Latest generation removed following successful history publication.
  |||
  acknowledgedthrough : PublicationVersion

||| Construct an empty outbox at the empty generation-zero boundary.
|||
export
emptyHistoryQueue : HistoryQueue a
emptyHistoryQueue = MkHistoryQueue Data.SortedMap.empty 0 0 0

||| Check pending capacity. An oversized single batch is admitted only
||| when the outbox is empty, so it cannot permanently prevent progress.
||| This is a soft entry limit, not a hard bound on total memory.
|||
export
hasCapacity :  HistoryBackpressure
            -> Nat
            -> HistoryQueue a
            -> Bool
hasCapacity UnboundedPendingHistory n q = True
hasCapacity (BoundedPendingHistory limit) n q =
  q.batchcount == 0 || q.pendingevents + n <= limit

||| Insert one committed successor batch using a precomputed input count.
||| The caller must compute n from b.entries before the live CAS and
||| atomically publish the corresponding live snapshot with this outbox.
|||
export
appendCommittedCounted :  Nat
                       -> PublishedBatch a
                       -> HistoryQueue a
                       -> HistoryQueue a
appendCommittedCounted n b q =
  if b.generation <= q.acknowledgedthrough then q else
    case Data.SortedMap.lookup b.generation q.batches of
      Just _ => q
      Nothing => { batches $= insert b.generation (MkCommittedBatch b n),
                   pendingevents $= (+ n), batchcount $= S } q

||| Insert a committed batch, computing its entry count for pure callers.
|||
export
appendCommitted :  PublishedBatch a
                -> HistoryQueue a
                -> HistoryQueue a
appendCommitted b = appendCommittedCounted (length b.entries) b

||| Read at most the specified number of contiguous successor batches.
||| Nothing is removed by this operation.
|||
export
collectCommittedBatches :  Nat
                        -> PublicationVersion
                        -> HistoryQueue a
                        -> List (PublishedBatch a)
collectCommittedBatches Z g q = []
collectCommittedBatches (S n) g q =
  case Data.SortedMap.lookup (S g) q.batches of
    Nothing => []
    Just b => b.batch :: collectCommittedBatches n (S g) q

||| Remove at most the supplied number of contiguous acknowledged batches.
||| Cached entry counts avoid traversing retained mutation lists in the CAS.
|||
ackPrefix :  Nat
          -> HistoryQueue a
          -> HistoryQueue a
ackPrefix Z q = q
ackPrefix (S n) q =
  let next = S q.acknowledgedthrough
   in case Data.SortedMap.lookup next q.batches of
        Nothing => q
        Just b => ackPrefix n ({ batches $= delete next,
                                 pendingevents $= (\count => minus count b.entrycount),
                                 batchcount $= (\count => minus count 1),
                                 acknowledgedthrough := next } q)

||| Acknowledge only batches covered by successfully published history.
||| Repeated or delayed acknowledgements are harmless, a gap is not skipped.
|||
export
acknowledgeHistoryBatches :  PublicationVersion
                          -> HistoryQueue a
                          -> HistoryQueue a
acknowledgeHistoryBatches g q =
  ackPrefix (minus g q.acknowledgedthrough) q

||| Result of attempting one live publication.
|||
public export
data RebuildResult
  = NoBufferedWork
  | SnapshotPublished PublicationVersion
  | SnapshotAlreadyPublished PublicationVersion
  | HistoryBackpressured
  | PublicationBaseMismatch PublicationVersion PublicationVersion

||| Outcome of one history worker step.
|||
public export
data HistoryStep
  = HistoryIdle PublicationVersion
  | HistoryPublished PublicationVersion
  | HistoryRetry


||| Managed-worker failures that cannot be represented as normal progress.
|||
public export
data ManagedHistoryError
  = ManagedClockFailure String
  | ManagedInitializationFailure String
  | ManagedReplayFailure HistoryQueryError
  | ManagedBaseMismatch PublicationVersion PublicationVersion
  | ManagedCancelled

||| Configuration for the automatically driven optional runtime.
|||
public export
record ManagedHistoryConfig where
  constructor MkManagedHistoryConfig
  ||| Existing history batching and pending-entry capacity settings.
  |||
  historyconfig : HistoryConfig
  ||| Initial adaptive core rebuild threshold (clamped to one).
  initialwindow : Nat
  ||| Effective event target between checkpoints, zero disables them.
  |||
  checkpointinterval : Nat
  ||| Maximum polling iterations before attempting a partial batch.
  ||| Each iteration waits one millisecond, this is not a real-time bound.
  |||
  maxidleticks : Nat
