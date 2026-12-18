||| Independently driven history publication and bounded maintenance steps
module Data.LSMRRBVector.History.Service

import public Data.LSMRRBVector.History.Internal
import Data.LSMRRBVector.History.Replay
import Control.Monad.Elin
import Control.Monad.MCancel
import Data.Linear.Ref1
import Syntax.T1
import IO.Async
import IO.Async.Core
import IO.Async.Service
import IO.Async.Util
import IO.Async.Loop.Poller
import IO.Async.Loop.Posix
import IO.Async.Posix
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Process at most the configured number of contiguous publications.
||| Pending work survives interruption before history CAS, acknowledgement
||| is recoverable after CAS. Replay failures are reported to the caller.
|||
export
rebuildHistoryOnce :  LSMRRBVectorWithHistory World a
                   -> IO (Either HistoryQueryError HistoryStep)
rebuildHistoryOnce v = do
  acknowledgeHistory v
  base <- readHistoryState v
  bs <- pendingBatches v base.publicationversion
  case bs of
    [] => pure (Right (HistoryIdle base.publicationversion))
    _ => case replayHistoryBatches bs base of
      Left err => pure (Left err)
      Right next => do
        ok <- commitHistory v base next
        acknowledgeHistory v
        pure (Right (if ok then HistoryPublished next.publicationversion else HistoryRetry))

||| Advance history toward a fixed committed target using bounded attempts.
||| False indicates that more maintenance is required, not missing history.
|||
export
flushHistoryThrough :  Nat
                    -> PublicationVersion
                    -> LSMRRBVectorWithHistory World a
                    -> IO (Either HistoryQueryError Bool)
flushHistoryThrough Z target v = do
  h <- readHistoryState v
  pure (Right (h.publicationversion >= target))
flushHistoryThrough (S fuel) target v = do
  h <- readHistoryState v
  if h.publicationversion >= target then pure (Right True) else do
    r <- rebuildHistoryOnce v
    case r of
      Left err => pure (Left err)
      Right _ => flushHistoryThrough fuel target v

||| Execute a core rebuild with a fresh clock sample. Clock failures are
||| returned through Elin before input ownership changes.
|||
export
rebuildOnce :  Ord (Entry a)
            => LSMRRBVectorWithHistory World a
            -> Elin World [Errno] RebuildResult
rebuildOnce v = do
  t <- sampleTime
  runIO (ioToF1 (rebuildOnceAt v t))

||| Execute a bounded history maintenance step from an async worker.
||| The caller controls scheduling, no edge-triggered flag is required.
|||
export
historyWorkerStep :  LSMRRBVectorWithHistory World a
                  -> Async e [Errno] (Either HistoryQueryError HistoryStep)
historyWorkerStep v = liftIO (rebuildHistoryOnce v)

||| Continuously drive history until the caller's continuation returns
||| False or replay fails. The continuation should wait/yield before
||| returning True, including when the last step found no work.
||| No notification can be lost because each iteration reads the outbox.
|||
export covering
runHistoryWorker :  LSMRRBVectorWithHistory World a
                 -> (HistoryStep -> Async e [Errno] Bool)
                 -> Async e [Errno] (Either HistoryQueryError ())
runHistoryWorker v pause = do
  r <- historyWorkerStep v
  case r of
    Left err => pure (Left err)
    Right step => do
      again <- pause step
      if again then runHistoryWorker v pause else pure (Right ())

||| Drive core publications independently using a caller-supplied policy.
||| The policy may wait or stop, it receives the preceding result and
||| supplies the next clock sample. Frozen input survives cancellation.
|||
export covering
runCoreWorker :  Ord (Entry a)
              => LSMRRBVectorWithHistory World a
              -> (RebuildResult -> Async e [Errno] (Maybe PublicationTimestamp))
              -> Async e [Errno] ()
runCoreWorker v next = loop NoBufferedWork
  where
    ||| Attempt one publication after obtaining the next policy decision.
    covering
    loop : RebuildResult -> Async e [Errno] ()
    loop previous = do
      mt <- next previous
      case mt of
        Nothing => pure ()
        Just t => do
          result <- liftIO (rebuildOnceAt v t)
          loop result

||| Run a live worker with adaptive pressure and a periodic partial flush.
|||
||| A timed poll prevents missed notifications and low-pressure starvation.
|||
||| When the adaptive batching threshold has been reached, or the maximum
||| number of idle polling iterations has elapsed, the worker attempts
||| to publish a rebuilt snapshot.
|||
||| Clock failures and publication base mismatches are propagated to the
||| enclosing managed execution scope.
|||
covering
managedCore :  Ord (Entry a)
            => Nat
            -> Nat
            -> LSMRRBVectorWithHistory World a
            -> Async Poll [Errno] (Either ManagedHistoryError ())
managedCore limit ticks v = do
  ready <- liftIO (rebuildReady v)
  case ready || ticks >= max 1 limit of
    True => do
      clock <- liftIO (runElinIO sampleTime)
      case clock of
        Left err =>
          pure (Left (ManagedClockFailure (show err)))
        Right t => do
          r <- liftIO (rebuildOnceAt v t)
          case r of
            PublicationBaseMismatch expected actual =>
              pure (Left (ManagedBaseMismatch expected actual))
            _ => do
              sleep 1.ms
              managedCore limit 0 v
    False => do
      sleep 1.ms
      managedCore limit (S ticks) v

||| Drive the history worker independently, propagate replay errors to the
||| enclosing managed scope rather than silently dropping historical input.
|||
covering
managedHistory :  LSMRRBVectorWithHistory World a
               -> Async Poll [Errno] (Either ManagedHistoryError ())
managedHistory v = do
  r <- historyWorkerStep v
  case r of
    Left err => pure (Left (ManagedReplayFailure err))
    Right _ => do
      sleep 1.ms
      managedHistory v

||| Drain a quiescent optional vector after scoped user actions have ended.
|||
||| History backpressure is relieved before the next live rebuild attempt.
|||
||| The drain completes once no buffered mutation work remains and the
||| historical publication watermark covers the latest live snapshot.
|||
||| Detached writers must not continue using the vector during this drain.
|||
export covering
flushAll :  Ord (Entry a)
         => LSMRRBVectorWithHistory World a
         -> Async Poll [Errno] (Either ManagedHistoryError PublicationVersion)
flushAll v = do
  h <- historyWorkerStep v
  case h of
    Left err =>
      pure (Left (ManagedReplayFailure err))
    Right _ => do
      clock <- liftIO (runElinIO sampleTime)
      case clock of
        Left err =>
          pure (Left (ManagedClockFailure (show err)))
        Right t => do
          result <- liftIO (rebuildOnceAt v t)
          case result of
            PublicationBaseMismatch expected actual =>
              pure (Left (ManagedBaseMismatch expected actual))
            NoBufferedWork => do
              snapshot <- liftIO (readSnapshot v)
              history  <- liftIO (readHistoryState v)
              case history.publicationversion >= snapshot.generation of
                True =>
                  pure (Right snapshot.generation)
                False => do
                  sleep 1.ms
                  flushAll v
            _ => do
              sleep 1.ms
              flushAll v

||| Start workers under cancellation masking, then guarantee that every
||| owned fiber is canceled and joined even if the enclosing scope aborts.
|||
covering
managedScope :  Ord (Entry a)
             => Nat
             -> LSMRRBVectorWithHistory World a
             -> Async Poll [Errno] ()
             -> Async Poll [Errno] (Either ManagedHistoryError ())
managedScope ticks v work = uncancelable $ \poll => do
  core <- start (managedCore ticks 0 v)
  history <- start (managedHistory v)
  user <- start (work >> pure (Right ()))
  guarantee
    (poll (race (Left ManagedCancelled)
          [ joinWith core (pure (Left ManagedCancelled))
          , joinWith history (pure (Left ManagedCancelled))
          , joinWith user (pure (Left ManagedCancelled)) ]))
    (cancel core >> cancel history >> cancel user)

||| Run a finite user workload beside both managed workers. Completion
||| cancels and joins the other workers before a normal final drain.
||| Errors are returned explicitly, cancellation does not promise a drain.
|||
export covering
runManaged :  Ord (Entry a)
           => Nat
           -> LSMRRBVectorWithHistory World a
           -> Async Poll [Errno] ()
           -> Async Poll [Errno] (Either ManagedHistoryError PublicationVersion)
runManaged ticks v work = do
  result <- managedScope ticks v work
  case result of
    Left err => pure (Left err)
    Right () => flushAll v
