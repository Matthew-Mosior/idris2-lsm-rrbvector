||| Standalone executable for optional-history regression tests.
module LSMRRBVector.HistoryMain

import LSMRRBVector.HistoryPure
import LSMRRBVector.HistoryRuntime
import LSMRRBVector.HistoryConcurrency
import Data.LSMRRBVector.History.Internal
import Control.Monad.Elin
import IO.Async
import IO.Async.Loop.Poller
import IO.Async.Loop.Posix
import IO.Async.Posix
import System
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Fail the test executable on a failed assertion.
assertTest : String -> Bool -> Async Poll [Errno] ()
assertTest name True = liftIO (putStrLn ("PASS: " ++ name))
assertTest name False = liftIO (die ("FAIL: " ++ name))

||| Interpret a successful Boolean result; errors are test failures.
passed : Either e Bool -> Bool
passed (Right True) = True
passed _ = False

||| Execute the pure, interruption-boundary and actual async regressions.
covering
runTests : Async Poll [Errno] ()
runTests = do
  clock <- liftIO (runElinIO sampleTime)
  case clock of
    Left _ => liftIO (die "FAIL: clock acquisition")
    Right t => do
      assertTest "history replay" (passed (historyRegression t))
      assertTest "empty publication" (passed (emptyBatchRegression t))
      assertTest "checkpoint reconstruction" (passed (checkpointRegression t))
      assertTest "dense replay and core agreement" (passed (denseRegression t))
      assertTest "outbox transitions" (queueRegression t)
      runtime <- liftIO (runElinIO runtimeRegression)
      assertTest "recoverable publication" (passed runtime)
      adaptive <- liftIO (runElinIO adaptiveRegression)
      assertTest "adaptive batch accounting" (passed adaptive)
      canceled <- cancellationRegression
      assertTest "async cancellation" canceled
      contended <- contentionRegression
      assertTest "concurrent helpers" contended
      managed <- managedRegression
      assertTest "managed workers" managed

||| Run the tests using the configured POSIX async event loop.
covering
main : IO ()
main = do
  threads <- asyncThreads
  app threads [] posixPoller $ handle
    [\err => liftIO (die ("FAIL: async error: " ++ show err))] runTests
