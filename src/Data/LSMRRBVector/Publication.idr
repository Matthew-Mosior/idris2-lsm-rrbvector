||| History-independent description of a committed snapshot publication
module Data.LSMRRBVector.Publication

import public Data.LSMRRBVector.Types

import System.Posix.Timer
import System.Posix.Timer.Prim

%default total

||| Canonical ordered input of one successfully committed core rebuild.
||| The generation must be the successor of basegeneration.
|||
public export
record PublishedBatch a where
  constructor MkPublishedBatch
  ||| Generation against which the entries were replayed.
  |||
  basegeneration : Nat
  ||| Generation committed by replay.
  |||
  generation : Nat
  ||| Clock sample associated with publication, not an exact CAS instant.
  |||
  timestamp : IClock CLOCK_REALTIME
  ||| Entries in their actual core replay order.
  |||
  entries : List (Entry a)
