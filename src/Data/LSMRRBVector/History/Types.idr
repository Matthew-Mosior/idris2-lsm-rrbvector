||| Types for the optional historical projection of committed rebuilds
module Data.LSMRRBVector.History.Types

import public Data.LSMRRBVector.Publication
import Data.Linear.Ref1
import Data.RRBVector
import Data.SortedMap
import Derive.Prelude
import System.Posix.Timer
import System.Posix.Timer.Prim

%default total
%language ElabReflection

||| Logical version shared with the authoritative core snapshot.
|||
public export
PublicationVersion : Type
PublicationVersion = Nat

||| Physical version of independently published historical state.
|||
public export
HistoryGeneration : Type
HistoryGeneration = Nat

||| Stable identity allocated once by historical replay.
|||
public export
ElementId : Type
ElementId = Nat

||| Clock sample associated with a core snapshot publication.
|||
public export
PublicationTimestamp : Type
PublicationTimestamp = IClock CLOCK_REALTIME

||| Clock sample associated with a published deletion.
|||
public export
DeletionTimestamp : Type
DeletionTimestamp = PublicationTimestamp

||| Applied mutation with its stable logical identity and replay position.
||| Updates preserve identity, ordinary insertions allocate fresh IDs.
|||
public export
data ResolvedOperation a
  = ResolvedPrepend ElementId a
  | ResolvedAppend ElementId a
  | ResolvedInsert Nat ElementId a
  | ResolvedDelete Nat ElementId
  | ResolvedUpdate Nat ElementId a

%runElab derive "ResolvedOperation" [Show,Eq]

||| Immutable provenance of an identity's creation mutation.
|||
public export
record ElementMetadata where
  constructor MkElementMetadata
  ||| Stable logical identity.
  |||
  elementid : ElementId
  ||| Clock sample taken by the originating writer.
  |||
  originalwritetimestamp : PublicationTimestamp
  ||| Writer responsible for creation.
  |||
  originalthreadid : Int
  ||| Sequence assigned by that writer.
  |||
  originalwritesequence : Nat

||| Final published position of an identity created or updated in a batch.
||| Unrelated structural changes are reconstructed from events instead.
|||
public export
record PublicationMetadata where
  constructor MkPublicationMetadata
  ||| Version in which the record became visible.
  |||
  publicationversion : PublicationVersion
  ||| Clock sample associated with that publication.
  |||
  publicationtimestamp : PublicationTimestamp
  ||| Final position in the published snapshot.
  |||
  publishedposition : Nat

||| Records disappearance of an identity live at the preceding boundary.
|||
public export
record Tombstone where
  constructor MkTombstone
  ||| Identity removed from the published vector.
  |||
  elementid : ElementId
  ||| Version at which disappearance became visible.
  |||
  deletionversion : PublicationVersion
  ||| Clock sample associated with deletion publication.
  |||
  deletiontimestamp : DeletionTimestamp

||| One effective mutation in the canonical replay stream.
|||
public export
record HistoryEvent a where
  constructor MkHistoryEvent
  ||| Snapshot publication containing the mutation.
  |||
  publicationversion : PublicationVersion
  ||| Original ordinal within the ordered input batch.
  |||
  ordinal : Nat
  ||| Clock sample associated with publication.
  |||
  publicationtimestamp : PublicationTimestamp
  ||| Original write timestamp.
  |||
  writetimestamp : PublicationTimestamp
  ||| Originating writer.
  |||
  threadid : Int
  ||| Originating writer sequence.
  |||
  writesequence : Nat
  ||| Resolved effective mutation.
  |||
  operation : ResolvedOperation a

||| Positionally aligned identity projection at a publication boundary.
|||
public export
record IdentitySnapshotState where
  constructor MkIdentitySnapshotState
  ||| Core generation represented by this projection.
  |||
  publicationversion : PublicationVersion
  ||| Identities in logical vector order.
  |||
  identities : RRBVector ElementId
  ||| Next fresh identity, never decremented after deletion.
  |||
  nextelementid : ElementId

||| Persistent historical reconstruction checkpoint at a complete publication.
|||
public export
record HistoryCheckpoint a where
  constructor MkHistoryCheckpoint
  ||| Generation represented by this immutable root.
  |||
  publicationversion : PublicationVersion
  ||| Exclusive offset of all events represented by this root.
  |||
  nexteventoffset : Nat
  ||| Aligned logical identities and values at the checkpoint boundary.
  |||
  tree : RRBVector (ElementId, a)

||| Cumulative canonical history and secondary indexes.
|||
public export
record PublicationHistory a where
  constructor MkPublicationHistory
  ||| Origin metadata, including identities created and deleted in a batch.
  |||
  elementmetadata : SortedMap ElementId ElementMetadata
  ||| Effective events in publication and replay order.
  |||
  events : RRBVector (HistoryEvent a)
  ||| Inclusive start and exclusive end event offsets by generation.
  |||
  publicationindex : SortedMap PublicationVersion (Nat, Nat)
  ||| Final publication records for created or updated live identities.
  |||
  publications : SortedMap ElementId (RRBVector PublicationMetadata)
  ||| Published disappearance records by identity.
  |||
  tombstones : SortedMap ElementId (RRBVector Tombstone)
  ||| Persistent checkpoint roots indexed by publication.
  |||
  checkpoints : SortedMap PublicationVersion (HistoryCheckpoint a)

||| Complete immutable history through a contiguous core generation.
|||
public export
record HistoryState a where
  constructor MkHistoryState
  ||| Physical history publication counter, managed by the service.
  |||
  historygeneration : HistoryGeneration
  ||| Latest contiguous processed core generation.
  |||
  publicationversion : PublicationVersion
  ||| Identity projection at that generation.
  |||
  identitysnapshot : IdentitySnapshotState
  ||| Canonical historical data through that generation.
  |||
  publicationhistory : PublicationHistory a
  ||| Current identity/value projection for incremental reconstruction.
  |||
  currentvalues : RRBVector (ElementId, a)
  ||| Event offset of the most recent checkpoint.
  |||
  checkpointoffset : Nat
  ||| Target event count between checkpoints, zero disables new checkpoints.
  |||
  checkpointinterval : Nat

||| Failure to reconstruct or advance historical state.
|||
public export
data HistoryQueryError
  = HistoryNotAvailable PublicationVersion PublicationVersion
  | InvalidPublication PublicationVersion
  | NonContiguousPublication PublicationVersion PublicationVersion
  | InvalidHistoryEvent PublicationVersion Nat
  | MissingElementMetadata ElementId

%runElab derive "HistoryQueryError" [Show,Eq]

||| Reconstructed live element at a historical publication boundary.
|||
public export
record HistoricalElement a where
  constructor MkHistoricalElement
  ||| Stable creation provenance.
  |||
  metadata : ElementMetadata
  ||| Value at the requested publication.
  |||
  value : a
  ||| Position at the requested publication.
  |||
  position : Nat
  ||| Requested publication.
  |||
  publicationversion : PublicationVersion
