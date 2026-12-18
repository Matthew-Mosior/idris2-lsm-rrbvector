# A Log-Structured Merge Relaxed Radix Balanced Vector

This library provides a log-structured, snapshot-based concurrent vector that
combines thread-local write buffering, background log replay, and immutable
[relaxed radix balanced vector][rrb-paper] (RRBVector) snapshots to provide
high-throughput writes and lock-free consistent reads.
It uses generation-tracked snapshot publication and safe reclamation of retired
versions, allowing readers and writers to operate concurrently without
contending on the underlying vector structure.

Optional history adds stable element identities, effective mutation events,
publication metadata, tombstones, and generation-addressable reconstruction
without adding historical storage to ordinary vectors.

> [!NOTE]
> The internals of this library heavily utilize the [idris2-ref1][idris2-ref1],
> [idris2-elin][idris2-elin], and [idris2-async][idris2-async] libraries, so you
> may want to familiarize yourself with them first.

## What's a relaxed radix balanced vector?

```mermaid
flowchart TD
    U["User Operations"] --> API["API"]
    API --> R["Root"]

    R --> A["NodeA"]
    R --> B["NodeB"]
    R --> C["NodeC"]

    A --> L1["Leaf Block<br/>≤16 values"]
    A --> L2["Leaf Block<br/>≤16 values"]

    B --> L3["Leaf Block<br/>≤16 values"]
    B --> L4["Leaf Block<br/>≤16 values"]

    C --> L5["Leaf Block<br/>≤16 values"]
    C --> L6["Leaf Block<br/>≤16 values"]
```

Before diving into the over-arching log-structured merge relaxed radix balanced
vector (`LSMRRBVector`), it's important to understand the underlying data model
because every complexity claim comes directly from how the tree is organized.

### RRBVector - Summary


```mermaid
flowchart TD
    R[RRBVector root: size and shift] --> B[Balanced children]
    R --> U[Relaxed children and cumulative sizes]
    B --> L1[Leaf array]
    U --> L2[Leaf array]
    U --> L3[Leaf array]
```

A Relaxed Radix Balanced Vector (`RRBVector`) is a persistent, immutable vector
data structure that stores elements in a shallow wide tree (typically branching
by 16 or 32) to provide efficient random access, updates, appends,
concatenation, and slicing while structurally sharing most of its memory between
versions.

RRBVectors find use because they combine many of the performance characteristics
of arrays with the safety and persistence of immutable data structures, making
them particularly well-suited for functional programming, concurrent systems,
and applications that frequently create modified versions of large collections
without copying the entire structure.

| Operation | Complexity |
| --------- | ---------- |
| lookup    | O(log₁₆ n) |
| update    | O(log₁₆ n) |
| append    | O(log₁₆ n) |
| prepend   | O(log₁₆ n) |
| concat    | O(log₁₆ n) |
| split     | O(log₁₆ n) |
| take      | O(log₁₆ n) |
| drop      | O(log₁₆ n) |

> [!NOTE]
> This RRBVector implementation uses a branching factor of 16.

### Breaking down relaxed radix balanced

RRB = Relaxed Radix Balanced

Which means:

- Radix → Constant branching factor.
- Balanced → Tree height remains logarithmic.
- Relaxed → Unlike a strict radix trie, subtrees are allowed to have different
  sizes.

That relaxation is what enables efficient concatenation.

### Top-level Structure

```idris
data Children : Type -> Type where
  MkChildren :  {n : Nat}
             -> {auto 0 nonEmpty : LT 0 n}
             -> {auto 0 withinBlock : LTE n Data.RRBVector.Internal.blocksize}
             -> IArray n (Tree a)
             -> Children a

data RelaxedChildren : Type -> Type where
  MkRelaxedChildren :  {n : Nat}
                    -> {auto 0 nonEmpty : LT 0 n}
                    -> {auto 0 withinBlock :
                        LTE n Data.RRBVector.Internal.blocksize}
                    -> IArray n (Tree a)
                    -> IArray n Nat
                    -> RelaxedChildren a

data Tree : Type -> Type where
  Balanced   :  Children a
             -> Tree a
  Unbalanced :  RelaxedChildren a
             -> Tree a
  Leaf       :  Array a
             -> Tree a
```

```idris
data RRBVector a
  = Empty
  | Root Nat Shift (Tree a)
```

### Meaning of Shift

Shift indicates tree depth.

### Tree nodes

There are three tree variants:

- `Balanced`
- `Unbalanced`
- `Leaf`

### Balanced nodes

Balanced nodes contain children.

```text
Balanced (Array (Tree a))
```

Every child is assumed to represent the same capacity.

Example:

```text
Balanced
├─ Leaf[0..15]
├─ Leaf[16..31]
├─ Leaf[32..47]
└─ Leaf[48..63]
```

### Unbalanced nodes

This is the key RRB innovation.

```text
Unbalanced (Array (Tree a)) (Array Nat)
```

The second array stores cumulative subtree sizes.

Example:

```text
Children:
A size 8
B size 12
C size 11
```

Size table:

```text
[8,20,31]
```

Meaning:

```text
0-7    -> child A
8-19   -> child B
20-30  -> child C
```

#### Why Unbalanced nodes exist

Without them:

```text
A = 1,000,000 elements
B = 5 elements
```

Concatenation would require rebuilding the entire tree.

RRB instead creates:

```text
Root
├─ A
└─ B
```

and stores cumulative sizes.

Thus, `lookup` can still find elements efficiently.

### Leaf nodes

Leaves contain actual elements.

### Capacity growth

Each level multiplies capacity by 16.

| Level | Capacity/Elements |
| ----- | ----------------- |
| 1     | 16                |
| 2     | 256               |
| 3     | 4096              |
| 4     | 65536             |

### Structural sharing

Updates never mutate.

Take `update 500 x` for example, only nodes along one path are copied.

### Why concatenation works

The crucial idea is that a strict radix tree demands every subtree perfectly
aligned.  RRB relaxes this, this after `left >< right`, the result may contain:

```text
Root
├─ perfectly full subtree
├─ partially full subtree
├─ tiny subtree
└─ huge subtree
```

## LSMRRBVector

```mermaid
flowchart LR
    W[Concurrent writers] --> B[Thread mutation buffers]
    B --> R[Background rebuilder]
    R --> S[Immutable snapshot]
    S --> U[Readers]
    S --> T[Retired snapshots]
    T --> G[Generation-based reclamation]
```

The `LSMRRBVector` is a **log-structured, immutable, concurrent vector** built
on top of an underlying `RRBVector`. Rather than applying mutations directly to
the vector, writers append mutation records into per-thread logs. A background
rebuilder process periodically merges those logs into a new immutable RRB
snapshot and atomically publishes it for readers.

This design separates the system into four major subsystems:

1. Writers
2. Thread-local mutation buffers
3. Snapshot publication/Rebuild pipeline
4. Readers and reclamation

### Internal state layout

```mermaid
flowchart TD
    V[LSMRRBVector] --> B[Writer registry reference]
    V --> C[CombinedSnapshotState reference]
    V --> F[Rebuild scheduled flag]
    C --> S[Current snapshot]
    C --> R[Retired snapshots]
    C --> A[Reader announcements]
    C --> P[Write pressure and batch window]
```

### Writers

```mermaid
flowchart LR
    O[Operation] --> E[Entry with timestamp and sequence]
    E --> B[Active buffer]
    B --> R[Rotate and collect]
    R --> S[Sort and replay]
    S --> V[Published immutable vector]
```

The write path is intentionally designed to avoid touching the published
snapshot.

When a thread performs one of the following possible operations:

- `append`
- `prepend`
- `insert`
- `delete`
- `update`

The operation is converted into an `Operation` value and wrapped in an `Entry`.

The write never modifies the current `RRBVector`.  Instead, it is appended into
a thread-owned mutation log.

This provides several important properties:

- O(1) writes
  - Appending into a `SnocList` buffer is amortized O(1).
- No snapshot contention
  - Writers never contend on the immutable snapshot.
- No global vector mutation
  - The current snapshot remains completely immutable.
- Batch-friendly
  - Thousands of writes can accumulate before rebuild.

#### Thread-local mutation buffers

```mermaid
flowchart LR
    T1[Thread A] --> B1[Buffer A]
    T2[Thread B] --> B2[Buffer B]
    T3[Thread C] --> B3[Buffer C]
    B1 --> R[Rebuilder]
    B2 --> R
    B3 --> R
```

Every participating thread owns a `ThreadContext a`.

```idris
record ThreadContext a where
  constructor MkThreadContext
  threadid : Int
  sequence : Nat
  buffers  : WriteBuffers a
```

The sequence counter provides deterministic ordering among operations
originating from the same thread.

For example:

| Sequence | Operation |
| -------- | --------- |
| 0        | Append a  |
| 1        | Append b  |
| 2        | Delete 0  |

Even if timestamps are identical, replay order remains deterministic.

##### Why per-thread buffers?

A single global mutation log would become a hotspot.

Instead:

```text
Thread A -> Buffer A
Thread B -> Buffer B
Thread C -> Buffer C
```

Each thread appends independently.

The rebuild process later merges all buffers together.

This is conceptually similar to:

- LSM-tree memtables.
- Per-core logging systems.
- Lock-free batching queues.

#### Write pressure and adaptive batching

```mermaid
flowchart TD
    W[Enqueue mutation] --> P[Increment write pressure]
    P --> Q{Threshold reached?}
    Q -->|Yes| S[Schedule rebuild]
    Q -->|No| B[Continue buffering]
    S --> R[Publish batch]
    R --> A{Observed pressure}
    A -->|Above window| G[Double target]
    A -->|Below half| H[Halve target, minimum one]
    A -->|Otherwise| K[Keep target]
```

State lives inside `CombinedSnapshotState`, that has the fields `writepressure`,
`rebuildpending`, `batchwindow`, and every write increments global write
pressure.

Example:

Given batchwindow = 64, after 64 writes, the system would mark rebuildpending =
True, and schedules rebuild work.

##### Adaptive growth

Given a heavy Heavy write load of window = 64 and pressure = 200, window becomes
128, thus the system rebuilds less frequently.

##### Adaptive shrink

Given a light write load of window = 128 and pressure = 10, window becomes 64,
thus the system rebuilds more aggressively.

###### Write pressure and adaptive batching - Summary

The adaptive growth/shrink mechanisms allows the vector to automatically balance
latency, rebuild cost, and throughput, and system doesn't require manual tuning.

### Snapshot publication/Rebuild pipeline

Scheduling is deliberately separate from rebuilding.

The `rebuildscheduled` flag prevents duplicate scheduling.

Without this guard 100 writers might produce 100 rebuild requests.

Instead, the first writer schedules the rebuild, while later writers observe
already scheduled, which creates natural request coalescing.

#### Buffer rotation

Rotation is the critical ownership-transfer step.

Before rotation:

```mermaid
flowchart LR
    W1[Writer A] --> A[Active log A]
    W2[Writer B] --> B[Active log B]
    R[Rebuilder] --> C[Registry awaiting rotation]
    C --> A
    C --> B
```

After rotation:

```mermaid
flowchart LR
    W1[Writer A] --> A[Fresh active log A]
    W2[Writer B] --> B[Fresh active log B]
    R[Rebuilder] --> O1[Extracted log A]
    R --> O2[Extracted log B]
```

The rebuilder obtains exclusive ownership of the old buffer.

Writers immediately continue using a fresh buffer, which avoid global pauses,
writer blocking, and rebuild contention.

#### Entry collection

```mermaid
flowchart LR
    A[Extracted log A] --> C[Collect entries]
    B[Extracted log B] --> C
    D[Extracted log C] --> C
    C --> L[Combined unsorted entry list]
```

After rotation the rebuilder owns many buffers, and collection flattens them
into one list.  At this stage ordering is not yet globally deterministic.

#### Deterministic sorting

```mermaid
flowchart LR
    L[Collected entries] --> T[Sort by timestamp]
    T --> I[Break ties by thread ID]
    I --> S[Break remaining ties by sequence]
    S --> O[Canonical replay order]
```

The collected entries are sorted by:

1. timestamp
2. thread ID
3. sequence

This produces a globally stable replay order.

Example:

```text
T1 Seq0
T2 Seq0
T1 Seq1
T2 Seq1
```

Even under extreme concurrency, replay results remain deterministic.

This is critical because immutable snapshots must be reproducible.

#### Replay into an RRBVector

```mermaid
flowchart LR
    S[Base immutable vector] --> R[Replay ordered operations]
    E[Sorted entries] --> R
    R --> N[Successor immutable vector]
    S -.->|Shared unchanged nodes| N
```

After sorting, operations are replayed.

The rebuild stage is effectively acting as a log replayer, which is where the
log-structure merge (LSM) part of `LSMRRBVector` becomes most visible.

#### Snapshot publication

```mermaid
flowchart LR
    A[Current snapshot G42] --> C[Atomic publication]
    B[Rebuilt snapshot G43] --> C
    C --> N[Current snapshot G43]
    C --> R[Retired snapshot G42]
```

Publication is atomic.

Internally, `old snapshot` becomes `retired snapshot`, while `new snapshot`
becomes `current snapshot`.

Generation increases, for example `42 -> 43`, and readers always observe
`snapshot and generation` as a consistent pair.

They can never see `new snapshot and old generation` or `old snapshot and new
generation` because publication replaces the entire `SnapshotState` atomically.

#### Reader tracking

```mermaid
sequenceDiagram
    participant R as Reader
    participant S as Combined snapshot state
    R->>S: Capture snapshot and announce generation
    S-->>R: Immutable generation and root
    R->>R: Read captured root
    R->>S: Remove reader announcement
```

Readers participate in generation tracking, since each active reader records the
generation within the `ReaderState`.

This tells reclamation exactly which snapshots might still be visible.

#### Retired snapshots

```mermaid
flowchart LR
    C[Current G16] --> N[Publish G17]
    N --> T[Retired G16]
    R[Reader of G16] --> T
    N --> U[Current G17]
```

Every publication retires the previous snapshot.

Retired snapshots exist because readers may still hold references to older
generations, thus retirement ensure readers are allowed to "lag" the most recent
publication.

#### Generation-based reclamation

```mermaid
flowchart TD
    R[Active readers: 15, 18, 20] --> M[Oldest active generation: 15]
    T[Retired generations 10 to 16] --> M
    M --> A[Release retired generations 10 to 14]
    M --> B[Retain generations 15 and 16]
```

Reclamation uses the oldest active reader generation.

Example:

| Reader | Generation  |
| ------ | ----------- |
| 1      | 15          |
| 2      | 18          |
| 3      | 20          |

Retired snapshots (generations): `10 - 16`

Reader `1` is reading the oldest generation, `15`.

Thus, generations `10 - 14` can be safely reclaimed.

### Readers

Readers never block the rebuilder service, they read the from one of the not-yet
reclaimed immutable RRB snapshots instead.

#### Reader architecture

```mermaid
flowchart LR
    S[Published immutable root] --> R1[Reader A]
    S --> R2[Reader B]
    W[Rebuilder] --> N[Successor root]
    N -.->|Structural sharing| S
```

## Optional history

The normal `Data.LSMRRBVector` API remains available without historical
storage. Import `Data.LSMRRBVector.History` to opt into stable logical
identities, historical mutation events, publication metadata, tombstones,
and generation-addressable queries. The optional runtime reuses the core
mutation types, replay operations, ordering and adaptive-window policy,
but owns separate publication references. Both variants store ordinary
`RRBVector a` values in their live snapshots.

```mermaid
flowchart TD
    W[Writers] --> B[Active mutation logs]
    B --> F[Recoverable frozen input]
    F --> R[Sort and replay]
    R --> L[Live snapshot and outbox CAS]
    L --> V[Current value vector]
    L --> Q[Committed mutation batches]
    Q --> H[Independent history worker]
    H --> I[Identity shadow and event log]
    I --> C[Checkpoints and indexes]
    C --> P[Historical state CAS]
    P --> A[Acknowledge outbox prefix]
    A --> L
    V --> U[Live readers]
    P --> X[Historical queries]
```

### Construction and managed services

The ordinary creation API is unchanged. The optional module offers both
explicit maintenance steps and managed workers. Configuration is separate
from the ordinary vector:

```idris
import Data.LSMRRBVector.History as H

historyConfig : HistoryConfig
historyConfig = MkHistoryConfig 16 (BoundedPendingHistory 65536)

managedConfig : ManagedHistoryConfig
managedConfig = MkManagedHistoryConfig historyConfig 64 1024 16
```

`HistoryConfig` controls the maximum number of snapshot publications in
one historical processing step and the pending-entry capacity policy.
`ManagedHistoryConfig` additionally sets the initial core batch window,
checkpoint event target, and the number of idle polling iterations before
a partial batch is attempted. Zero checkpoint interval disables periodic
checkpoints. Zero core window or history batch window is clamped to one.

`newEmpty` constructs a manually driven vector in `Elin World [Errno]`
with default core window 64 and checkpoint target 1024. `newManaged`
accepts the complete managed configuration. `runEmptyWithHistory` creates
a vector and runs a finite `Async Poll [Errno] ()` workload beside the
workers. `runWithHistory` instead takes an existing handle constructed by
`newManaged`. The workers use fiber-friendly timed polling rather than a
one-shot scheduling notification, so partial batches can make progress
even when the threshold is never reached. Normal workload completion
cancels the workers and drains both streams to a final generation.
Application cancellation or errors do not guarantee a final drain.
Do not leave detached writers running after the scoped workload exits.

See the [history-enabled user API](#history-enabled-api) for the public
construction, mutation, maintenance, and query functions.

Use an explicit writer ID when buffering a mutation. `bufferProgress`
returns the active entry count, current adaptive threshold, and whether
frozen work is retained. The managed worker uses the same adaptive-window
policy as the core, applying it exactly once when a frozen input's
committed generation is acknowledged. Pending active entries are not
cleared by acknowledgement. Timed polling is a scheduling policy, not a
hard latency guarantee.

### Atomic publication and recoverable handoff

Three `ref1` mutable references are used in the optional runtime. Shared
state transitions use CAS, immutable roots can be captured without copying
the underlying vector. Writer buffers are logically per-writer, but their
registry is shared CAS state: concurrent writers may contend on that
reference. The optional runtime does not use `Control.Monad.ST`.

```mermaid
flowchart LR
    subgraph WR[Writer CAS state]
        A[Active logs and sequence counters]
        F[Frozen input and base generation]
        P[Active pressure and batch window]
    end
    subgraph LR[Live CAS state]
        S[Generation and value root]
        Q[Committed outbox]
    end
    subgraph HR[History CAS state]
        I[Identity projection]
        V[Current historical identity-value root]
        E[Events, indexes, checkpoints]
    end
    WR --> LR
    LR --> HR
    HR -->|Acknowledge covered generations| LR
```

Rotation installs frozen input in the writer reference atomically with
clearing the active logs. Sorting and replay occur outside the CAS.
The live snapshot and its committed mutation batch share one CAS boundary,
so a successful publication cannot omit its outbox entry. History replay
and historical publication occur separately. A stale helper cannot
replace a newer live or historical generation.

```mermaid
sequenceDiagram
    participant W as Writer reference
    participant R as Live rebuilder
    participant L as Live reference
    participant H as History worker
    participant S as History reference
    R->>W: Freeze active input atomically
    W-->>R: Retained input
    R->>R: Sort and replay
    R->>L: CAS successor snapshot and outbox
    R->>W: Acknowledge committed frozen input
    H->>L: Capture contiguous batches
    H->>H: Resolve identities and build history
    H->>S: CAS historical state
    H->>L: Acknowledge covered outbox prefix
```

A helper canceled after rotation can leave the frozen input for another
helper. If canceled after live publication, the next helper can observe
the committed generation and acknowledge the retained input. The history
worker never removes batches before committing their projection. A repeat
acknowledgement after a historical CAS is safe. The outbox caches entry
counts and removes only the acknowledged prefix, without rebuilding later
entries or traversing their mutation lists. These are in-memory
recovery mechanisms, not disk-backed crash recovery.

### Identity and historical replay

The live vector does not contain historical metadata. The historical
worker allocates monotonically increasing `ElementId` values and maintains
an aligned identity shadow. An update preserves the affected identity,
ordinary effective insertions always allocate fresh identities. Deleting and
inserting an equal value does not imply identity reuse. Equal values at
different positions have distinct identities, and identities are local to
a vector instance. Generation zero represents an empty vector, its event
range is empty.

Each committed `PublishedBatch` contains its base generation, successor
generation, publication clock sample, and entries in the exact order used
by core replay. Within a batch, entries are ordered by write timestamp,
writer ID, and writer sequence. Positional operations refer to the vector
as it exists at their point in replay, not necessarily the snapshot seen
when they were enqueued. History uses the same core insertion semantics
(including normalization to the end when applicable). Invalid deletes
and updates, and insertions that do not change length, produce no effective
history event. A publication may therefore have an empty event range.

A `HistoryEvent` records the logical publication version, original batch
ordinal, publication and write clock samples, writer ID and sequence, and
resolved operation. Ordinals can have gaps when entries are ineffective.
Publication timestamps are clock samples associated with a batch, not
exact CAS instants, generation order, not wall-clock order, determines
historical availability.

```mermaid
flowchart TD
    A[Ordered committed entries] --> B[Resolve positional mutations]
    B --> C[Advance identity shadow]
    B --> D[Append effective historical events]
    D --> E[Update identity-value projection]
    C --> F[Finalize affected live positions]
    F --> G[Publication indexes and tombstones]
    E --> H[Persistent reconstruction checkpoints]
    G --> I[Immutable HistoryState]
    H --> I
```

For example, a prepend changes the position of existing identities from
`[0, 1]` to `[2, 0, 1]`. The event is a prepend, not a move. Historical
position queries reconstruct the actual layout at the requested generation.
Publication metadata is recorded for created or updated identities still
live at the final batch boundary. Tombstones record identities that were
live at the preceding published boundary and ceased to be live. An identity
created and deleted within one batch has origin metadata and effective
mutation events, but neither a published lifecycle record nor a tombstone.

| Example publication | Identity/value order | Effective operation |
| --- | --- | --- |
| 0 | `[]` | None |
| 1 | `[(0, A), (1, A)]` | Two appends |
| 2 | `[(2, B), (0, A), (1, A)]` | Prepend B |
| 3 | `[(2, B), (0, C), (1, A)]` | Update position 1 |
| 4 | `[(2, B), (1, A)]` | Delete position 1 |

Identity 0 has its original insertion provenance, publication records for
1 and 3, and a tombstone at 4. Its position at generation 2 is reconstructed
as 1 even though the prepend did not create a publication record for it.
Identity 1 remains distinct despite originally having the same value.

Sparse batches track affected positions directly and shift only those
positions after structural operations. Dense batches instead use one
sequential final identity traversal. The heuristic compares the number
of input entries times structural mutations against the live size plus
batch size. This avoids a full-vector scan for small updates without
forcing quadratic position shifting for dense structural batches.

### Historical queries and checkpoints

`PublicationVersion` is the logical core generation shared by the live
and historical streams. `HistoryGeneration` is the independent physical
history publication counter, one history step can cover multiple logical
generations. Neither counter is a wall-clock timestamp. A historical view
covers a contiguous prefix of committed live generations. If live generation is
105 and
history covers 102, a query for 100 can succeed, while a query for 105
returns `HistoryNotAvailable 105 102`. An absent element in an available
historical snapshot is represented by `Right Nothing`, not a lag error.
Capture another history view after it catches up, an earlier immutable
view will not change in place.

```mermaid
flowchart LR
    A[Live G105] --> Q[Query G105]
    B[History through G102] --> Q
    Q -->|105 exceeds 102| E[HistoryNotAvailable]
    B --> C[Process G103 through G105]
    C --> D[History through G105]
    D --> R[Reconstruct G105]
```

The canonical effective-event stream is retained independently of core
snapshot reclamation. Checkpoints hold persistent identity/value roots
and an exclusive event offset. Queries select the latest checkpoint no
newer than their target and replay the remaining events. The latest
historical root is already available. Checkpoints occur only at completed
publication boundaries, so a large batch may exceed the event target.
The checkpoint index is currently searched linearly in checkpoint count.
Generation zero supplies the initial empty checkpoint even when periodic
checkpoint creation is disabled. Value-only and identity-only projections
of reconstructed roots require traversal, identity-based element and
position queries currently scan the reconstructed vector rather than using
a direct identity-to-position index. Historical query cost is therefore
not generally the logarithmic cost of a live positional lookup.

```mermaid
flowchart LR
    C0[Checkpoint G0] --> E1[Events]
    E1 --> C1[Checkpoint G100]
    C1 --> E2[Events]
    E2 --> C2[Checkpoint G200]
    C2 --> E3[Events through G235]
    E3 --> R[Historical result G235]
    C2 --> E4[Later events]
    E4 --> C3[Checkpoint G300]
```

### Backpressure and resource usage

`UnboundedPendingHistory` permits the outbox to grow while history lags.
`BoundedPendingHistory n` prevents committing additional batches beyond
the configured pending-entry limit, except that one oversized batch is
allowed when the outbox is empty. This prevents an oversized batch from
blocking forever. `HistoryBackpressured` leaves frozen input recoverable,
the managed history worker can release capacity independently. This is a
soft pending-entry limit, not a total memory bound. The limit counts input
entries, including ineffective mutations, rather than effective history
events or bytes. Active logs, frozen
input, checkpoints, cumulative historical events, and reader-held roots
consume additional memory. There is no history retention or pruning policy
in this version.

The history-disabled core has no new history state or history worker.
The history-enabled runtime retains its current identity shadow, a current
identity/value projection, and shared checkpoint roots. Historical values
remain reachable through events and checkpoints even after deletion from
the live vector. Live snapshot capture relies on persistent values and GC
reachability in the optional runtime, the ordinary runtime retains its
existing explicit generation-reclamation machinery.

## User API

The history-independent API is provided by `Data.LSMRRBVector`. The
history-enabled API is provided by `Data.LSMRRBVector.History`. Import
only the variant needed, or qualify the modules to distinguish shared
names such as `append`, `lookup`, and `length`.

### History-independent API

#### History-independent API - Creation

- `runEmptyWith`
- `runFastWritesEmpty`
- `runLowLatencyEmpty`
- `runEmpty`

#### History-independent API - Reader

- `toList`
- `length`
- `lookup`
- `null`

#### History-independent API - Writer

- `append`
- `prepend`
- `insert`
- `delete`
- `update`

### History-enabled API

`HistoryVector a` is the opaque handle for the optional runtime. Its live
snapshot is still an ordinary `RRBVector a`. The following tables describe
the user-facing operations in `Data.LSMRRBVector.History`, including the
historical query functions re-exported by that module.

#### History-enabled API - Creation

| Function or type | Purpose |
| --- | --- |
| `HistoryConfig` | History batch window and pending-entry policy |
| `ManagedHistoryConfig` | Core window, checkpoint target, idle polling |
| `HistoryBackpressure` | Unbounded or bounded pending input entries |
| `newEmpty cfg` | Construct a manually driven empty vector in Elin |
| `newManaged cfg` | Construct with explicit managed settings in Elin |
| `runEmptyWithHistory cfg work` | Create, run workers, and drain |
| `runWithHistory cfg v work` | Run workers on an existing managed handle |

`newManaged` constructs the handle, it does not start background workers.
Managed runners return `Either ManagedHistoryError PublicationVersion`
inside `Async Poll [Errno]`. On success the returned generation is covered
by both publication streams. Use the same managed configuration for
construction and execution of an existing handle.

#### History-enabled API - Reader

All live readers run in `IO` and do not consult historical state.

| Function | Result |
| --- | --- |
| `toList v` | Current values as a list |
| `length v` | Current published length |
| `lookup i v` | Optional value at position `i` |
| `null v` | Whether the published vector is empty |
| `readSnapshotWithGeneration v` | Consistent generation and value root |

Each call captures a snapshot independently. Use
`readSnapshotWithGeneration` when multiple reads must use the same root
or when its generation is needed for a subsequent historical query.

#### History-enabled API - Writer

| Function | Purpose |
| --- | --- |
| `append v tid x` | Buffer an append |
| `prepend v tid x` | Buffer a prepend |
| `insert v tid i x` | Buffer a positional insertion |
| `delete v tid i` | Buffer a positional deletion |
| `update v tid i x` | Buffer an identity-preserving update |
| `enqueue v tid op` | Buffer an arbitrary core `Operation a` |
| `enqueueAsync v tid op` | Buffer a core operation from Async |

The first six functions return `Elin World [Errno] ()`.
`enqueueAsync` returns `Either ManagedHistoryError ()` inside Async,
inspect the result rather than silently discarding a clock failure.
`tid : Int` is the explicit writer ID. Use distinct IDs for independent
logical writers. Enqueue success means the entry was buffered, not that
it has been published or applied to a valid position.

#### Publication and maintenance API

| Function | Purpose |
| --- | --- |
| `rebuild v` | Attempt one live publication in Elin |
| `rebuildHistory v` | Attempt one bounded history step in IO |
| `flushHistory fuel g v` | Attempt to cover generation `g` in IO |
| `flushWithHistory v` | Drain a quiescent vector in Async |
| `runCoreWorker v next` | Drive live publication with caller policy |
| `runHistoryWorker v next` | Drive historical publication with caller policy |
| `bufferProgress v` | Active count, batch window, frozen-input flag |
| `publicationProgress v` | Live generation and history watermark |

`rebuild` returns `RebuildResult`: `NoBufferedWork`, `SnapshotPublished`,
`SnapshotAlreadyPublished`, `HistoryBackpressured`, or
`PublicationBaseMismatch`. Backpressure is recoverable: process history
and retry live publication. A base mismatch is an explicit error condition.

`rebuildHistory` returns `Either HistoryQueryError HistoryStep`.
`HistoryStep` distinguishes `HistoryIdle`, `HistoryPublished`, and
`HistoryRetry`. The last result permits retry after contention.
`flushHistory` returns `Right True` if the target was covered, `Right False`
if the work budget was exhausted before coverage, or `Left` on error.
It does not publish buffered live mutations. Fuel counts history steps,
not events, and zero fuel only checks the watermark.

The core worker callback receives the previous rebuild result and returns
an optional publication timestamp (`Nothing` stops the loop). The history
worker callback receives a history step and returns whether to continue.
Caller-directed loops should wait or yield between attempts.
`flushWithHistory` requires a quiescent workload for termination and
returns the final covered generation or a managed error.

The pair from `publicationProgress` is sampled history-first and
live-second, so the historical watermark cannot exceed the reported live
generation. It is not an atomic capture of both references.

#### Historical query API

Capture an immutable `HistoryState a` using `readHistory v` in IO. All
subsequent queries in this table are pure and operate on that captured
view (`h`), not on the mutable vector handle. Here `g` is a publication
version, `eid` is an element identity, and `i` is a positional index.

| Function | Result |
| --- | --- |
| `historyThrough h` | Latest covered logical generation |
| `historyAvailable g h` | Whether generation `g` is covered |
| `eventsAtPublication g h` | Effective events for one publication |
| `historicalSnapshot g h` | Historical identity/value RRBVector |
| `snapshotAt g h` | Historical value RRBVector |
| `identitySnapshotAt g h` | Historical identity RRBVector |
| `identityAtPublication g i h` | Optional identity at index `i` |
| `elementAtPublication g eid h` | Optional historical element record |
| `positionAt g eid h` | Optional actual historical position |
| `isLiveAt g eid h` | Whether the identity was live |
| `elementMetadata eid h` | Optional original insertion provenance |
| `elementPublications eid h` | Significant publication records |
| `elementTombstones eid h` | Published deletion records |

Generation-addressed reconstruction and event queries return
`Either HistoryQueryError ...`. A request beyond the watermark produces
`HistoryNotAvailable requested available`. An absent identity or index
in a covered generation produces `Right Nothing` where applicable,
`isLiveAt` instead returns `Right False`. The metadata and lifecycle
index queries do not take a generation: they describe all information
retained in the captured view. Unknown identities have no metadata and
empty publication and tombstone vectors.

#### Historical data model

| Type | Purpose |
| --- | --- |
| `ElementId` | Stable, monotonically allocated logical identity |
| `PublicationVersion` | Logical live snapshot generation |
| `HistoryGeneration` | Independent physical history counter |
| `HistoryEvent a` | Effective mutation and ordering/provenance fields |
| `ResolvedOperation a` | Mutation with resolved identity and position |
| `ElementMetadata` | Original write timestamp, writer ID and sequence |
| `PublicationMetadata` | Version, timestamp and final published position |
| `Tombstone` | Removed identity, deletion version and timestamp |
| `HistoricalElement a` | Origin metadata, value, position and version |
| `IdentitySnapshotState` | Aligned identity root and next fresh ID |
| `HistoryCheckpoint a` | Identity/value root and exclusive event offset |
| `PublicationHistory a` | Canonical events and secondary indexes |
| `HistoryState a` | Complete immutable historical projection |

#### Reading history

The following fragment assumes `v` is an existing `HistoryVector a`.
Capture a live generation, attempt bounded historical catchup, and then
query a fresh immutable history view:

```idris
(g, _) <- H.readSnapshotWithGeneration v
caughtUp <- H.flushHistory 16 g v
h <- H.readHistory v
let historical = H.snapshotAt g h
```

Inspect `caughtUp` and `historical` independently. If the target is not
covered, more history processing may be necessary, re-capture the view
after processing. A managed runtime normally advances history on its own.
The manual catchup call is useful when a specific generation is required.

[rrb-paper]: https://hypirion.com/pdf/RMTrees.pdf
[idris2-ref1]: https://github.com/stefan-hoeck/idris2-ref1
[idris2-elin]: https://github.com/stefan-hoeck/idris2-elin
[idris2-async]: https://github.com/stefan-hoeck/idris2-async
