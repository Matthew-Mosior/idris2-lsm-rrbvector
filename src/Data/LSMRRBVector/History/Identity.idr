||| Pure identity allocation and positional replay
module Data.LSMRRBVector.History.Identity

import public Data.LSMRRBVector.History.Types
import Data.RRBVector
import Data.RRBVector.Internal
import Data.LSMRRBVector.Internal as Core

%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Ops.infixl.(|>)
%default total

||| Empty identity projection at generation zero.
|||
export
emptyIdentitySnapshot : IdentitySnapshotState
emptyIdentitySnapshot = MkIdentitySnapshotState 0 Empty 0

||| Allocates one fresh identity without modifying positional order.
|||
export
allocateElementId :  IdentitySnapshotState
                  -> (ElementId, IdentitySnapshotState)
allocateElementId s = (s.nextelementid, { nextelementid $= S } s)

||| Returns the identity at a valid logical position.
|||
export
identityAt :  Nat
           -> IdentitySnapshotState
           -> Maybe ElementId
identityAt i s = Data.RRBVector.lookup i s.identities

||| Resolves one operation using the core RRB insertion implementation.
||| An insertion that leaves length unchanged is treated as ineffective.
||| Invalid delete and update positions are treated as ineffective.
|||
export
resolveOperation : Operation a
                 -> IdentitySnapshotState
                 -> Maybe (ResolvedOperation a, IdentitySnapshotState)
resolveOperation (Prepend x) s =
  let (eid, s') = allocateElementId s
   in Just (ResolvedPrepend eid x, { identities := eid <| s.identities } s')
resolveOperation (Append x) s =
  let (eid, s') = allocateElementId s
   in Just (ResolvedAppend eid x, { identities := s.identities |> eid } s')
resolveOperation (Insert i x) s =
  let (eid, s') = allocateElementId s
      tree = Core.applyOperation (Insert i eid) s.identities
   in if Data.RRBVector.length tree == Data.RRBVector.length s.identities
         then Nothing
         else Just (ResolvedInsert (min i (Data.RRBVector.length s.identities)) eid x, { identities := tree } s')
resolveOperation (Delete i) s = do
  eid <- identityAt i s
  pure (ResolvedDelete i eid, { identities $= Core.applyOperation (Delete i) } s)
resolveOperation (Update i x) s = do
  eid <- identityAt i s
  pure (ResolvedUpdate i eid x, s)
