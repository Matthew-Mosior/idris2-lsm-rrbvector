||| Generation-addressable queries over immutable cumulative history
module Data.LSMRRBVector.History.Query

import public Data.LSMRRBVector.History.Replay
import Data.RRBVector
import Data.RRBVector.Internal
import Data.SortedMap
import Data.Maybe

%hide Prelude.Ops.infixr.(<|)
%hide Prelude.Ops.infixl.(|>)
%default total

||| Latest contiguous publication available to this immutable history view.
|||
export
historyThrough :  HistoryState a
               -> PublicationVersion
historyThrough h = h.publicationversion

||| Whether a generation is covered by this view, including generation zero.
|||
export
historyAvailable :  PublicationVersion
                 -> HistoryState a
                 -> Bool
historyAvailable g h = g <= h.publicationversion

||| Validate availability and retrieve the canonical event range.
|||
rangeAt :  PublicationVersion
        -> HistoryState a
        -> Either HistoryQueryError (Nat, Nat)
rangeAt g h =
  if not (historyAvailable g h)
     then Left (HistoryNotAvailable g h.publicationversion)
     else case Data.SortedMap.lookup g h.publicationhistory.publicationindex of
            Nothing => Left (InvalidPublication g)
            Just r => Right r

||| Return a consecutive event range, reporting invalid offsets explicitly.
|||
readRange :  PublicationVersion
          -> Nat
          -> Nat
          -> RRBVector (HistoryEvent a)
          -> RRBVector (HistoryEvent a)
          -> Either HistoryQueryError (RRBVector (HistoryEvent a))
readRange g i Z source acc = Right acc
readRange g i (S k) source acc =
  case Data.RRBVector.lookup i source of
    Nothing => Left (InvalidHistoryEvent g i)
    Just e => readRange g (S i) k source (acc |> e)

||| Effective mutation events belonging to a single publication.
|||
export
eventsAtPublication :  PublicationVersion
                    -> HistoryState a
                    -> Either HistoryQueryError (RRBVector (HistoryEvent a))
eventsAtPublication g h = do
  (start, end) <- rangeAt g h
  readRange g start (minus end start) h.publicationhistory.events Empty

||| Select the latest checkpoint not newer than the requested generation.
||| The map traversal is linear in checkpoint count, not event count.
|||
nearestCheckpoint :  PublicationVersion
                  -> PublicationHistory a
                  -> HistoryCheckpoint a
nearestCheckpoint g h =
  foldl (\best, (version, cp) =>
    if version <= g && version >= best.publicationversion then cp else best)
    (MkHistoryCheckpoint 0 0 Empty) (Data.SortedMap.toList h.checkpoints)

||| Reconstruct from the nearest preceding checkpoint or the current root.
|||
export
historicalSnapshot :  PublicationVersion
                   -> HistoryState a
                   -> Either HistoryQueryError (RRBVector (ElementId, a))
historicalSnapshot g h = do
  (_, end) <- rangeAt g h
  if g == h.publicationversion then Right h.currentvalues else
    let cp = nearestCheckpoint g h.publicationhistory
     in reconstruct g cp.nexteventoffset (minus end cp.nexteventoffset)
                    h.publicationhistory.events cp.tree

||| Reconstruct historical values after the original core snapshot is retired.
|||
export
snapshotAt :  PublicationVersion
           -> HistoryState a
           -> Either HistoryQueryError (RRBVector a)
snapshotAt g h = map (Data.RRBVector.map snd) (historicalSnapshot g h)

||| Reconstruct historical logical identities in vector order.
|||
export
identitySnapshotAt :  PublicationVersion
                   -> HistoryState a
                   -> Either HistoryQueryError (RRBVector ElementId)
identitySnapshotAt g h =
  if g == h.publicationversion then Right h.identitysnapshot.identities
     else map (Data.RRBVector.map fst) (historicalSnapshot g h)

||| Find an identity and value in a reconstructed vector using bounded recursion.
|||
findElement :  ElementId
            -> Nat
            -> Nat
            -> RRBVector (ElementId, a)
            -> Maybe (Nat, a)
findElement eid i Z tree = Nothing
findElement eid i (S k) tree =
  case Data.RRBVector.lookup i tree of
    Nothing => Nothing
    Just (actual, x) => if actual == eid then Just (i, x)
                       else findElement eid (S i) k tree

||| Return an identity's value, origin and position at the requested generation.
||| Nothing means not live, unavailable history produces a separate error.
|||
export
elementAtPublication :  PublicationVersion
                     -> ElementId
                     -> HistoryState a
                     -> Either HistoryQueryError (Maybe (HistoricalElement a))
elementAtPublication g eid h = do
  tree <- historicalSnapshot g h
  case findElement eid 0 (Data.RRBVector.length tree) tree of
    Nothing => Right Nothing
    Just (i, x) => case Data.SortedMap.lookup eid h.publicationhistory.elementmetadata of
      Nothing => Left (MissingElementMetadata eid)
      Just m => Right (Just (MkHistoricalElement m x i g))

||| Return an identity's actual historical position, not a stale index entry.
|||
export
positionAt :  PublicationVersion
           -> ElementId
           -> HistoryState a
           -> Either HistoryQueryError (Maybe Nat)
positionAt g eid h = map (map position) (elementAtPublication g eid h)

||| Test whether an identity was live at a covered publication.
|||
export
isLiveAt :  PublicationVersion
         -> ElementId
         -> HistoryState a
         -> Either HistoryQueryError Bool
isLiveAt g eid h = map isJust (positionAt g eid h)

||| Return the identity occupying an index at a covered publication.
|||
export
identityAtPublication :  PublicationVersion
                      -> Nat
                      -> HistoryState a
                      -> Either HistoryQueryError (Maybe ElementId)
identityAtPublication g i h = map (Data.RRBVector.lookup i) (identitySnapshotAt g h)

||| Return origin metadata for a known identity, even after deletion.
|||
export
elementMetadata :  ElementId
                -> HistoryState a
                -> Maybe ElementMetadata
elementMetadata eid h = Data.SortedMap.lookup eid h.publicationhistory.elementmetadata

||| Return the significant published lifecycle records of an identity.
|||
export
elementPublications :  ElementId
                    -> HistoryState a
                    -> RRBVector PublicationMetadata
elementPublications eid h = fromMaybe Empty (Data.SortedMap.lookup eid h.publicationhistory.publications)

||| Return published disappearance records for an identity.
|||
export
elementTombstones :  ElementId
                  -> HistoryState a
                  -> RRBVector Tombstone
elementTombstones eid h = fromMaybe Empty (Data.SortedMap.lookup eid h.publicationhistory.tombstones)
