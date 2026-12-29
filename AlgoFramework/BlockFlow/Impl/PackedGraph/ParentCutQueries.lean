import Engine.NaturalParentCuts
import BlockFlow.Impl.PackedGraph.ParentCutGroups

/-! # Physical membership queries for one parent

The retained global CSR stores inverse source memberships. The
query at every active rank reads the corresponding original
vertex row, attaching the local rank to its cut IDs. Swapping
those components recovers exactly the represented membership
record list. -/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.PackedCuts

variable {n u : Nat} {vs : List (Fin n)}

theorem finRange_values (m : Nat) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

def memberRows (members : Fin n → List (Fin u)) : List (List Nat) :=
  List.ofFn (fun v => (members v).map Fin.val)

def cutInput (r : RankedParent vs) (members : Fin n → List (Fin u)) : NaturalParentCuts.Input :=
  (u,packedSize vs,vs.map Fin.val,Segments.encode (memberRows members))

-- Sketch: The query at source position i has local label i
-- and reads the original vertex at that position.
theorem cutQuery (r : RankedParent vs) (members : Fin n → List (Fin u)) (i : Fin vs.length) :
    NaturalParentCuts.query (cutInput r members) i.val = (i.val,(vs.get i).val) := by
  have hi : i.val < (vs.map Fin.val).length := by simpa using i.isLt
  simp [NaturalParentCuts.query,NaturalParentCuts.vertices,cutInput,Coordinates.read,
    List.getElem?_eq_getElem hi]

-- Sketch: Each physical query is in range of the original
-- inverse-membership CSR. Rewrite the expansion with its
-- exact row-query theorem, recovering that vertex's memberships.
theorem cutExpanded (r : RankedParent vs) (members : Fin n → List (Fin u)) :
    (NaturalParentCuts.expanded (cutInput r members)).2 =
      (List.finRange vs.length).flatMap (fun i =>
        (members (vs.get i)).map (fun j => i.val*(u+1)+j.val)) := by
  let x := cutInput r members
  change FlatRuns.Expand.output (u+1,Segments.encode (memberRows members),NaturalParentCuts.queries x) = _
  have hq : ∀ q ∈ NaturalParentCuts.queries x, q.2 < (memberRows members).length := by
    intro q hq
    unfold NaturalParentCuts.queries at hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' : i < vs.length := by simpa [NaturalParentCuts.active,NaturalParentCuts.vertices,x,cutInput] using hi
    rw [cutQuery r members ⟨i,hi'⟩]
    simpa [memberRows] using (vs.get ⟨i,hi'⟩).isLt
  rw [FlatRuns.Expand.output_queries _ _ _ hq]
  unfold NaturalParentCuts.queries
  rw [List.flatMap_map]
  have he : NaturalParentCuts.active x = vs.length := by simp [NaturalParentCuts.active,NaturalParentCuts.vertices,x,cutInput]
  rw [he,← finRange_values,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  change (((memberRows members)[(NaturalParentCuts.query x i.val).2]?).getD []).map
    (fun j => (NaturalParentCuts.query x i.val).1*(u+1)+j) = _
  rw [cutQuery r members i]
  simp [memberRows,(vs.get i).isLt,List.map_map,Function.comp_def]

-- Sketch: Every emitted key has original cut ID below the
-- first radix. Its quotient is the active rank. Reassemble
-- the swapped key using the matching finite packed rank.
theorem cutSwapped (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u)) :
    (NaturalParentCuts.swapped (NaturalParentCuts.expanded (cutInput r members))).2 =
      (localFamily r hn members).entries.map (fun p => p.1.val*(packedSize vs+3)+p.2.val) := by
  let x := cutInput r members
  change (NaturalParentCuts.expanded x).2.map (NaturalParentCuts.swap x) = _
  rw [cutExpanded r members,List.map_flatMap]
  change _ = (vs.flatMap (fun v => (members v).map (fun i => (i,Fin.castAdd 3 (r.index hn v))))).map _
  rw [List.map_flatMap]
  have hv : (List.finRange vs.length).map vs.get = vs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  let f (v : Fin n) := ((members v).map (fun i => (i,Fin.castAdd 3 (r.index hn v)))).map
    (fun p => p.1.val*(packedSize vs+3)+p.2.val)
  change _ = vs.flatMap f
  rw [← show ((List.finRange vs.length).map vs.get).flatMap f = vs.flatMap f from congrArg (List.flatMap f) hv]
  rw [List.flatMap_map]
  unfold f
  apply List.flatMap_congr
  intro i hi
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro j hj
  have h := FlatRuns.CSR.key_decode (u+1) i.val j.val (by omega) (by omega)
  change ((i.val*(u+1)+j.val)%(u+1))*(packedSize vs+3)+
    (i.val*(u+1)+j.val)/(u+1) = j.val*(packedSize vs+3)+(r.index hn (vs.get i)).val
  rw [h.1,h.2,r.index_get hn i]

-- Sketch: Grouped sparse rows agree exactly with the stable
-- represented cut grouping, including repeated source cut
-- positions but suppressing any duplicate within a row.
theorem cutGrouped (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u))
    (h : (localFamily r hn members).entries.Nodup) :
    (NaturalParentCuts.grouped (cutInput r members)).2 =
      Segments.encode ((localFamily r hn members).base.map (List.map Fin.val)) := by
  let z := NaturalParentCuts.sparseInput (NaturalParentCuts.swapped (NaturalParentCuts.expanded (cutInput r members)))
  change SparseRows.output z = _
  rw [← group_payload r hn members]
  apply SparseRows.output_eq z (groups r hn members) (by change 0 < packedSize vs+3; omega)
    (groups_valid r hn members h)
  intro a
  change a ∈ (NaturalParentCuts.swapped (NaturalParentCuts.expanded (cutInput r members))).2 ↔ _
  rw [cutSwapped r hn members]
  exact (groups_mem r hn members a).symm

-- Sketch: The key swap preserves the number of visited
-- cells, and the represented flattened list has one record
-- for each original membership of the active vertices.
theorem cutVolume (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u)) :
    NaturalParentCuts.volume (cutInput r members) = (localFamily r hn members).entries.length := by
  have h := congrArg List.length (cutSwapped r hn members)
  change ((NaturalParentCuts.expanded (cutInput r members)).2.map _).length = _ at h
  simpa only [List.length_map,NaturalParentCuts.expanded_length] using h

end BlockFlow.Impl.PackedGraph.ParentWords
