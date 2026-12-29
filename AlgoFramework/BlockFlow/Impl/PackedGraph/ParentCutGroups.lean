import Engine.Library.GroupRuns.PayloadOrder
import Engine.Library.SparseRowsCounts
import BlockFlow.Impl.PackedGraph.Correct

/-! # The packed parent's restricted groups are canonically ordered

The reusable rank table numbers active vertices in their list
order. A membership record inherits that rank, so the stable
cut-key grouping has increasing payload ranks in every row.
This establishes the canonical dictionary used by the physical
sparse row assembler. -/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.PackedCuts

variable {n u : Nat} {vs : List (Fin n)}

def groups (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u)) : List SparseRows.Group :=
  (GroupRuns.group (localFamily r hn members).entries).map (fun g => (g.1.val,g.2.map Fin.val))

-- Sketch: Two active positions of increasing index have
-- increasing rank. Each membership in a vertex's sublist
-- has that same rank, so the complete flattened order is
-- nondecreasing on the payload coordinate.
theorem entries_mono (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u)) :
    (localFamily r hn members).entries.Pairwise (fun a b => a.2 ≤ b.2) := by
  change (vs.flatMap (fun v => (members v).map (fun i => (i,Fin.castAdd 3 (r.index hn v))))).Pairwise _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v hv
    rw [List.pairwise_map]
    exact List.pairwise_iff_getElem.mpr (by simp)
  · have ho : vs.Pairwise (fun a b => r.index hn a ≤ r.index hn b) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      have h₁ := r.index_get hn ⟨i,hi⟩
      have h₂ := r.index_get hn ⟨j,hj⟩
      change (r.index hn vs[i]).val ≤ (r.index hn vs[j]).val
      change (r.index hn vs[i]).val = i at h₁
      change (r.index hn vs[j]).val = j at h₂
      omega
    apply ho.imp
    intro v w hv a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact hv

-- Sketch: The group's key rank is distinct and increasing;
-- its inner payload sequence is strictly sorted by stability
-- and record uniqueness. Finite indices give the key bounds.
theorem groups_valid (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u))
    (h : (localFamily r hn members).entries.Nodup) :
    SparseRows.Valid (packedSize vs+3) u (groups r hn members) := by
  constructor
  · unfold groups
    rw [List.pairwise_map]
    exact (GroupRuns.strict _).imp (fun h => h)
  · intro g hg
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
    refine ⟨q.1.isLt.le,?_,?_,?_⟩
    · simpa using GroupRuns.runs_nonempty _ q hq
    · rw [List.pairwise_map]
      exact GroupRuns.payload_sorted _ (entries_mono r hn members) h q hq
    · intro p hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      exact v.isLt

-- Sketch: The grouped dictionary expands to a permutation of
-- the source membership records. Encoding both coordinates
-- therefore preserves the membership predicate on full keys.
theorem groups_mem (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u))
    (a : Nat) : a ∈ SparseRows.encoded (packedSize vs+3) (groups r hn members) ↔
      a ∈ (localFamily r hn members).entries.map (fun p => p.1.val*(packedSize vs+3)+p.2.val) := by
  rw [← (GroupRuns.expand_perm (localFamily r hn members).entries).map
    (fun p => p.1.val*(packedSize vs+3)+p.2.val) |>.mem_iff]
  simp only [SparseRows.encoded,groups,GroupRuns.expand,List.flatMap_map,List.mem_flatMap,
    List.mem_map,Function.comp_apply,Prod.exists,exists_and_left,exists_and_right]
  aesop

-- Sketch: Erasing the group's key labels retains the packed
-- base rows point for point and in their original key order.
theorem group_payload (r : RankedParent vs) (hn : vs.Nodup) (members : Fin n → List (Fin u)) :
    (groups r hn members).map Prod.snd = (localFamily r hn members).base.map (List.map Fin.val) := by
  simp [groups,Input.base,List.map_map,Function.comp_def]

end BlockFlow.Impl.PackedGraph.ParentWords
