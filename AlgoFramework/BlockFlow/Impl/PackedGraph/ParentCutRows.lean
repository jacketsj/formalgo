import Engine.NaturalParentCutSingles
import BlockFlow.Impl.PackedGraph.ParentCutQueries

/-! # Physical local rows match the represented solver family

After sparse restriction, there is one optional exterior singleton
and three terminal singletons. Their packed rank order agrees with
the represented family. Thus the physical CSR output carries the
same rows, in the same order, as `prepareRanked`.
-/

namespace BlockFlow.Impl.PackedGraph.ParentWords

open Engine Engine.Library BlockFlow.Gen.IncidentPack BlockFlow.Approx.PackedCuts

variable {n m L : Nat} {G : Digraph n m} {vs : List (Fin n)} {cuts : List (Finset (Fin n))}
variable {members : Fin n → List (Fin cuts.length)}

-- Sketch: The complement of occupied parent ranks has at
-- most one point. Its index is the active list length, and
-- it is present exactly when the compact size is larger.
theorem outer_eq (r : RankedParent vs) (hn : vs.Nodup)
    (h : Ready cuts vs.toFinset (build (Incidence.make G) r hn).localA L (localFamily r hn members)) :
    (localFamily r hn members).outer.map Fin.val =
      if vs.length < packedSize vs then [vs.length] else [] := by
  let y := localFamily r hn members
  have hk : packedSize vs ≤ vs.length+1 := min_le_right _ _
  have hm (a : Nat) : a ∈ y.outer.map Fin.val ↔ a = vs.length ∧ vs.length < packedSize vs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      have he := (h.outer_mem w).mp hw
      change w ∉ RankedParent.slots (vs := vs) at he
      simp only [RankedParent.slots,Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at he
      exact ⟨by omega,by omega⟩
    · rintro ⟨rfl,ha⟩
      let w : Fin (packedSize vs) := ⟨vs.length,ha⟩
      refine ⟨w,(h.outer_mem w).mpr ?_,rfl⟩
      change w ∉ RankedParent.slots (vs := vs)
      simp [RankedParent.slots,w]
  have hnd : (y.outer.map Fin.val).Nodup := y.outer_nodup.map (fun a b he => Fin.ext he)
  by_cases ha : vs.length < packedSize vs
  · rw [if_pos ha]
    have hp : (y.outer.map Fin.val).Perm [vs.length] :=
      (List.perm_ext_iff_of_nodup hnd (by simp)).mpr (by intro a; simp [hm,ha])
    exact List.perm_singleton.mp hp
  · rw [if_neg ha]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a
    change a ∉ y.outer.map Fin.val
    rw [hm]
    exact fun he => ha he.2

-- Sketch: The three terminal indices follow the optional
-- exterior rank, with their original finite embeddings.
theorem cutExtras (r : RankedParent vs) (hn : vs.Nodup)
    (h : Ready cuts vs.toFinset (build (Incidence.make G) r hn).localA L (localFamily r hn members)) :
    NaturalParentCuts.extras (cutInput r members) = (localFamily r hn members).extra.map Fin.val := by
  rw [Input.extra,List.map_append,List.map_map,List.map_map]
  change NaturalParentCuts.extras (cutInput r members) =
    (localFamily r hn members).outer.map Fin.val ++ ((List.finRange 3).map (fun i => packedSize vs+i.val))
  rw [outer_eq r hn h]
  unfold NaturalParentCuts.extras NaturalParentCuts.active NaturalParentCuts.size NaturalParentCuts.vertices
  simp only [cutInput,List.length_map]
  rfl

-- Sketch: Apply the exact grouped CSR theorem then append the
-- singleton rows in the same represented order. Both the row
-- count and all row payloads now agree literally.
theorem cutRows (r : RankedParent vs) (hn : vs.Nodup)
    (h : Ready cuts vs.toFinset (build (Incidence.make G) r hn).localA L (localFamily r hn members)) :
    (NaturalParentCuts.output (cutInput r members)).2 =
      Segments.encode ((localFamily r hn members).rows.map (List.map Fin.val)) := by
  have hgroups := cutGrouped r hn members h.entries_nodup
  have hkeep : (NaturalParentCuts.grouped (cutInput r members)).1 = cutInput r members := rfl
  unfold NaturalParentCuts.output
  have hpair : NaturalParentCuts.grouped (cutInput r members) =
      (cutInput r members,Segments.encode ((localFamily r hn members).base.map (List.map Fin.val))) :=
    Prod.ext hkeep hgroups
  rw [hpair,NaturalParentCuts.completed_eq,cutExtras r hn h]
  simp [Input.rows,Input.singles,List.map_map,Function.comp_def]

-- Sketch: The inverse table is queried once per active vertex;
-- overlap bounds each selected membership row by L.
theorem cutVolume_le (r : RankedParent vs) (hn : vs.Nodup)
    (h : Ready cuts vs.toFinset (build (Incidence.make G) r hn).localA L (localFamily r hn members)) :
    NaturalParentCuts.volume (cutInput r members) ≤ L*vs.length := by
  rw [cutVolume r hn members]
  simpa [List.toFinset_card_of_nodup hn] using h.entries_length

end BlockFlow.Impl.PackedGraph.ParentWords
