import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Source
import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Work

/-! Bounds on the actual expanded sparse event volume. Deduplication
does not increase member occurrences. Each selected member reads
only its incident half-edge row, so the candidate volume is
bounded by the original degree-weighted sparse cut volume. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library Engine.Library.FlatRuns BlockFlow.Impl

private theorem key_length (B s : ℕ) (rs : List (List ℕ)) :
    (CSR.encodeRows B s rs).length=rs.flatten.length := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp [CSR.encodeRows,ih]

/-- Query deduplication removes only repeated encoded membership
records, so the sum of any nonnegative vertex costs can only fall. -/
-- Sketch: The unique query list is a subpermutation of the
-- original decoded labeled member keys. Project each vertex
-- cost and use monotonicity of a sublist's natural sum.
theorem eventQueries_weight (n m : ℕ) (rs inc : List (List ℕ))
    (h : ∀ r∈rs,∀ u∈r,u < n+m) (f : ℕ → ℕ) :
    ((eventQueries (pack n m rs inc)).map (fun q => f q.2)).sum≤(rs.flatten.map f).sum := by
  let B := n+m+1
  let qs := eventQueries (pack n m rs inc)
  let orig := (CSR.encodeRows B 0 rs).map (fun z => (z/B,z%B))
  have hq := eventQueries_pack n m rs inc h
  have hsub : qs ⊆ orig := by
    intro q hmem
    obtain ⟨k,hk,hu⟩ := (hq.2 q).mp hmem
    refine List.mem_map.mpr ⟨k.val*B+q.2,?_,?_⟩
    · rw [CSR.mem_encodeRows]
      exact ⟨k,q.2,hu,by simp [B]⟩
    · have hh := CSR.key_decode B k.val q.2 (by unfold B; omega)
        (by unfold B; have := h _ (List.getElem_mem k.isLt) q.2 hu; omega)
      exact Prod.ext (hh.1.trans hk.symm) hh.2
  obtain ⟨ys,hperm,hs⟩ := List.subperm_of_subset hq.1 hsub
  have hs' := ((hs.map fun q => f q.2).sum_le_sum (fun _ _ => Nat.zero_le _))
  calc
    _ = (ys.map (fun q => f q.2)).sum := (hperm.map _).sum_eq.symm
    _ ≤ (orig.map (fun q => f q.2)).sum := hs'
    _ = _ := by
      unfold orig
      simp only [List.map_map,Function.comp_apply]
      have he := CSR.decode_payload B 0 rs (by unfold B; omega)
        (fun r hr u hu => by unfold B; have := h r hr u hu; omega)
      have he' := congrArg (List.map f) he
      rw [List.map_map] at he'
      rw [←he']
      rfl

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Each canonical split incidence row is no longer than the
actual source half-edge candidate row at that vertex. -/
-- Sketch: Completeness of the static original incidence table
-- supplies each canonical half-edge in the source row.
theorem source_incidence_length (hi : ∀ v e,e∈x.inc v ↔ x.tail e=v ∨ x.head e=v)
    (u : Fin (n+m)) :
    ((incidenceRows (Point.original x) (Point.midpoint (n:=n)))[u.val]'(by simp [incidenceRows])).length
      ≤ (Point.incident x u).length := by
  let rs := incidenceRows (Point.original x) (Point.midpoint (n:=n))
  let r := rs[u.val]'(by simp [rs,incidenceRows])
  have hn := incidenceRow_nodup (Point.original x) (Point.midpoint (n:=n)) u
  have hs : r ⊆ (Point.incident x u).map Fin.val := by
    intro j hj
    have he : j < m+m := incidenceRows_bound _ _ r (List.getElem_mem _) j hj
    let e : Fin (m+m) := ⟨j,he⟩
    have hm := (incidenceRow_mem (Point.original x) (Point.midpoint (n:=n)) u e).mp hj
    have he' : e∈Point.incident x u := by
      rcases hm with h | h
      · rw [←h]; exact mem_incident_original x hi e
      · rw [←h]; exact mem_incident_midpoint x e
    exact List.mem_map.mpr ⟨e,he',rfl⟩
  exact (List.subperm_of_subset hn hs).length_le.trans_eq (List.length_map _)

/-- The actual first member expansion is no larger than the
measured sparse family volume. -/
-- Sketch: It emits one key per original member; the source
-- volume pays at least one unit for every listed member.
theorem member_volume_source :
    Expand.volume (memberInput (sourceInput x))≤Point.volume x := by
  let z := sourceInput x
  have h := expanded_length (memberInput z)
  change (memberKeys z).length=Expand.volume (memberInput z) at h
  unfold z at h
  rw [sourceInput_rep,memberKeys_pack,key_length] at h
  rw [sourceInput_rep,←h]
  unfold sourceMembers Point.volume
  rw [List.length_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro k _
  rw [List.length_map]
  induction x.cuts k with
  | nil => simp
  | cons u us ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

/-- Actual candidate expansion is bounded by twice the source
degree-weighted cut volume, independently of cut validity or
member repetitions. -/
-- Sketch: The unique member query costs are bounded by the
-- original repeated member costs. Each retained incidence
-- row has length at most twice the measured local degree fee.
theorem candidate_volume_source (hi : ∀ v e,e∈x.inc v ↔ x.tail e=v ∨ x.head e=v) :
    Expand.volume (candidateInput (sourceInput x))≤2*Point.volume x := by
  let inc := incidenceRows (Point.original x) (Point.midpoint (n:=n))
  let rs := sourceMembers x
  let z := pack n m rs inc
  let f := fun u : ℕ => ((inc[u]?).getD []).length
  have h := expanded_length (candidateInput z)
  change (candidateKeys z).length=Expand.volume (candidateInput z) at h
  rw [candidateKeys_pack _ _ _ (sourceMembers_bound x),List.length_flatMap] at h
  simp only [List.length_map] at h
  calc
    Expand.volume (candidateInput (sourceInput x)) = Expand.volume (candidateInput z) := by
      rw [sourceInput_rep]
    _ = ((eventQueries z).map (fun q => f q.2)).sum := h.symm
    _ ≤ (rs.flatten.map f).sum := eventQueries_weight n m rs inc (sourceMembers_bound x) f
    _ ≤ _ := by
      unfold rs sourceMembers Point.volume
      rw [List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_def,List.map_ofFn,Function.comp_def,List.sum_ofFn]
      change (∑ k : Fin L, (((x.cuts k).map Fin.val).map f).sum) ≤ _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [List.map_map]
      induction x.cuts k with
      | nil => simp
      | cons u us ih =>
        have hlen : u.val < inc.length := by simp [inc,incidenceRows]
        have hu : f u.val≤2*((vinc x u).length+2) := by
          have he := source_incidence_length x hi u
          exact (show f u.val≤(Point.incident x u).length by
            simp only [f,List.getElem?_eq_getElem hlen,Option.getD_some]; exact he).trans
              (Point.length_incident_le x u)
        simp only [List.map_cons,List.sum_cons,Function.comp_apply,Nat.mul_add]
        omega

end BlockFlow.Impl.Finite.Outer.CutEventsWords
