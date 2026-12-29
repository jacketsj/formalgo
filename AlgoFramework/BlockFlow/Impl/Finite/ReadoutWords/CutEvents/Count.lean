import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Candidates

/-! Multiplicity of each physically emitted labeled half-edge.
After deduplicating the member queries, the event occurrence
count is the sum of the two endpoint membership indicators. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library.FlatRuns

variable {n m : ℕ} (left right : Fin (m+m) → Fin (n+m))
variable (rs : List (List ℕ)) (hr : ∀ r∈rs,∀ u∈r,u < n+m)

include hr in
/-- The actual candidate key multiplicity is exactly zero, one,
or two according to the two distinct split endpoints. -/
-- Sketch: Each distinct member query contributes the local
-- endpoint occurrence count. Count those two queries separately
-- in the duplicate-free member table, then identify membership
-- by the original (possibly repeated) cut rows.
theorem candidate_count (k : Fin rs.length) (e : Fin (m+m)) (hdis : left e≠right e) :
    let x := pack n m rs (incidenceRows left right)
    (candidateKeys x).count (k.val*(m+m+1)+e.val) =
      (if (left e).val∈rs[k.val] then 1 else 0)+(if (right e).val∈rs[k.val] then 1 else 0) := by
  intro x
  let qs := eventQueries x
  let inc := incidenceRows left right
  let l : ℕ × ℕ := (k.val,(left e).val)
  let r : ℕ × ℕ := (k.val,(right e).val)
  let f : ℕ × ℕ → List ℕ := fun q => ((inc[q.2]?).getD []).map (fun j => q.1*(m+m+1)+j)
  have hq := eventQueries_pack n m rs inc hr
  change qs.Nodup ∧ (∀ q,q∈qs ↔ ∃ k : Fin rs.length,q.1=k.val ∧ q.2∈rs[k.val]) at hq
  have hbound (q : ℕ × ℕ) (hm : q∈qs) : q.2 < n+m := by
    obtain ⟨i,_,hi⟩ := (hq.2 q).mp hm
    exact hr _ (List.getElem_mem i.isLt) q.2 hi
  have he : candidateKeys x=qs.flatMap f := candidateKeys_pack left right rs hr
  rw [he,List.count_flatMap]
  have hs (is : List (ℕ × ℕ)) (hi : ∀ q∈is,q∈qs) :
      (is.map (fun q => (f q).count (k.val*(m+m+1)+e.val))).sum=is.count l+is.count r := by
    induction is with
    | nil => rfl
    | cons q is ih =>
      simp only [List.map_cons,List.sum_cons]
      have hl := local_count left right k.val e q (hbound q (hi q (by simp))) hdis
      change (f q).count (k.val*(m+m+1)+e.val) = (if q=l then 1 else 0)+(if q=r then 1 else 0) at hl
      rw [hl,ih (fun q hq => hi q (by simp [hq]))]
      simp only [List.count_cons,beq_iff_eq]
      omega
  change (qs.map (fun q => (f q).count (k.val*(m+m+1)+e.val))).sum=_
  rw [hs qs (fun _ h => h)]
  have hlmem : l∈qs ↔ (left e).val∈rs[k.val] := by
    rw [hq.2]
    constructor
    · rintro ⟨i,hi,hm⟩
      have he : i=k := Fin.ext hi.symm
      exact he ▸ hm
    · exact fun hm => ⟨k,rfl,hm⟩
  have hrmem : r∈qs ↔ (right e).val∈rs[k.val] := by
    rw [hq.2]
    constructor
    · rintro ⟨i,hi,hm⟩
      have he : i=k := Fin.ext hi.symm
      exact he ▸ hm
    · exact fun hm => ⟨k,rfl,hm⟩
  have hcount (a : ℕ × ℕ) : qs.count a=if a∈qs then 1 else 0 := by
    by_cases ha : a∈qs
    · rw [if_pos ha,List.count_eq_one_of_mem hq.1 ha]
    · rw [if_neg ha,List.count_eq_zero.mpr ha]
  rw [hcount l,hcount r,if_congr hlmem rfl rfl,if_congr hrmem rfl rfl]

end BlockFlow.Impl.Finite.Outer.CutEventsWords
