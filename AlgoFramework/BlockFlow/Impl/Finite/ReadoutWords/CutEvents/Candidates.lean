import BlockFlow.Impl.Finite.ReadoutWords.CutEvents.Members

/-! Crossing candidates from the represented split incidence.
A half-edge appears in exactly its two distinct endpoint rows.
Consequently the deduplicated cut member queries emit that
labeled half-edge once for each selected endpoint. -/

namespace BlockFlow.Impl.Finite.Outer.CutEventsWords
open Engine Engine.Library.FlatRuns

variable {n m : ℕ} (left right : Fin (m+m) → Fin (n+m))

/-- Canonical incidence rows of the split graph. This is only
the mathematical representation condition for the actual CSR. -/
def incidenceRows : List (List ℕ) :=
  List.ofFn fun u : Fin (n+m) =>
    ((List.finRange (m+m)).filter fun e => decide (left e=u ∨ right e=u)).map Fin.val

/-- Every incidence row is duplicate-free and each listed
half-edge has exactly the indicated endpoint. -/
-- Sketch: The rows are filtered finite edge enumerations.
theorem incidenceRow_mem (u : Fin (n+m)) (e : Fin (m+m)) :
    e.val∈(incidenceRows left right)[u.val]'(by simp [incidenceRows]) ↔ left e=u ∨ right e=u := by
  simp [incidenceRows,List.mem_map,List.mem_filter,Fin.val_inj]

theorem incidenceRow_nodup (u : Fin (n+m)) :
    ((incidenceRows left right)[u.val]'(by simp [incidenceRows])).Nodup := by
  simp only [incidenceRows,List.getElem_ofFn,Fin.eta]
  exact ((List.nodup_finRange _).filter _).map Fin.val_injective

/-- Every actual incidence cell is an in-range half-edge index. -/
-- Sketch: Each cell is the natural index of a finite edge.
theorem incidenceRows_bound : ∀ r∈incidenceRows left right,∀ e∈r,e < m+m := by
  intro r hr e he
  obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  exact v.isLt

variable (rs : List (List ℕ))
variable (hr : ∀ r∈rs,∀ u∈r,u < n+m)

include hr in
/-- The actually expanded candidate array is exactly the
concatenation of the incidence rows of the distinct members,
each labeled by its originating cut index. -/
-- Sketch: The distinct-member theorem bounds every queried
-- vertex, so packed expansion reads its complete represented row.
theorem candidateKeys_pack :
    let inc := incidenceRows left right
    let x := pack n m rs inc
    candidateKeys x =
      (eventQueries x).flatMap (fun q => ((inc[q.2]?).getD []).map (fun j => q.1*(m+m+1)+j)) := by
  intro inc x
  change Expand.output (m+m+1,Segments.encode inc,eventQueries x)=_
  apply Expand.output_queries
  intro q hq
  obtain ⟨k,_,hk⟩ := (eventQueries_pack n m rs inc hr).2 q |>.mp hq
  have hu := hr _ (List.getElem_mem k.isLt) q.2 hk
  simpa [inc,incidenceRows] using hu

include hr in
/-- All candidate keys lie inside the actual public sorting
bound, even for repeated original cut members. -/
-- Sketch: Each query retains a valid cut label and every
-- incident cell is smaller than the half-edge radix.
theorem candidateKeys_bound :
    let x := pack n m rs (incidenceRows left right)
    ∀ z∈candidateKeys x,z≤rs.length*(m+m+1) := by
  intro x z hz
  rw [candidateKeys_pack left right rs hr] at hz
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  obtain ⟨k,hk,hm⟩ := (eventQueries_pack n m rs (incidenceRows left right) hr).2 q |>.mp hq
  have hu := hr _ (List.getElem_mem k.isLt) q.2 hm
  have hlen : q.2<(incidenceRows left right).length := by simpa [incidenceRows] using hu
  rw [List.getElem?_eq_getElem hlen,Option.getD_some] at he
  have hE := incidenceRows_bound left right _ (List.getElem_mem hlen) e he
  rw [hk]
  calc
    _ ≤ (k.val+1)*(m+m+1) := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ k.isLt

/-- One local expanded incidence row contributes one occurrence
of a target labeled half-edge if its label and endpoint agree. -/
-- Sketch: Encoded pair equality identifies both coordinates.
-- The represented incidence row contains each half-edge once.
theorem local_count (k : ℕ) (e : Fin (m+m)) (q : ℕ × ℕ)
    (hq : q.2 < n+m) (hdis : left e≠right e) :
    ((((incidenceRows left right)[q.2]?).getD []).map (fun j => q.1*(m+m+1)+j)).count
      (k*(m+m+1)+e.val) =
      ((if q=(k,(left e).val) then 1 else 0)+(if q=(k,(right e).val) then 1 else 0)) := by
  let u : Fin (n+m) := ⟨q.2,hq⟩
  let B := m+m+1
  have hlen : q.2<(incidenceRows left right).length := by simpa [incidenceRows] using hq
  rw [List.getElem?_eq_getElem hlen,Option.getD_some]
  by_cases hk : q.1=k
  · rw [hk,List.count_map_of_injective _ _ (by intro a b h; omega)]
    let row := (incidenceRows left right)[u.val]'(by simp [incidenceRows])
    change row.count e.val=_
    have hm := incidenceRow_mem left right u e
    have hn := incidenceRow_nodup left right u
    by_cases hl : left e=u
    · have hright : right e≠u := fun h => hdis (hl.trans h.symm)
      have hleft : q=(k,(left e).val) := Prod.ext hk (by rw [hl])
      have hr : q≠(k,(right e).val) := fun h => hright (Fin.ext (congrArg Prod.snd h).symm)
      rw [List.count_eq_one_of_mem hn (hm.mpr (Or.inl hl)),if_pos hleft,if_neg hr]
    · by_cases hr : right e=u
      · have hright : q=(k,(right e).val) := Prod.ext hk (by rw [hr])
        have hleft : q≠(k,(left e).val) := fun h => hl (Fin.ext (congrArg Prod.snd h).symm)
        rw [List.count_eq_one_of_mem hn (hm.mpr (Or.inr hr)),if_neg hleft,if_pos hright]
      · have hleft : q≠(k,(left e).val) := fun h => hl (Fin.ext (congrArg Prod.snd h).symm)
        have hright : q≠(k,(right e).val) := fun h => hr (Fin.ext (congrArg Prod.snd h).symm)
        have hz : e.val∉row := fun he => (hm.mp he).elim hl hr
        rw [List.count_eq_zero.mpr hz,if_neg hleft,if_neg hright]
  · have hleft : q≠(k,(left e).val) := fun h => hk (congrArg Prod.fst h)
    have hright : q≠(k,(right e).val) := fun h => hk (congrArg Prod.fst h)
    rw [if_neg hleft,if_neg hright]
    apply List.count_eq_zero.mpr
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have hJ := incidenceRows_bound left right _ (List.getElem_mem hlen) j hj
    have a := (CSR.key_decode B q.1 j (by unfold B; omega) (by unfold B; omega)).1
    have b := (CSR.key_decode B k e.val (by unfold B; omega) (by unfold B; have := e.isLt; omega)).1
    change q.1*B+j=k*B+e.val at he
    rw [he,b] at a
    exact hk a.symm

end BlockFlow.Impl.Finite.Outer.CutEventsWords
