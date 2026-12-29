import BlockFlow.Gen.NaturalSampler

/-! The threshold law is unchanged by removing zero-weight entries
from the ordered option array. Kept entries may also have zero weight
(after finite truncation). This permits compact static column trees. -/

namespace BlockFlow.Gen.NaturalSampler
open BlockFlow.Spec BlockFlow.Impl Finset

variable {n m : Nat} {w : Fin n → ℝ} {f : Fin m → Fin n}

private theorem sum_compressed (hf : Function.Injective f)
    (hz : ∀ i, (∀ j, f j ≠ i) → w i = 0) (P : Fin n → Prop) [DecidablePred P] :
    ∑ i with P i, w i = ∑ j with P (f j), w (f j) := by
  classical
  let t := univ.filter (fun j : Fin m => P (f j))
  have ht : t.image f ⊆ univ.filter P := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have hz' : ∀ i ∈ univ.filter P, i ∉ t.image f → w i = 0 := by
    intro i hi hn
    apply hz
    intro j hj
    apply hn
    exact mem_image.mpr ⟨j,by simp [t,hj,(mem_filter.mp hi).2],hj⟩
  calc
    _ = ∑ i ∈ t.image f, w i := (sum_subset ht hz').symm
    _ = _ := sum_image (fun _ _ _ _ h => hf h)

/-- Prefix weights immediately before and after any kept index agree
with its compressed prefixes. -/
theorem prefix_compressed (hf : StrictMono f) (hz : ∀ i, (∀ j, f j ≠ i) → w i = 0)
    (j : Fin m) :
    prefixSum w (f j).val = prefixSum (w ∘ f) j.val ∧
      prefixSum w ((f j).val+1) = prefixSum (w ∘ f) (j.val+1) := by
  unfold prefixSum
  rw [sum_compressed hf.injective hz (fun i => i.val < (f j).val),
    sum_compressed hf.injective hz (fun i => i.val < (f j).val+1)]
  constructor
  · congr 1
    ext l
    simp only [mem_filter,mem_univ,true_and]
    change f l < f j ↔ l < j
    exact hf.lt_iff_lt
  · congr 1
    ext l
    simp only [mem_filter,mem_univ,true_and,Nat.lt_succ_iff]
    change f l ≤ f j ↔ l ≤ j
    exact hf.le_iff_le

/-- Ordered support compression does not change a selected original
index, including the idle option. -/
theorem select_compressed {D : Nat} [NeZero D] {B : ℝ} (hB : 0 < B)
    (hw : ∀ i, 0 ≤ w i) (hf : StrictMono f) (hz : ∀ i, (∀ j, f j ≠ i) → w i = 0)
    (x : Fin D) : (Gen.Selection.select D B (w ∘ f) x).map f = Gen.Selection.select D B w x := by
  rw [BlockFlow.Spec.select_eq_draw hB (w ∘ f) (fun j => hw (f j)) x,
    BlockFlow.Spec.select_eq_draw hB w hw x]
  let u := ((x.val : ℝ)+1)*B/D
  change (drawSpec (w ∘ f) u).map f = drawSpec w u
  cases hc : drawSpec (w ∘ f) u with
  | some j =>
    have hp := (drawSpec_eq_some_iff (w ∘ f) (fun j => hw (f j)) u j).mp hc
    have ht := prefix_compressed hf hz j
    have he := (drawSpec_eq_some_iff w hw u (f j)).mpr ⟨ht.1.trans_lt hp.1,hp.2.trans_eq ht.2.symm⟩
    rw [he]
    rfl
  | none =>
    cases h : drawSpec w u with
    | none => rfl
    | some i =>
      have hp := (drawSpec_eq_some_iff w hw u i).mp h
      have hpos : 0 < w i := by
        have heq : prefixSum w (i.val+1) = prefixSum w i.val + w i := by
          rw [← STPrefix_eq_prefixSum,← STPrefix_eq_prefixSum,STPrefix_add]
          simp [STLeafVal,i.isLt]
        rw [heq] at hp
        linarith [hp.1,hp.2]
      have hi : ∃ j, f j = i := by
        by_contra hh
        have hzero := hz i (fun j hj => hh ⟨j,hj⟩)
        linarith
      obtain ⟨j,rfl⟩ := hi
      have ht := prefix_compressed hf hz j
      have he := (drawSpec_eq_some_iff (w ∘ f) (fun j => hw (f j)) u j).mpr
        ⟨ht.1.symm.trans_lt hp.1,hp.2.trans_eq ht.2⟩
      rw [hc] at he
      contradiction

end BlockFlow.Gen.NaturalSampler
