import BlockFlow.Rbcd.TwoLevel

/-!
# Block selection and contiguous threshold ranges

Paper §5.2. A block option can only arise from the suffix of the
top-level sampler consisting of block and column leaves. We count
one contiguous threshold interval, so its rounding error is paid once.
-/

namespace BlockFlow.Ipm.Nonlinear.Cap

open BlockFlow.Rbcd BlockFlow.Gen.Selection Finset

/-- A selected option belongs to the block family. -/
def IsBlock (S : SaddleSystem) : Option (Fin (S.p + S.q)) → Prop
  | none => False
  | some z => S.p ≤ z.val

instance (S : SaddleSystem) (o : Option (Fin (S.p + S.q))) : Decidable (IsBlock S o) := by
  cases o <;> unfold IsBlock <;> infer_instance

-- Sketch: A selected leaf belongs to the defining threshold interval.
theorem selected_bounds {D K : ℕ} {B : ℝ} {w : Fin K → ℝ}
    {x : Fin D} {i : Fin K} (h : select D B w x = some i) :
    threshold D B w i ≤ x.val ∧ x.val < threshold D B w (i+1) := by
  have hm : (univ.filter fun k : Fin K =>
      threshold D B w k ≤ x.val ∧ x.val < threshold D B w (k+1)).min = (i : WithTop (Fin K)) := h
  simpa only [mem_filter, mem_univ, true_and] using Finset.mem_of_min hm

-- Sketch: Cumulative sums of nonnegative weights are monotone,
-- and flooring preserves the order.
theorem threshold_mono {D K : ℕ} {B : ℝ} (hB : 0 < B) {w : Fin K → ℝ}
    (hw : ∀ i, 0 ≤ w i) {a b : ℕ} (hab : a ≤ b) :
    threshold D B w a ≤ threshold D B w b := by
  unfold threshold
  apply Nat.floor_mono
  have hsum : (∑ i : Fin K with i.val < a, w i) ≤ ∑ i : Fin K with i.val < b, w i := by
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le hab⟩)
      (fun i _ _ => hw i)
  gcongr

-- Sketch: Inject the interval into the integers from zero through b-a-1.
theorem interval_card_le {D a b : ℕ} :
    (univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b).card ≤ b-a := by
  classical
  let A := univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b
  let f : Fin D → ℕ := fun x => x.val-a
  have hf : Set.InjOn f A := by
    intro x hx y hy heq
    have hxa := (mem_filter.mp hx).2.1
    have hya := (mem_filter.mp hy).2.1
    apply Fin.ext
    unfold f at heq
    omega
  have hmap : ∀ x ∈ A, f x ∈ range (b-a) := by
    intro x hx
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    rw [mem_range]
    unfold f
    omega
  exact (card_le_card_of_injOn f hmap hf).trans_eq (card_range _)

-- Sketch: The difference between the two natural floors is
-- at most the difference between the underlying real values plus one.
theorem suffix_card_le {D K : ℕ} {B : ℝ} (hB : 0 < B)
    {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) {p : ℕ} (hp : p ≤ K) :
    ((univ.filter fun x : Fin D => threshold D B w p ≤ x.val ∧
      x.val < threshold D B w K).card : ℝ) ≤
      (D : ℝ) * ((∑ i, w i) - ∑ i with i.val < p, w i) / B + 1 := by
  have hmono := threshold_mono (D := D) hB hw hp
  have hcard := interval_card_le (D := D) (a := threshold D B w p) (b := threshold D B w K)
  have hc : ((univ.filter fun x : Fin D => threshold D B w p ≤ x.val ∧
      x.val < threshold D B w K).card : ℝ) ≤
      ((threshold D B w K - threshold D B w p : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub hmono] at hc
  let A := (D : ℝ) * (∑ i : Fin K with i.val < p, w i) / B
  let Z := (D : ℝ) * (∑ i : Fin K with i.val < K, w i) / B
  have hA : 0 ≤ A := by
    unfold A
    exact div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => hw i)) hB.le
  have hZ : 0 ≤ Z := by
    unfold Z
    exact div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun i _ => hw i)) hB.le
  have ha := Nat.lt_floor_add_one A
  have hz := Nat.floor_le hZ
  change _ ≤ (⌊Z⌋₊ : ℝ) - (⌊A⌋₊ : ℝ) at hc
  have hsum : (∑ i : Fin K with i.val < K, w i) = ∑ i, w i := by
    have hf : (univ.filter fun i : Fin K => i.val < K) = univ := by
      ext i
      simp [i.isLt]
    rw [hf]
  have he : Z - A = (D : ℝ) * ((∑ i, w i) - ∑ i with i.val < p, w i) / B := by
    unfold Z A
    rw [hsum]
    ring
  linarith only [hc, ha, hz, he]

-- Sketch: The top price leaves return price options; the other leaves
-- have indices at least p, regardless of the second draw.
theorem block_top_suffix (S : SaddleSystem) (B : ℝ) (D : ℕ) (r v)
    (g : Fin D × Fin D) (h : IsBlock S (S.sel2 B D r v g)) :
    ∃ l : Fin (S.p + S.q + S.p), select D B (S.leafWeight r v) g.1 = some l ∧ S.p ≤ l.val := by
  unfold SaddleSystem.sel2 at h
  cases hsel : select D B (S.leafWeight r v) g.1 with
  | none => simp [IsBlock, hsel] at h
  | some l =>
    refine ⟨l, rfl, ?_⟩
    rw [hsel] at h
    revert h
    refine Fin.addCases (motive := fun l => IsBlock S (Fin.addCases
      (Fin.addCases (fun j => some (Fin.castAdd S.q j)) (fun i => some (Fin.natAdd S.p i)))
      (fun j => if 0 < S.colTotal j then
        (select D (S.colTotal j) (fun i => S.mBlock i j) g.2).map (Fin.natAdd S.p)
        else none) l) → S.p ≤ l.val) ?_ ?_ l
    · intro t
      simp only [Fin.addCases_left]
      refine Fin.addCases (motive := fun t => IsBlock S
        (Fin.addCases (fun j => some (Fin.castAdd S.q j)) (fun i => some (Fin.natAdd S.p i)) t) →
        S.p ≤ (Fin.castAdd S.p t).val) ?_ ?_ t
      · intro j h
        simp [IsBlock] at h
        omega
      · intro i _
        simp
    · intro j _
      simp <;> omega

end BlockFlow.Ipm.Nonlinear.Cap
