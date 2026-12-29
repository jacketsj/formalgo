import Mathlib

/-!
# Selecting an option by thresholds on a uniform draw, task G11 (generic)

Options `k : Fin K` with weights `w k ≥ 0` and total `≤ B` (`B > 0`). A uniform draw
`x : Fin D` selects option `k` when `T k ≤ x < T (k+1)` for the cumulative thresholds
`T k = ⌊D · (w 0 + … + w (k-1)) / B⌋`, and selects nothing (the idle option) otherwise.
The number of draws selecting `k` is within `1` of `D w_k / B`, so its probability is
within `1/D` of `w_k / B`. Used by R5 with `D = 2^t` (t fair bits).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Gen.Selection

open Finset

variable {K : ℕ}

/-- Cumulative threshold `T k = ⌊D · (Σ_{i<k} w i) / B⌋`. -/
noncomputable def threshold (D : ℕ) (B : ℝ) (w : Fin K → ℝ) (k : ℕ) : ℕ :=
  ⌊(D : ℝ) * (∑ i : Fin K with i.val < k, w i) / B⌋₊

/-- The option selected by draw `x`, if any. -/
noncomputable def select (D : ℕ) (B : ℝ) (w : Fin K → ℝ) (x : Fin D) : Option (Fin K) :=
  (univ.filter fun k : Fin K => threshold D B w k ≤ x.val ∧ x.val < threshold D B w (k + 1)).min

private lemma threshold_mono (D : ℕ) {B : ℝ} (hB : 0 < B) {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    {m n : ℕ} (hmn : m ≤ n) :
    threshold D B w m ≤ threshold D B w n := by
  unfold threshold
  apply Nat.floor_mono
  have hsum : (∑ i : Fin K with i.val < m, w i) ≤ ∑ i : Fin K with i.val < n, w i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i _ _
      exact hw i
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  gcongr

private lemma threshold_zero (D : ℕ) (B : ℝ) (w : Fin K → ℝ) :
    threshold D B w 0 = 0 := by
  simp [threshold]

private lemma threshold_le_D (D : ℕ) {B : ℝ} (hB : 0 < B) {w : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (htot : ∑ k, w k ≤ B) (k : ℕ) (_hk : k ≤ K) :
    threshold D B w k ≤ D := by
  unfold threshold
  have hsum : (∑ i : Fin K with i.val < k, w i) ≤ B := by
    calc (∑ i : Fin K with i.val < k, w i) ≤ ∑ i : Fin K, w i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            simp at hi
            simp
          · intro i _ _
            exact hw i
      _ ≤ B := htot
  have hsum_nonneg : 0 ≤ ∑ i : Fin K with i.val < k, w i :=
    Finset.sum_nonneg fun i _ => hw i
  have hD : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hle : (D : ℝ) * (∑ i : Fin K with i.val < k, w i) / B ≤ (D : ℝ) := by
    rw [div_le_iff₀ hB]
    calc (D : ℝ) * (∑ i : Fin K with i.val < k, w i) ≤ (D : ℝ) * B := by gcongr
      _ = (D : ℝ) * (B : ℝ) := rfl
  have h0 : 0 ≤ (D : ℝ) * (∑ i : Fin K with i.val < k, w i) / B := by positivity
  have hlt : (D : ℝ) * (∑ i : Fin K with i.val < k, w i) / B < ((D + 1 : ℕ) : ℝ) := by
    have : (D : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have := (Nat.floor_lt h0).2 hlt
  omega

private lemma select_eq_some_iff (D : ℕ) {B : ℝ} (hB : 0 < B) {w : Fin K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (x : Fin D) (k : Fin K) :
    select D B w x = some k ↔
      threshold D B w k ≤ x.val ∧ x.val < threshold D B w (k + 1) := by
  let s : Finset (Fin K) := univ.filter fun j : Fin K =>
    threshold D B w j ≤ x.val ∧ x.val < threshold D B w (j + 1)
  constructor
  · intro hsel
    have hmin : s.min = (k : WithTop (Fin K)) := by
      unfold select at hsel
      exact hsel
    have hmem : k ∈ s := Finset.mem_of_min hmin
    simpa [s] using hmem
  · intro hx
    have hmem : k ∈ s := by
      simp [s, hx]
    have hmin : s.min = (k : WithTop (Fin K)) := by
      apply le_antisymm
      · exact Finset.min_le hmem
      · apply Finset.le_min
        intro j hj
        rw [WithTop.coe_le_coe]
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hj1, hj2⟩ := hj
        by_contra hle
        have hjk : j < k := lt_of_not_ge hle
        have hjval : j.val + 1 ≤ k.val := by
          have : j.val < k.val := hjk
          omega
        have hmono := threshold_mono D hB hw hjval
        have : x.val < x.val := lt_of_lt_of_le hj2 (le_trans hmono hx.1)
        exact lt_irrefl _ this
    unfold select
    exact hmin

private lemma card_interval (D a b : ℕ) (hab : a ≤ b) (hb : b ≤ D) :
    (univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b).card = b - a := by
  have hEq : (univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b) =
      (univ.filter fun x : Fin D => x < b) \ (univ.filter fun x : Fin D => x < a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · intro hx
      exact ⟨by omega, by omega⟩
    · intro hx
      exact ⟨by omega, by omega⟩
  have hsub : (univ.filter fun x : Fin D => x < a) ⊆
      (univ.filter fun x : Fin D => x < b) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  rw [hEq, Finset.card_sdiff_of_subset hsub, Fin.card_filter_val_lt,
    Fin.card_filter_val_lt]
  have haD : a ≤ D := le_trans hab hb
  rw [Nat.min_eq_right hb, Nat.min_eq_right haD]

private lemma sum_lt_succ (w : Fin K → ℝ) (k : Fin K) :
    (∑ i : Fin K with i.val < k.val + 1, w i)
      = (∑ i : Fin K with i.val < k.val, w i) + w k := by
  have hm : k ∉ Finset.univ.filter (fun i : Fin K => i.val < k.val) := by
    simp
  have hs : Finset.univ.filter (fun i : Fin K => i.val < k.val + 1) =
      insert k (Finset.univ.filter (fun i : Fin K => i.val < k.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      rcases lt_or_eq_of_le (by omega : i.val ≤ k.val) with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · intro hi
      rcases hi with rfl | hi
      · omega
      · omega
  rw [hs, Finset.sum_insert hm, add_comm]

-- Sketch: the selecting draws for k are exactly those x with T k ≤ x < T (k+1) (thresholds are
-- monotone since w ≥ 0, so the intervals are disjoint and `min` picks the unique one); their
-- number is T (k+1) − T k (≤ D since T ≤ D when the total ≤ B: the floor of D·s/B with s ≤ B).
-- ⌊a⌋₊ − ⌊b⌋₊ is within 1 of a − b for 0 ≤ b ≤ a (`Nat.floor_le`, `Nat.lt_floor_add_one`), and
-- a − b = D w_k / B.
/-- The number of draws selecting `k` is within `1` of `D w_k / B`. -/
theorem card_select (D : ℕ) {B : ℝ} (hB : 0 < B) {w : Fin K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (htot : ∑ k, w k ≤ B) (k : Fin K) :
    |((univ.filter fun x : Fin D => select D B w x = some k).card : ℝ) - D * w k / B| ≤ 1 := by
  let a := threshold D B w k
  let b := threshold D B w (k + 1)
  have hmono : a ≤ b := threshold_mono D hB hw (Nat.le_succ k.val)
  have hbD : b ≤ D := by
    apply threshold_le_D D hB hw htot (k + 1)
    have : k.val < K := k.isLt
    omega
  have haD : a ≤ D := le_trans hmono hbD
  have hfilter : (univ.filter fun x : Fin D => select D B w x = some k) =
      (univ.filter fun x : Fin D => a ≤ x.val ∧ x.val < b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact select_eq_some_iff D hB hw x k
  have hcard : (univ.filter fun x : Fin D => select D B w x = some k).card = b - a := by
    rw [hfilter]
    exact card_interval D a b hmono hbD
  have hsum := sum_lt_succ w k
  have hsum' : (∑ i : Fin K with i.val < (k : ℕ) + 1, w i)
      = (∑ i : Fin K with i.val < (k : ℕ), w i) + w k := by
    simpa using hsum
  let Xc : ℝ := (D : ℝ) * (∑ i : Fin K with i.val < (k : ℕ), w i) / B
  let Xn : ℝ := (D : ℝ) * (∑ i : Fin K with i.val < (k : ℕ) + 1, w i) / B
  have hXc0 : 0 ≤ Xc := by
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg fun i _ => hw i)
    · exact le_of_lt hB
  have hXn0 : 0 ≤ Xn := by
    apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg D) (Finset.sum_nonneg fun i _ => hw i)
    · exact le_of_lt hB
  have ha_le : (a : ℝ) ≤ Xc := Nat.floor_le hXc0
  have ha_lt : Xc < (a : ℝ) + 1 := Nat.lt_floor_add_one Xc
  have hb_le : (b : ℝ) ≤ Xn := Nat.floor_le hXn0
  have hb_lt : Xn < (b : ℝ) + 1 := Nat.lt_floor_add_one Xn
  have hdiff : Xn - Xc = (D : ℝ) * w k / B := by
    simp only [Xc, Xn]
    rw [hsum']
    field_simp
    ring
  rw [hcard, Nat.cast_sub hmono]
  rw [abs_le]
  constructor <;> linarith

end BlockFlow.Gen.Selection
