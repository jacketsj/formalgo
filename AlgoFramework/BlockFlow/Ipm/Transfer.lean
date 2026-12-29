import BlockFlow.Ipm.Progress

/-!
# Precision transfer for linear costs (paper §6 "Precision"), task P10d

For a constant cost gradient (linear costs, the max-flow case) the Bregman part of `J`
vanishes, so `J(V, X) = Σ k_i j(X_i/V_i)`. Then:
* `ratio_close`: `J(U, X) ≤ ξ²` with `ξ ≤ 1/10` gives `|X_i/U_i − 1| ≤ 2ξ` for all `i`;
* `transfer_J`: if `|X_i/U_i − 1| ≤ δ ≤ 1/2` for all `i`, then for any `V > 0`
  `J(V, X) ≤ (1 + 4δ) J(V, U) + 8δν`.
So an approximate point inherits the exact-center bounds of the stage changes (P10c) with
plenty of slack. General convex costs need a continuity argument for the Bregman part
(remaining work for the block-convex result).

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.Ipm.Transfer

open BlockFlow Finset

variable {I : BlockInstance}

private lemma mult_ge_one' (I : BlockInstance) (i : I.Coord) : 1 ≤ I.mult i := by
  rcases i with e | e | j
  · simp [BlockInstance.mult]
  · simp [BlockInstance.mult]
  · simp only [BlockInstance.mult]
    unfold BlockInstance.groupSize
    rcases I.group_nonempty j with ⟨e0, he0⟩
    have hmem : e0 ∈ Finset.univ.filter (fun e : Fin I.m => I.group e = j) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ e0, he0⟩
    have hpos : 0 < (Finset.univ.filter (fun e : Fin I.m => I.group e = j)).card :=
      Finset.card_pos.mpr ⟨e0, hmem⟩
    exact_mod_cast Nat.succ_le_of_lt hpos

-- Sketch: with gC ≡ w, gC z − gC z' = 0, so `Progress.J_eq` gives J = barrierPart (the τ term is
-- τ·(bregC + bregC) and bregC v w + bregC w v = Σ (gC v − gC w)(v − w) = 0 — unfold bregC).
/-- For a constant cost gradient, `J` is the barrier part. -/
theorem J_linear (w : Fin I.J → ℝ) (st : I.Stage) {Xs X : I.Coord → ℝ} (hXs : I.Pos Xs)
    (hX : I.Pos X) :
    I.Jmeas (fun _ => w) st Xs X = Progress.barrierPart I Xs X := by
  rw [Progress.J_eq (fun _ => w) st hXs hX]
  have hb : Progress.bregC I (fun _ => w) (I.loadOf X) (I.loadOf Xs) +
      Progress.bregC I (fun _ => w) (I.loadOf Xs) (I.loadOf X) = 0 := by
    unfold Progress.bregC
    have hsum : (∑ j : Fin I.J, w j * (I.loadOf X j - I.loadOf Xs j)) =
        (∑ j : Fin I.J, w j * (I.loadOf X j - I.loadOf Xs j)) := rfl
    have hneg : (∑ j : Fin I.J, w j * (I.loadOf Xs j - I.loadOf X j)) =
        -∑ j : Fin I.J, w j * (I.loadOf X j - I.loadOf Xs j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hneg]
    ring
  rw [hb, mul_zero, add_zero]

-- Sketch: each term mult i · j(X_i/U_i) ≥ j(X_i/U_i) ≥ 0 (mult ≥ 1, j ≥ 0), so j(t) ≤ ξ² for
-- t = X_i/U_i. j(t) = (t − 1)²/t ≤ ξ² ≤ 1/100 forces t ∈ [0.9, 1.11] (else j(t) > 1/100) and then
-- (t − 1)² ≤ ξ² t ≤ 1.11 ξ² < 4ξ², so |t − 1| ≤ 2ξ. (Compare the legacy
-- `ratio_bounds_of_sym_le_tenth` in briefs/legacy/Duality.lean.txt.)
/-- `J ≤ ξ²` gives relative closeness `2ξ` (linear costs). -/
theorem ratio_close (w : Fin I.J → ℝ) (st : I.Stage) {U X : I.Coord → ℝ} (hU : I.Pos U)
    (hX : I.Pos X) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 10)
    (hJ : I.Jmeas (fun _ => w) st U X ≤ ξ ^ 2) :
    ∀ i, |X i / U i - 1| ≤ 2 * ξ := by
  intro i
  rw [J_linear w st hU hX] at hJ
  set t : ℝ := X i / U i with htdef
  have ht : 0 < t := div_pos (hX i) (hU i)
  have hbar_nn : 0 ≤ Progress.barrierPart I U X := Progress.barrierPart_nonneg hU hX
  have hsingle : I.mult i * Gen.Barrier.j t ≤ Progress.barrierPart I U X := by
    unfold Progress.barrierPart
    refine Finset.single_le_sum (f := fun i' =>
      I.mult i' * Gen.Barrier.j (X i' / U i')) ?_ (Finset.mem_univ i)
    intro i' _
    exact mul_nonneg (le_of_lt (I.mult_pos i'))
      (Gen.Barrier.j_nonneg (div_pos (hX i') (hU i')))
  have hjt_nn : 0 ≤ Gen.Barrier.j t := Gen.Barrier.j_nonneg ht
  have hmult : 1 ≤ I.mult i := mult_ge_one' I i
  have hjt_le : Gen.Barrier.j t ≤ ξ ^ 2 := by
    have h1 : Gen.Barrier.j t ≤ I.mult i * Gen.Barrier.j t := by
      have := mul_le_mul_of_nonneg_right hmult hjt_nn
      simpa [one_mul] using this
    linarith
  have hξ_sq_le : ξ ^ 2 ≤ 1 / 100 := by nlinarith [hξ0, hξ]
  have hjt_small : Gen.Barrier.j t ≤ 1 / 100 := le_trans hjt_le hξ_sq_le
  have ht_le_two : t ≤ 2 := by
    by_contra hgt
    have h2t : 2 < t := lt_of_not_ge hgt
    have hprod_eq : t * (Gen.Barrier.j t - 1 / 2) = (t - 2) * (t - 1 / 2) := by
      unfold Gen.Barrier.j
      field_simp [ne_of_gt ht]
      ring
    have hprod : 0 ≤ t * (Gen.Barrier.j t - 1 / 2) := by
      rw [hprod_eq]
      exact mul_nonneg (by linarith) (by linarith)
    have hnonneg : 0 ≤ Gen.Barrier.j t - 1 / 2 :=
      (mul_nonneg_iff_of_pos_left ht).mp hprod
    linarith
  have hsq : (t - 1) ^ 2 ≤ (2 * ξ) ^ 2 := by
    have hj := Gen.Barrier.j_eq_sq_div (ne_of_gt ht)
    have hle : (t - 1) ^ 2 / t ≤ ξ ^ 2 := by
      rw [← hj]
      exact hjt_le
    rw [div_le_iff₀ ht] at hle
    have hξ2 : 0 ≤ ξ ^ 2 := sq_nonneg ξ
    nlinarith [hle, ht_le_two, hξ2, ht]
  have h2ξ : 0 ≤ 2 * ξ := by linarith
  have habs := abs_le_of_sq_le_sq hsq h2ξ
  simpa [htdef] using habs

-- Sketch: J_linear for both. With t = U_i/V_i and X_i/V_i = t(1 + d), |d| ≤ δ ≤ 1/2:
-- j(t(1+d)) = t(1+d) + 1/(t(1+d)) − 2 ≤ t(1 + δ) + (1/t)(1 + 2δ) − 2 (1/(1+d) ≤ 1 + 2δ for
-- |d| ≤ δ ≤ 1/2) ≤ j(t) + 2δ(t + 1/t) = j(t) + 2δ(j(t) + 2). Multiply by mult i, sum:
-- ≤ (1 + 2δ) J(V,U) + 4δ ν ≤ (1 + 4δ) J(V, U) + 8δν (`sum_mult`).
private lemma j_mul_le_of_abs_close {t y δ : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hclose : |y - 1| ≤ δ) :
    Gen.Barrier.j (t * y) ≤ Gen.Barrier.j t + 2 * δ * (Gen.Barrier.j t + 2) := by
  have hd := abs_le.mp hclose
  have hy_lo : 1 - δ ≤ y := by linarith
  have hy_hi : y ≤ 1 + δ := by linarith
  have hδle : δ ≤ 1 := by linarith
  have h_inv : y⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_eq_one_div, div_le_iff₀ hy]
    have hbase : 1 ≤ (1 - δ) * (1 + 2 * δ) := by nlinarith
    have hmul : (1 - δ) * (1 + 2 * δ) ≤ y * (1 + 2 * δ) :=
      mul_le_mul_of_nonneg_right hy_lo (by linarith)
    linarith
  have hty : 0 < t * y := mul_pos ht hy
  have hty_upper : t * y ≤ t * (1 + δ) :=
    mul_le_mul_of_nonneg_left hy_hi (le_of_lt ht)
  have hinvty : (t * y)⁻¹ ≤ t⁻¹ * (1 + 2 * δ) := by
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left h_inv (le_of_lt (inv_pos.mpr ht))
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht
  calc
    Gen.Barrier.j (t * y) = t * y + (t * y)⁻¹ - 2 := rfl
    _ ≤ t * (1 + δ) + t⁻¹ * (1 + 2 * δ) - 2 := by linarith
    _ = (t + t⁻¹ - 2) + δ * t + 2 * δ * t⁻¹ := by ring
    _ ≤ (t + t⁻¹ - 2) + 2 * δ * (t + t⁻¹) := by
      have h1 : 0 ≤ δ * t := mul_nonneg hδ0 (le_of_lt ht)
      have h2 : 0 ≤ δ * t⁻¹ := mul_nonneg hδ0 (le_of_lt htinv)
      nlinarith
    _ = Gen.Barrier.j t + 2 * δ * (Gen.Barrier.j t + 2) := by
      unfold Gen.Barrier.j
      ring

/-- **Precision transfer** (linear costs). -/
theorem transfer_J (w : Fin I.J → ℝ) (st : I.Stage) {U V X : I.Coord → ℝ} (hU : I.Pos U)
    (hV : I.Pos V) (hX : I.Pos X) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ i, |X i / U i - 1| ≤ δ) :
    I.Jmeas (fun _ => w) st V X ≤ (1 + 4 * δ) * I.Jmeas (fun _ => w) st V U + 8 * δ * I.nu := by
  rw [J_linear w st hV hX, J_linear w st hV hU]
  unfold Progress.barrierPart
  calc
    ∑ i, I.mult i * Gen.Barrier.j (X i / V i)
        ≤ ∑ i, ((1 + 4 * δ) * (I.mult i * Gen.Barrier.j (U i / V i)) +
            8 * δ * I.mult i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set t : ℝ := U i / V i
          set y : ℝ := X i / U i
          have ht : 0 < t := div_pos (hU i) (hV i)
          have hy : 0 < y := div_pos (hX i) (hU i)
          have hratio : X i / V i = t * y := by
            simp only [t, y]
            field_simp [ne_of_gt (hU i), ne_of_gt (hV i)]
          have hscalar := j_mul_le_of_abs_close ht hy hδ0 hδ (hclose i)
          have hjU_nn : 0 ≤ Gen.Barrier.j t := Gen.Barrier.j_nonneg ht
          have hk_nn : 0 ≤ I.mult i := le_of_lt (I.mult_pos i)
          calc
            I.mult i * Gen.Barrier.j (X i / V i)
                = I.mult i * Gen.Barrier.j (t * y) := by rw [hratio]
            _ ≤ I.mult i * (Gen.Barrier.j t + 2 * δ * (Gen.Barrier.j t + 2)) :=
                  mul_le_mul_of_nonneg_left hscalar hk_nn
            _ ≤ I.mult i * ((1 + 4 * δ) * Gen.Barrier.j t + 8 * δ) := by
                  refine mul_le_mul_of_nonneg_left ?_ hk_nn
                  nlinarith [hjU_nn, hδ0]
            _ = (1 + 4 * δ) * (I.mult i * Gen.Barrier.j t) + 8 * δ * I.mult i := by ring
    _ = (1 + 4 * δ) * (∑ i, I.mult i * Gen.Barrier.j (U i / V i)) + 8 * δ * I.nu := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, I.sum_mult]

end BlockFlow.Ipm.Transfer
