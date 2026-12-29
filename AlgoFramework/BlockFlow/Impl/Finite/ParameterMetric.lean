import BlockFlow.Impl.Finite.RetryWork
import BlockFlow.Ipm.Driver.BlockGridMetric
import BlockFlow.Ipm.Driver.ScalarCapsSize

/-!
# Word magnitude of the finite solver parameters

The parameter record contains truncated signed scalars, search counts
and grid powers. Use the same public block cap as the local equation
solver and retain explicit dependence on the physical precision.
-/

namespace BlockFlow.Impl.Finite.AttemptSpec

open BlockFlow BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd
open BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim BlockFlow.Impl
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Formalgo Formalgo.Lib.IR

variable {S : SaddleSystem} {b : ℕ} (c : AttemptSpec S (2 ^ b))

-- Sketch: Both halves of the signed pair are canonical and the
-- scalar truncation error fits the block budget.
theorem truncated_fit (h : c.Sized) {v : ℝ} (hv : |v| ≤ blockMagnitude c.R c.k) :
    WordMetric.Fits (blockMetricCap c.R c.k c.g) (truncateReal c.n v) := by
  have hn : 0 < c.n := (gridAt_pos c.R _).trans_le h.grid
  exact blockScalar_fit h.scale hn h.limit (truncateReal_canonical _ _) hv
    ((truncateReal_bound hn _).2.le.trans (blockGridError_of_scale h.scale h.grid))

-- Sketch: Compare all nine fields with one dyadic power. The two
-- signed fields have two words each, giving eleven words in total.
theorem params_metric (h : c.Sized) (hg : 106 * c.k + 3286 ≤ c.g) :
    inputMetric c.header.1.2.1 ≤ blockMetricCap c.R c.k c.g := by
  let cap := blockMetricCap c.R c.k c.g
  let D := 2 * c.g + 12 * c.k + 304
  have hD : 2 ≤ dyadicScale c.R := h.scale.trans (le_dyadicScale c.R)
  have hb := scaleBits_pos h.scale
  have hp {j : ℕ} (hj : j ≤ D) : gridAt c.R j ≤ cap :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj)
  have hs {z j : ℕ} (hz : z ≤ j * scaleBits c.R) (hj : j ≤ D) : z ≤ cap :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (hz.trans (Nat.mul_le_mul_right _ hj)))
  have hu := scalar_upCap_log h.scale h.positive h.upper
  have hd := scalar_downCap_log h.scale h.positive h.upper h.sparse h.lower h.ceiling
  have hm := c.truncated_fit h (v := S.mu) (by
    rw [abs_of_pos S.mu_pos]
    exact S.mu_le_one.trans (blockMagnitude_ge h.scale _))
  have ha := c.truncated_fit h (v := c.a.h) (by
    have h0 := h.step
    have he : 0 < c.a.h := lt_of_lt_of_le (by have := hD; positivity) h0
    rw [abs_of_pos he]
    exact h.small.trans (constant_le_power hD (by
      exact le_trans (by norm_num : (15 : ℝ) ≤ 2 ^ 4)
        (pow_le_pow_right₀ (by norm_num) (by omega)))))
  have hn : c.n ≤ cap := h.limit.trans (hp (by unfold D; omega))
  have ht : scalarGridDepth c.R c.k ≤ cap :=
    hs (j := 58 * c.k + 2058) le_rfl (by unfold D; omega)
  apply WordMetric.metric_le
  · have hpc : blockPriceCap c.R c.k ≤ cap := hp (by unfold D; omega)
    have hnc : blockNumeratorCap c.R c.k c.g ≤ cap := hp (by unfold D; omega)
    have hrc : scalarGridPower c.R c.k ≤ cap := hp (by unfold D; omega)
    exact WordMetric.prod (WordMetric.nat hn) (WordMetric.prod hm
      (WordMetric.prod (WordMetric.nat hpc) (WordMetric.prod (WordMetric.nat hnc)
      (WordMetric.prod ha (WordMetric.prod (WordMetric.nat hrc)
      (WordMetric.prod (WordMetric.nat (hs hu (by unfold D; omega)))
      (WordMetric.prod (WordMetric.nat (hs hd (by unfold D; omega))) (WordMetric.nat ht))))))))
  · change 11 ≤ cap
    apply hs (j := 11) _ (by unfold D; omega)
    omega

-- Sketch: The two numerator estimates are at most cubic in
-- the largest stored parameter. Two additional bits cover the sum.
private theorem numerator_bits (p : Params) {w : ℕ} (hp : inputMetric p ≤ 2 ^ w) :
    max (inputMetric p) (max (priceNumeratorBound p) (responseNumeratorBound p)) ≤
      2 ^ (3 * w + 2) := by
  let M := 2 ^ w
  have hf : WordMetric.Fits M p := fun _ hw => (WordMetric.fits_metric _ _ hw).trans hp
  rcases p with ⟨n, μ, pc, nc, h, t, u, d, j⟩
  simp only [WordMetric.prod_iff, WordMetric.nat_iff] at hf
  have hn := hf.1
  have ht := hf.2.2.2.2.2.1
  have hc := hf.2.2.1
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  refine le_trans (b := max M (max (2 * M * M) (2 * M * M * M + M * M))) ?_ ?_
  · unfold priceNumeratorBound responseNumeratorBound
    dsimp only
    gcongr
  · rw [pow_add, Nat.mul_comm 3 w, pow_mul]
    change max M (max (2 * M * M) (2 * M * M * M + M * M)) ≤ M ^ 3 * 2 ^ 2
    generalize M = z at *
    cases z with
    | zero => omega
    | succ z =>
      simp only [max_le_iff]
      constructor
      · ring_nf; omega
      · constructor <;> ring_nf <;> omega

theorem arithmetic_le (h : c.Sized) (hg : 106 * c.k + 3286 ≤ c.g) :
    c.arithmeticBits ≤ 3 * ((2 * c.g + 12 * c.k + 304) * scaleBits c.R) + 3 := by
  have ht := numerator_bits _ (c.params_metric h hg)
  have hl := (Nat.log_mono_right (b := 2) ht).trans_eq (Nat.log_pow (by decide) _)
  rw [arithmeticBits, Nat.log2_eq_log_two]
  exact Nat.add_le_add_right hl 1

end BlockFlow.Impl.Finite.AttemptSpec
