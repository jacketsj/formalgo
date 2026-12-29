import BlockFlow.Ipm.Driver.GridExitIntegral
import BlockFlow.Ipm.Driver.ForestGridMagnitude

/-!
# L6: magnitude of the grid output and forest accumulators

Paper §8. The blend is bounded by the capacity, the shifted
demand by m times that bound, and the anchored price by B⁴⁸.
Including grid errors, the blend and demand numerators are
bounded by μB² and price numerators by μB⁴⁹. Every subtree
sum is bounded by μB⁵.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
open BlockFlow.Ipm.Exit BlockFlow.Ipm.CenterGap

variable {I : BlockInstance}

-- Sketch: Express x as its perturbation of y plus y.
private theorem abs_approx_le {x y η C : ℝ} (h : |x - y| ≤ η) (hy : |y| ≤ C) :
    |x| ≤ C + η := by
  calc
    |x| = |(x - y) + y| := by congr 1; ring
    _ ≤ |x - y| + |y| := abs_add_le _ _
    _ ≤ _ := by linarith

-- Sketch: Multiply the absolute-value quotient bound by its positive denominator.
private theorem abs_numerator_le {x : ℤ} {μ C : ℝ} (hμ : 0 < μ)
    (h : |(x : ℝ) / μ| ≤ C) : |(x : ℝ)| ≤ μ * C := by
  rw [abs_div, abs_of_pos hμ] at h
  simpa [mul_comm] using (div_le_iff₀ hμ).mp h

/-- Input numerators are polynomially bounded relative to their common
denominator. Lower-bound numerators are exact externally supplied data. -/
-- Sketch: Use the capacity bound for the blend, feasible starting flow
-- for the shifted demand, and anchored price bound for the price.
theorem LinearProblem.grid_input_magnitude (d : LinearProblem I)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    {root : Fin I.n} (input : GridExitInput s d.R root) :
    (∀ e, |(input.blendNum e : ℝ)| ≤ input.denom * dyadicScale d.R ^ 2) ∧
    (∀ v, |(input.demandNum v : ℝ)| ≤ input.denom * dyadicScale d.R ^ 2) ∧
    (∀ v, |(input.priceNum v : ℝ)| ≤ input.denom * dyadicScale d.R ^ 49) := by
  let B := dyadicScale d.R
  have hB := d.data.mono (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hμ : (0 : ℝ) < input.denom := by exact_mod_cast input.denom_pos
  have hη : exitGridError d.R ≤ 1 := by
    rw [exitGridError_eq]
    exact (div_le_one (pow_pos hB0 _)).mpr (one_le_pow₀ (by linarith [hB.two_le]))
  have hblend (e : Fin I.m) : |blend s.X e| ≤ B := by
    have hposF : 0 < I.flowOf s.X e := hs.ipm.2.1 (.inl e)
    have hposS : 0 < I.slackOf s.X e := hs.ipm.2.1 (.inr (.inl e))
    have hcap0 : 0 ≤ I.cap e := by unfold BlockInstance.cap; linarith [I.lower_lt_upper e]
    have hden : 0 < I.flowOf s.X e + I.slackOf s.X e := by linarith
    unfold blend
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hcap0 hposF.le) hden.le)]
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_right (hB.cap_le e) hposF.le
    nlinarith only [hh, mul_nonneg hB0.le hposS.le]
  have hdem (v : Fin I.n) : |I.shiftedDemand v| ≤ B ^ 2 := by
    have hbal := liftStart_onSlice d.feasible (.inl v)
    change I.G.inflow (I.flowOf (liftStart I d.f0)) v = I.shiftedDemand v at hbal
    have hf (e : Fin I.m) : |I.flowOf (liftStart I d.f0) e| ≤ B := by
      change |d.f0 e - I.lower e| ≤ B
      rw [abs_of_nonneg (sub_nonneg.mpr (d.feasible.1 e).1.le)]
      have hc := hB.cap_le e
      unfold BlockInstance.cap at hc
      linarith [(d.feasible.1 e).2]
    rw [← hbal]
    calc
      _ ≤ I.m * B := abs_inflow_bound I.G _ v hB0.le hf
      _ ≤ B ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hB.edges_le hB0.le
  have hprice := active_anchored_price_bound d.feasible d.curvature d.connected
    d.edges d.eps_pos d.data hs root
  refine ⟨?_, ?_, ?_⟩
  · intro e
    apply abs_numerator_le hμ
    have hh := abs_approx_le (input.blend_error e) (hblend e)
    exact hh.trans (by nlinarith [hη, hB.two_le])
  · intro v
    apply abs_numerator_le hμ
    rw [input.demand_eq]
    exact hdem v
  · intro v
    apply abs_numerator_le hμ
    have hh := abs_approx_le (input.price_error v) (hprice v)
    refine hh.trans ?_
    have hpow : 1 ≤ B ^ 48 := one_le_pow₀ (by linarith [hB.two_le])
    calc
      _ ≤ 2 * B ^ 48 := by linarith [hη, hpow]
      _ ≤ B * B ^ 48 := mul_le_mul_of_nonneg_right hB.two_le (pow_nonneg hB0.le _)
      _ = _ := by ring

/-- Every residual-demand subtree sum of the actual grid exit fits
μB⁵; consequently all repaired shifted numerators fit μB⁶. -/
-- Sketch: Substitute C=H=μB² and n,m≤B in the generic forest
-- accumulator estimates.
theorem LinearProblem.grid_repair_magnitude (d : LinearProblem I)
    (hsize : (I.n + I.m : ℝ) ≤ d.R)
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    {root : Fin I.n} (input : GridExitInput s d.R root)
    (F : Finset (Fin I.m)) :
    (∀ S : Finset (Fin I.n),
      |((∑ v ∈ S, (input.demandNum v - I.G.inflow input.blendNum v) : ℤ) : ℝ)| ≤
        input.denom * dyadicScale d.R ^ 5) ∧
    (∀ e, |(repairNumerator I.G F input.blendNum input.demandNum e : ℝ)| ≤
      input.denom * dyadicScale d.R ^ 6) := by
  let B := dyadicScale d.R
  let μ : ℝ := input.denom
  let C := μ * B ^ 2
  have hB := d.data.mono (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith [hB.two_le]
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hC : 0 ≤ C := mul_nonneg hμ (sq_nonneg _)
  have hN : (I.n : ℝ) ≤ B := by
    have hh := hsize.trans (le_dyadicScale d.R)
    linarith [Nat.cast_nonneg (α := ℝ) I.m]
  obtain ⟨hM, hD, _⟩ := d.grid_input_magnitude hs input
  have hcoeff : (I.n : ℝ) * (C + (I.m : ℝ) * C) ≤ μ * B ^ 5 := calc
    _ ≤ B * (C + B * C) := mul_le_mul hN
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hB.edges_le hC)) (by positivity) hB0.le
    _ = μ * (B ^ 3 + B ^ 4) := by unfold C; ring
    _ ≤ μ * (B ^ 4 + B ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ hμ
      have hh : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide)
      exact add_le_add hh le_rfl
    _ ≤ μ * (B * B ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ hμ
      have hh := mul_le_mul_of_nonneg_right hB.two_le (pow_nonneg hB0.le 4)
      linarith only [hh]
    _ = _ := by ring
  constructor
  · intro S
    exact (forestResidualSum_bound I.G input.blendNum input.demandNum hC hC hM hD S).trans hcoeff
  · intro e
    calc
      _ ≤ C + I.n * (C + I.m * C) := repairNumerator_bound I.G F _ _ hC hC hM hD e
      _ ≤ μ * B ^ 2 + μ * B ^ 5 := add_le_add le_rfl hcoeff
      _ ≤ μ * B ^ 5 + μ * B ^ 5 := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [hB.two_le]) (by decide)) hμ) le_rfl
      _ = μ * (2 * B ^ 5) := by ring
      _ ≤ μ * (B * B ^ 5) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hB.two_le (pow_nonneg hB0.le _)) hμ
      _ = _ := by ring

end BlockFlow.Ipm.Driver
