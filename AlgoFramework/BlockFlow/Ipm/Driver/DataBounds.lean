import BlockFlow.Ipm.Driver.StageCost
import BlockFlow.Ipm.CenterBounds

/-!
# L6: bounds from the data scale

Paper §1 defines R from the graph size, accuracy parameters, starting
cost, edge coefficients, capacities and distances to the capacity
bounds. Paper §6 needs polynomial upper bounds on slice coordinates
and reciprocal bounds on the supplied positive point. These are
derived once here. The stage schedule can use any R satisfying
DataBounds, including max(2, BlockInstance.R).
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Start BlockFlow.Ipm.Loop Finset
open BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- Pointwise facts contained in the paper's input scale. -/
structure DataBounds (I : BlockInstance) (f0 : Fin I.m → ℝ) (L ε δ R : ℝ) : Prop where
  two_le : 2 ≤ R
  edges_le : (I.m : ℝ) ≤ R
  curvature_le : L ≤ R
  inv_eps_le : ε⁻¹ ≤ R
  inv_delta_le : δ⁻¹ ≤ R
  cost_le : I.objective f0 ≤ R
  cap_le : ∀ e, I.cap e ≤ R
  coeff_le : ∀ e, I.coeff e ≤ R
  inv_coeff_le : ∀ e, (I.coeff e)⁻¹ ≤ R
  inv_flow_le : ∀ e, (f0 e - I.lower e)⁻¹ ≤ R
  inv_slack_le : ∀ e, (I.upper e - f0 e)⁻¹ ≤ R

/-- An upper bound on the data scale may be enlarged. -/
-- Sketch: Every field is an upper bound on input data.
theorem DataBounds.mono {f0 : Fin I.m → ℝ} {L ε δ R B : ℝ}
    (h : DataBounds I f0 L ε δ R) (hRB : R ≤ B) : DataBounds I f0 L ε δ B := by
  exact ⟨h.two_le.trans hRB, h.edges_le.trans hRB, h.curvature_le.trans hRB,
    h.inv_eps_le.trans hRB, h.inv_delta_le.trans hRB, h.cost_le.trans hRB,
    fun e => (h.cap_le e).trans hRB, fun e => (h.coeff_le e).trans hRB,
    fun e => (h.inv_coeff_le e).trans hRB, fun e => (h.inv_flow_le e).trans hRB,
    fun e => (h.inv_slack_le e).trans hRB⟩

/-- The input scale supplies all the DataBounds fields. -/
-- Sketch: Select the relevant arm of each maximum. Each edge term is
-- nonnegative and hence bounded by the sum of edge scales.
theorem dataBounds_of_R (f0 : Fin I.m → ℝ) (L ε δ : ℝ) :
    DataBounds I f0 L ε δ (max 2 (I.R f0 L ε δ)) := by
  let R := max 2 (I.R f0 L ε δ)
  have hR : I.R f0 L ε δ ≤ R := le_max_right _ _
  have hfirst : max (max (I.n + I.m : ℝ) L) (max ε⁻¹ δ⁻¹) ≤ R :=
    (le_max_left _ _ : _ ≤ I.R f0 L ε δ).trans hR
  have hsecond : max (I.objective f0) (∑ e, I.edgeScale f0 e) ≤ R :=
    (le_max_right _ _ : _ ≤ I.R f0 L ε δ).trans hR
  have hsize : max (I.n + I.m : ℝ) L ≤ R := (le_max_left _ _).trans hfirst
  have hacc : max ε⁻¹ δ⁻¹ ≤ R := (le_max_right _ _).trans hfirst
  have hedge : ∀ e, I.edgeScale f0 e ≤ R := by
    intro e
    have hnonneg : ∀ e, 0 ≤ I.edgeScale f0 e := by
      intro e
      unfold BlockInstance.edgeScale
      exact (show 0 ≤ I.upper e - I.lower e by linarith [I.lower_lt_upper e]).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    exact (single_le_sum (fun j _ => hnonneg j) (mem_univ e)).trans
      ((le_max_right _ _).trans hsecond)
  have hcap : ∀ e, max (I.cap e) (max (I.coeff e) (I.coeff e)⁻¹) ≤ R :=
    fun e => (le_max_left _ _).trans (hedge e)
  have hcoeff : ∀ e, max (I.coeff e) (I.coeff e)⁻¹ ≤ R :=
    fun e => (le_max_right _ _).trans (hcap e)
  have hfs : ∀ e, max (f0 e - I.lower e)⁻¹ (I.upper e - f0 e)⁻¹ ≤ R :=
    fun e => (le_max_right _ _).trans (hedge e)
  exact ⟨le_max_left _ _, (by linarith [Nat.cast_nonneg (α := ℝ) I.n] : (I.m : ℝ) ≤ I.n + I.m).trans
      ((le_max_left _ _).trans hsize), (le_max_right _ _).trans hsize,
    (le_max_left _ _).trans hacc, (le_max_right _ _).trans hacc,
    (le_max_left _ _).trans hsecond, fun e => (le_max_left _ _).trans (hcap e),
    fun e => (le_max_left _ _).trans (hcoeff e), fun e => (le_max_right _ _).trans (hcoeff e),
    fun e => (le_max_left _ _).trans (hfs e), fun e => (le_max_right _ _).trans (hfs e)⟩

/-- The supplied lifted starting point is bounded below by R⁻². -/
-- Sketch: Each flow/slack and coefficient is at least 1/R. Every group
-- has at least one edge, giving one term ≥ 1/R² in its load.
theorem liftStart_lower {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (h : DataBounds I f0 L ε δ R) :
    ∀ i, 1 / R ^ 2 ≤ liftStart I f0 i := by
  have hR : 0 < R := by linarith [h.two_le]
  have hlower {x : ℝ} (hx : 0 < x) (hinv : x⁻¹ ≤ R) : 1 / R ≤ x := by
    rw [div_le_iff₀ hR]
    rw [← one_div, div_le_iff₀ hx] at hinv
    linarith
  have hflow : ∀ e, 1 / R ≤ f0 e - I.lower e :=
    fun e => hlower (sub_pos.mpr (hf0.1 e).1) (h.inv_flow_le e)
  have hslack : ∀ e, 1 / R ≤ I.upper e - f0 e :=
    fun e => hlower (sub_pos.mpr (hf0.1 e).2) (h.inv_slack_le e)
  have hcoef : ∀ e, 1 / R ≤ I.coeff e :=
    fun e => hlower (I.coeff_pos e) (h.inv_coeff_le e)
  have hsmall : 1 / R ^ 2 ≤ 1 / R := by
    apply one_div_le_one_div_of_le hR
    nlinarith [h.two_le]
  intro i
  rcases i with e | e | j
  · exact hsmall.trans (hflow e)
  · exact hsmall.trans (hslack e)
  · change 1 / R ^ 2 ≤ I.load f0 j
    rcases I.group_nonempty j with ⟨e, he⟩
    have hmem : e ∈ Finset.univ.filter (fun e => I.group e = j) := by simp [he]
    have hmul := mul_le_mul (hcoef e) (hflow e)
      (by positivity : 0 ≤ 1 / R) (I.coeff_pos e).le
    have heq : (1 / R) * (1 / R) = 1 / R ^ 2 := by ring
    rw [heq] at hmul
    unfold BlockInstance.load
    exact hmul.trans (single_le_sum (fun f _ =>
      mul_nonneg (I.coeff_pos f).le (sub_nonneg.mpr (hf0.1 f).1.le)) hmem)

/-- Every positive point on the lifted feasible slice is coordinatewise at most R³. -/
-- Sketch: CenterBounds.center_upper uses only the slice and positivity.
-- Its load bound is a sum of at most m products of two terms ≤ R.
theorem slice_upper {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (h : DataBounds I f0 L ε δ R) {X : I.Coord → ℝ} (hs : I.OnSlice X) (hp : I.Pos X) :
    ∀ i, X i ≤ R ^ 3 := by
  have hR : 0 ≤ R := by linarith [h.two_le]
  have hR3 : R ≤ R ^ 3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ R by linarith [h.two_le]) (show 1 ≤ 3 by decide)
  obtain ⟨hfs, hz⟩ := center_upper hs hp
  intro i
  rcases i with e | e | j
  · exact (hfs e).1.trans ((h.cap_le e).trans hR3)
  · exact (hfs e).2.trans ((h.cap_le e).trans hR3)
  · exact (hz j).trans (calc
      ∑ e, I.coeff e * I.cap e ≤ ∑ _e : Fin I.m, R ^ 2 := by
        apply sum_le_sum
        intro e _
        rw [pow_two]
        exact mul_le_mul (h.coeff_le e) (h.cap_le e)
          (by unfold BlockInstance.cap; linarith [I.lower_lt_upper e]) hR
      _ = I.m * R ^ 2 := by simp
      _ ≤ R ^ 3 := by
        rw [show R ^ 3 = R * R ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right h.edges_le (sq_nonneg R))

/-- Uniform bound on the initial penalty throughout the positive feasible slice. -/
-- Sketch: X/X⁰ ≤ R^5 by the preceding coordinate bounds; sum against k_i.
theorem initial_penalty_le {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (h : DataBounds I f0 L ε δ R)
    {X : I.Coord → ℝ} (hs : I.OnSlice X) (hp : I.Pos X) :
    ∑ i, (startStage I f0 L).c i * X i ≤ 3 * R ^ 6 := by
  have hR : 0 < R := by linarith [h.two_le]
  have hratio : ∀ i, X i / liftStart I f0 i ≤ R ^ 5 := by
    intro i
    rw [div_le_iff₀ (liftStart_pos hf0 i)]
    have hmul := mul_le_mul_of_nonneg_left (liftStart_lower hf0 h i)
      (pow_nonneg hR.le 5)
    have heq : R ^ 5 * (1 / R ^ 2) = R ^ 3 := by
      field_simp
    rw [heq] at hmul
    exact (slice_upper h hs hp i).trans hmul
  calc
    ∑ i, (startStage I f0 L).c i * X i ≤ ∑ i, I.mult i * R ^ 5 := by
      apply sum_le_sum
      intro i _
      change I.mult i / liftStart I f0 i * X i ≤ _
      calc
        I.mult i / liftStart I f0 i * X i = I.mult i * (X i / liftStart I f0 i) := by ring
        _ ≤ I.mult i * R ^ 5 := mul_le_mul_of_nonneg_left (hratio i) (I.mult_pos i).le
    _ = I.nu * R ^ 5 := by rw [← sum_mul, I.sum_mult]
    _ ≤ 3 * R ^ 6 := by
      unfold BlockInstance.nu
      rw [pow_succ]
      have hm := mul_le_mul_of_nonneg_right h.edges_le (pow_nonneg hR.le 5)
      nlinarith

/-- The initial scale is bounded below by R⁻⁷ and above by 1. -/
-- Sketch: The denominator is ≤10R(1+R)≤20R²≤R⁷ for R≥2,
-- and at least 10 because L≥1 and the cost is nonnegative.
theorem start_tau_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (h : DataBounds I f0 L ε δ R) :
    1 / R ^ 7 ≤ (startStage I f0 L).tau ∧ (startStage I f0 L).tau ≤ 1 := by
  have hR : 0 < R := by linarith [h.two_le]
  have hL := hcurv.1
  have hC := I.objective_nonneg (fun e => (hf0.1 e).1.le)
  let D := 10 * L * (1 + I.objective f0)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDle : D ≤ R ^ 7 := by
    calc
      D ≤ 10 * R * (1 + R) := by
        dsimp only [D]
        have h1 := mul_le_mul (show 10 * L ≤ 10 * R by linarith [h.curvature_le])
          (show 1 + I.objective f0 ≤ 1 + R by linarith [h.cost_le])
          (by linarith : 0 ≤ 1 + I.objective f0) (by positivity : 0 ≤ 10 * R)
        exact h1
      _ ≤ 20 * R ^ 2 := by nlinarith [h.two_le]
      _ ≤ R ^ 7 := by
        have hpow : (20 : ℝ) ≤ R ^ 5 := by
          have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h.two_le 5
          norm_num at hh
          linarith
        calc
          20 * R ^ 2 ≤ R ^ 5 * R ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = R ^ 7 := by ring
  have hD1 : 1 ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) hC]
  change 1 / R ^ 7 ≤ 1 / D ∧ 1 / D ≤ 1
  exact ⟨one_div_le_one_div_of_le hD hDle, div_le_self (by norm_num) hD1⟩

end BlockFlow.Ipm.Driver
