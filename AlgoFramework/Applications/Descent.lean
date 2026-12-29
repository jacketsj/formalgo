import Applications.Feasibility
import Engine.Decision

open MeasureTheory EllipsoidCuts FeasibilityTrial Engine.Progress Engine.IterationDriver

namespace Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E}

/-- A normalized cut that retains the feasible part of the current region. -/
def Transition (m : ℕ) (K : Set E) (a b : Chart E) : Prop :=
  ∃ e : E, ‖e‖ = 1 ∧ K ∩ region a.point ⊆ retained a.point e ∧ b = update m a e

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The determinant of the chart axis contracts at each retained central cut.
The inner ball supplies the positive floor. -/
noncomputable def certificate (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℕ} (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    {r : ℝ} (hr : 0 < r) {z : E} (innerBall : Metric.closedBall z r ⊆ K) :
    LogDescent (Transition (p + 1) K) (fun _ => False) where
  invariant a := K ⊆ region a.point
  potential a := |LinearMap.det a.axis|
  floor := r ^ Module.finrank ℝ E
  ratio := axisRatio (p + 1)
  rate := 1 / (2 * (((p + 1 : ℕ) : ℝ) + 1))
  floor_pos := pow_pos hr _
  ratio_pos := axisRatio_pos _ (by omega)
  rate_pos := by positivity
  log_ratio := by
    simpa only [neg_div] using log_axisRatio (p + 1) (by omega)
  floor_le a ha := det_ge_of_innerBall μ a.axis hr (innerBall.trans ha)
  progress := by
    intro a b ha _ hab
    obtain ⟨e, he, hretained, rfl⟩ := hab
    constructor
    · intro x hx
      obtain ⟨u, hu, eq⟩ := cut_contains (p + 1) (by omega) a.point he (hretained ⟨hx, ha hx⟩)
      exact ⟨u, hu, (update_point _ _ _ _).trans eq⟩
    · change |LinearMap.det (a.axis.comp (cutLinear (p + 1) e))| ≤ _
      rw [LinearMap.det_comp, abs_mul, det_cutLinear he hdim,
        abs_of_pos (axisRatio_pos _ (by omega))]

noncomputable def decideCut (m : ℕ) (oracle : Oracle K) :
    Engine.Decision.Oracle (Transition m K) (fun a => a.center ∈ K) :=
  fun a => match oracle a with
  | .inl e => .inl ⟨update m a e.val, e.val, e.property.1, e.property.2, rfl⟩
  | .inr accepted => .inr accepted

theorem run_feasible (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℕ} (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    (oracle : Oracle K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {z : E} (innerBall : Metric.closedBall z r ⊆ K) (outer : K ⊆ Metric.closedBall 0 R) :
    let cert := certificate μ hdim hp hr innerBall
    (Engine.Decision.run (decideCut (p + 1) oracle)
      (Engine.Decision.budget cert (initial R)) (initial R)).center ∈ K :=
  (Engine.Decision.run_budget_correct (decideCut (p + 1) oracle)
    (certificate μ hdim hp hr innerBall) (initial_contains hR outer)).1


/-- Instantiate the generic certificate with the finite inequality oracle. -/
theorem inequalities (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ℕ} (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    (cs : List (E × ℝ)) (fallback : E) (hf : ‖fallback‖ = 1)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {z : E} (innerBall : Metric.closedBall z r ⊆ satisfies cs)
    (outer : satisfies cs ⊆ Metric.closedBall 0 R) :
    let cert := certificate μ hdim hp hr innerBall
    (Engine.Decision.run (decideCut (p + 1) (listOracle cs fallback hf))
      (Engine.Decision.budget cert (initial R)) (initial R)).center ∈ satisfies cs :=
  run_feasible μ hdim hp (listOracle cs fallback hf) hr hR innerBall outer

end Descent
