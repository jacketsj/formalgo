import Bench.Volume
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace
open MeasureTheory EllipsoidCuts

namespace FeasibilityTrial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Chart (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  center : E
  axis : E →ₗ[ℝ] E

def Chart.point (a : Chart E) (u : E) : E := a.center + a.axis u

/-- The oracle either accepts the center or returns a normalized central cut
in the current chart's coordinates. -/
abbrev Oracle (K : Set E) :=
  (a : Chart E) → {e : E // ‖e‖ = 1 ∧ K ∩ region a.point ⊆ retained a.point e} ⊕ PLift (a.center ∈ K)

noncomputable def update (m : ℕ) (a : Chart E) (e : E) : Chart E :=
  ⟨a.center + a.axis (-(1 / ((m : ℝ) + 1)) • e), a.axis.comp (cutLinear m e)⟩

theorem update_point (m : ℕ) (a : Chart E) (e u : E) :
    (update m a e).point u = a.point (cutMap m e u) := by
  simp [Chart.point, update, cutMap_eq_shift_add_linear, map_add, add_assoc]

noncomputable def initial (R : ℝ) : Chart E := ⟨0, R • LinearMap.id⟩

/-- Accepted states are absorbing, so the last center can be checked directly. -/
noncomputable def step (m : ℕ) {K : Set E} (oracle : Oracle K) (a : Chart E) : Chart E :=
  match oracle a with
  | .inl e => update m a e.val
  | .inr _ => a

private theorem step_cut (m : ℕ) {K : Set E} (oracle : Oracle K) (a : Chart E)
    {e} (h : oracle a = .inl e) : step m oracle a = update m a e.val := by
  unfold step
  rw [h]

noncomputable def run (m : ℕ) {K : Set E} (oracle : Oracle K) (R : ℝ) : ℕ → Chart E
  | 0 => initial R
  | k + 1 => step m oracle (run m oracle R k)

theorem initial_contains {K : Set E} {R : ℝ} (hR : 0 < R)
    (outer : K ⊆ Metric.closedBall 0 R) : K ⊆ region (initial R : Chart E).point := by
  intro x hx
  have hn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using outer hx
  refine ⟨R⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hR).mpr (by simpa using hn)
  · simp [initial, Chart.point, smul_smul, hR.ne']

theorem run_contains (m : ℕ) (hm : 2 ≤ m) {K : Set E} (oracle : Oracle K)
    {R : ℝ} (hR : 0 < R) (outer : K ⊆ Metric.closedBall 0 R) (k : ℕ) :
    K ⊆ region (run m oracle R k).point := by
  induction k with
  | zero => exact initial_contains hR outer
  | succ k ih =>
    unfold run step
    split
    · rename_i cut he
      intro x hx
      obtain ⟨u, hu, eq⟩ := cut_contains m hm _ cut.property.1 (cut.property.2 ⟨hx, ih hx⟩)
      exact ⟨u, hu, (update_point m _ _ _).trans eq⟩
    · exact ih

private theorem accepted_stays (m : ℕ) {K : Set E} (oracle : Oracle K)
    (R : ℝ) {k i : ℕ} (hi : i ≤ k)
    (accepted : ∃ h : PLift ((run m oracle R i).center ∈ K), oracle (run m oracle R i) = .inr h) :
    run m oracle R k = run m oracle R i := by
  obtain ⟨h, he⟩ := accepted
  induction k, hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [run, ih]
    simp [step, he]

/-- With enough iterations the final chart center is feasible. The exact-real
oracle and radii promises are the only algorithm inputs besides the budget. -/
theorem run_feasible [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p k : ℕ}
    (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    {K : Set E} (oracle : Oracle K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {z : E} (innerBall : Metric.closedBall z r ⊆ K) (outer : K ⊆ Metric.closedBall 0 R)
    (budget : 2 * (((p+1 : ℕ) : ℝ) + 1) * ((p+1 : ℕ) : ℝ) *
      (Real.log R - Real.log r) < (k : ℝ)) :
    (run (p+1) oracle R k).center ∈ K := by
  by_contra hfail
  let states := run (p+1) oracle R
  have hm : 2 ≤ p+1 := by omega
  have cut (i : ℕ) (hi : i < k) :
      ∃ e : {e : E // ‖e‖ = 1 ∧ K ∩ region (states i).point ⊆ retained (states i).point e},
        oracle (states i) = .inl e := by
    cases h : oracle (states i) with
    | inl e => exact ⟨e, rfl⟩
    | inr he =>
      exact (hfail ((accepted_stays (p+1) oracle R hi.le ⟨he, h⟩).symm ▸ he.down)).elim
  obtain ⟨e0, _⟩ := cut 0 (by
    by_contra! h
    have hk : k = 0 := by omega
    have hdist : r ≤ R := by
      have h := det_ge_of_innerBall μ (initial R : Chart E).axis hr
        (innerBall.trans (initial_contains hR outer))
      have hd : |LinearMap.det (initial R : Chart E).axis| = R ^ (p+1) := by
        simp [initial, LinearMap.det_smul, hdim, abs_of_pos (pow_pos hR _)]
      rw [hdim, hd] at h
      exact le_of_pow_le_pow_left₀ (by omega) hR.le h
    have hlog := Real.log_le_log hr hdist
    have hp' : 0 ≤ 2 * (((p+1 : ℕ) : ℝ) + 1) * ((p+1 : ℕ) : ℝ) := by positivity
    have := mul_nonneg hp' (sub_nonneg.mpr hlog)
    exact (not_lt_of_ge this) (by simpa only [hk, Nat.cast_zero] using budget))
  classical
  let normal (i : ℕ) : E := if hi : i < k then (Classical.choose (cut i hi)).val else e0.val
  let axis : ℕ → E →ₗ[ℝ] E := fun i => if i ≤ k then (states i).axis else
    ((states k).axis).comp ((cutLinear (p+1) e0.val) ^ (i-k))
  have hnormal (i) : ‖normal i‖ = 1 := by
    unfold normal
    split
    · exact (Classical.choose (cut i ‹i < k›)).property.1
    · exact e0.property.1
  have hupdate (i) : axis (i+1) = (axis i).comp (cutLinear (p+1) (normal i)) := by
    by_cases hi : i < k
    · have h := Classical.choose_spec (cut i hi)
      simp only [axis, normal, hi, hi.le, Nat.succ_le_of_lt hi, if_true, dif_pos]
      change (step (p+1) oracle (states i)).axis = _
      exact congrArg Chart.axis (step_cut (p+1) oracle (states i) h)
    · have hki : k ≤ i := by omega
      have hnki : ¬ i + 1 ≤ k := by omega
      by_cases eq : i = k
      · subst i
        simp [axis, normal, hnki]
      · have hnik : ¬ i ≤ k := by omega
        have diff : i+1-k = i-k+1 := by omega
        simp [axis, normal, hi, hnik, hnki, diff, pow_succ,
          LinearMap.comp_assoc]
        rfl
  have result := iteration_bound_innerBall μ (k := k) (z := z) hdim hp hr hR axis normal hnormal hupdate
    (by simp [axis, states, run, initial])
    (c := (states k).center) (by simpa only [axis, le_refl, if_true, Chart.point] using
      (show Metric.closedBall z r ⊆ region (fun u => (states k).center + (states k).axis u) from
        innerBall.trans (run_contains (p+1) hm oracle hR outer k)))
  exact (not_lt_of_ge result) budget


/-- Each pair represents the inequality ⟪x, normal⟫ ≤ bound. -/
def satisfies (cs : List (E × ℝ)) : Set E :=
  {x | ∀ a ∈ cs, ⟪x, a.1⟫_ℝ ≤ a.2}

private noncomputable def scan (x : E) :
    (cs : List (E × ℝ)) →
      {a : E × ℝ // a ∈ cs ∧ a.2 < ⟪x, a.1⟫_ℝ} ⊕ PLift (x ∈ satisfies cs)
  | [] => .inr ⟨by simp [satisfies]⟩
  | a :: cs =>
    if h : ⟪x, a.1⟫_ℝ ≤ a.2 then
      match scan x cs with
      | .inl b => .inl ⟨b.val, List.mem_cons_of_mem _ b.property.1, b.property.2⟩
      | .inr good => .inr ⟨by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact h
          · exact good.down b hb⟩
    else .inl ⟨a, by simp, lt_of_not_ge h⟩

/-- Transform a violated row into normalized chart coordinates. If its
transformed normal vanishes, the chart contains no feasible point. -/
noncomputable def listOracle [FiniteDimensional ℝ E] (cs : List (E × ℝ))
    (fallback : E) (hf : ‖fallback‖ = 1) : Oracle (satisfies cs) := by
  intro a
  rcases scan a.center cs with row | good
  · let w := a.axis.adjoint row.val.1
    have negative (u : E) (hu : a.point u ∈ satisfies cs) : ⟪u, w⟫_ℝ < 0 := by
      have h := hu row.val row.property.1
      change ⟪a.center + a.axis u, row.val.1⟫_ℝ ≤ row.val.2 at h
      rw [inner_add_left] at h
      have hv := row.property.2
      dsimp [w]
      rw [LinearMap.adjoint_inner_right]
      linarith
    by_cases hw : w = 0
    · refine .inl ⟨fallback, hf, ?_⟩
      rintro x ⟨hx, u, _, rfl⟩
      have h := negative u hx
      simp [hw] at h
    · let e := ‖w‖⁻¹ • w
      have wn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have en : ‖e‖ = 1 := by
        simp [e, norm_smul, wn.ne']
      refine .inl ⟨e, en, ?_⟩
      rintro x ⟨hx, u, hu, rfl⟩
      refine ⟨u, hu, ?_, rfl⟩
      have hn := negative u hx
      simpa [e, inner_smul_right] using (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr wn).le hn.le)
  · exact .inr good

theorem list_feasible [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p k : ℕ}
    (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    (cs : List (E × ℝ)) (fallback : E) (hf : ‖fallback‖ = 1)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {z : E} (innerBall : Metric.closedBall z r ⊆ satisfies cs)
    (outer : satisfies cs ⊆ Metric.closedBall 0 R)
    (budget : 2 * (((p+1 : ℕ) : ℝ) + 1) * ((p+1 : ℕ) : ℝ) *
      (Real.log R - Real.log r) < (k : ℝ)) :
    (run (p+1) (listOracle cs fallback hf) R k).center ∈ satisfies cs :=
  run_feasible μ hdim hp (listOracle cs fallback hf) hr hR innerBall outer budget

end FeasibilityTrial
