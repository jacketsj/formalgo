import BlockFlow.Applications.Scaling.SmoothClip.Splice

/-! # Exact tangent clipping at one

The original section 7 clipped power has matching values and
first derivatives at one. Its derivative is nonnegative and
nondecreasing on the nonnegative half-line. The generic splice
calculus provides its C¹ regularity.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open SmoothClip

noncomputable def slope (p : ℕ) : ℝ → ℝ :=
  splice (fun t => (p : ℝ)*t^(p-1)) (fun _ => (p : ℝ))

theorem hasDerivAt_clipped (p : ℕ) (t : ℝ) :
    HasDerivAt (clipped p) (slope p t) t := by
  have hr (x : ℝ) : HasDerivAt (fun t => 1+(p : ℝ)*(t-1)) (p : ℝ) x := by
    simpa using (((hasDerivAt_id' x).sub_const 1).const_mul (p : ℝ)).const_add 1
  exact hasDerivAt_splice (hasDerivAt_pow p) hr (by simp) (by simp) t

theorem deriv_clipped (p : ℕ) : deriv (clipped p) = slope p :=
  funext fun t => (hasDerivAt_clipped p t).deriv

theorem contDiff_clipped (p : ℕ) : ContDiff ℝ 1 (clipped p) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (hasDerivAt_clipped p t).differentiableAt,?_⟩
  rw [deriv_clipped]
  exact continuous_splice (by fun_prop) continuous_const (by simp)

theorem slope_nonneg (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ slope p t := by
  unfold slope splice
  split <;> positivity

-- Sketch: Below one the power's slope is nondecreasing.
-- Above one it is constant and equals the value of the lower
-- slope at the junction.
theorem slope_monotone (p : ℕ) : MonotoneOn (slope p) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold slope splice
  by_cases hy' : y ≤ 1
  · rw [if_pos (hxy.trans hy'),if_pos hy']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (by positivity)
  · rw [if_neg hy']
    split_ifs with hx'
    · simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx' (n := p-1))
        (show (0 : ℝ) ≤ p by positivity)
    · exact le_rfl

theorem monotone_clipped (p : ℕ) : MonotoneOn (clipped p) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (contDiff_clipped p).continuous.continuousOn
    (fun t _ => (hasDerivAt_clipped p t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [deriv_clipped]
  exact slope_nonneg p (interior_subset ht)

theorem convex_clipped (p : ℕ) : ConvexOn ℝ (Set.Ici 0) (clipped p) := by
  have hm : MonotoneOn (deriv (clipped p)) (interior (Set.Ici 0)) := by
    rw [deriv_clipped]
    exact (slope_monotone p).mono interior_subset
  exact hm.convexOn_of_deriv (convex_Ici _) (contDiff_clipped p).continuous.continuousOn
    (fun t _ => (hasDerivAt_clipped p t).differentiableAt.differentiableWithinAt)

end BlockFlow.Applications.Scaling.Piecewise
