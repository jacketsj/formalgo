import BlockFlow.Applications.Scaling.SmoothClip.Splice

/-! # Twice continuous differentiability of quadratic clipping

The first and second derivative formulas agree on both sides of
one, including the degenerate exponent cases. On the nonnegative
half-line they are both nonnegative, giving convexity and monotonicity.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

noncomputable def first (p : ℕ) : ℝ → ℝ :=
  splice (fun t => (p : ℝ)*t^(p-1)) (fun t => (p : ℝ)+coef p*(t-1))

noncomputable def second (p : ℕ) : ℝ → ℝ :=
  splice (fun t => coef p*t^(p-2)) (fun _ => coef p)

theorem hasDerivAt_top (p : ℕ) (t : ℝ) :
    HasDerivAt (top p) ((p : ℝ)+coef p*(t-1)) t := by
  have h := (hasDerivAt_id' t).sub_const 1
  have he := ((h.const_mul (p : ℝ)).const_add 1).add ((h.pow 2).const_mul (coef p / 2))
  have he' : HasDerivAt (top p)
      ((p : ℝ)*1 + coef p / 2 * ((2 : ℝ)*(t-1)^(2-1 : ℕ)*1)) t := he
  have hh : (p : ℝ)*1 + coef p / 2 * ((2 : ℝ)*(t-1)^(2-1 : ℕ)*1) =
      (p : ℝ)+coef p*(t-1) := by norm_num; ring
  exact hh ▸ he'

theorem hasDerivAt_clip (p : ℕ) (t : ℝ) :
    HasDerivAt (clip p) (first p t) t := by
  unfold clip first
  exact hasDerivAt_splice (hasDerivAt_pow p) (hasDerivAt_top p)
    (by simp [top]) (by simp) t

theorem hasDerivAt_first (p : ℕ) (t : ℝ) :
    HasDerivAt (first p) (second p t) t := by
  have hl (x : ℝ) : HasDerivAt (fun t => (p : ℝ)*t^(p-1)) (coef p*x^(p-2)) x := by
    simpa [coef,Nat.sub_sub,mul_assoc] using ((hasDerivAt_pow (p-1) x).const_mul (p : ℝ))
  have hr (x : ℝ) : HasDerivAt (fun t => (p : ℝ)+coef p*(t-1)) (coef p) x := by
    simpa using (((hasDerivAt_id' x).sub_const 1).const_mul (coef p)).const_add (p : ℝ)
  unfold first second
  exact hasDerivAt_splice hl hr (by simp) (by simp) t

theorem deriv_clip (p : ℕ) : deriv (clip p) = first p :=
  funext fun t => (hasDerivAt_clip p t).deriv

theorem deriv_first (p : ℕ) : deriv (first p) = second p :=
  funext fun t => (hasDerivAt_first p t).deriv

theorem continuous_second (p : ℕ) : Continuous (second p) := by
  unfold second
  exact continuous_splice (by fun_prop) continuous_const (by simp)

-- Sketch: The derivative of the first derivative is continuous,
-- because its two polynomial pieces match at one.
theorem contDiff_clip (p : ℕ) : ContDiff ℝ 2 (clip p) := by
  have h1 : ContDiff ℝ 1 (first p) := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hasDerivAt_first p t).differentiableAt,
      by rw [deriv_first]; exact continuous_second p⟩
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun t => (hasDerivAt_clip p t).differentiableAt,by norm_num,?_⟩
  rw [deriv_clip]
  exact h1

theorem first_nonneg (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ first p t := by
  unfold first splice
  split
  · positivity
  · exact add_nonneg (by positivity) (mul_nonneg (coef_nonneg p)
      (sub_nonneg.mpr (le_of_not_ge ‹¬t ≤ 1›)))

theorem second_nonneg (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ second p t := by
  unfold second splice
  split
  · exact mul_nonneg (coef_nonneg p) (pow_nonneg ht _)
  · exact coef_nonneg p

theorem monotone (p : ℕ) : MonotoneOn (clip p) (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (contDiff_clip p).continuous.continuousOn
    (fun t _ => (hasDerivAt_clip p t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [deriv_clip]
  exact first_nonneg p (interior_subset ht)

theorem convex (p : ℕ) : ConvexOn ℝ (Set.Ici 0) (clip p) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
    (fun t _ => (hasDerivAt_clip p t).differentiableAt.differentiableWithinAt)
  · rw [deriv_clip]
    exact fun t _ => (hasDerivAt_first p t).differentiableAt.differentiableWithinAt
  · intro t ht
    change 0 ≤ deriv (deriv (clip p)) t
    rw [deriv_clip,deriv_first]
    exact second_nonneg p ht

end BlockFlow.Applications.Scaling.SmoothClip
