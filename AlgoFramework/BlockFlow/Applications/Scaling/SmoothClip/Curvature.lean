import BlockFlow.Applications.Scaling.SmoothClip.Line
import BlockFlow.Applications.Scaling.SmoothClip.ScalarBound

/-! # Curvature of the scaled quadratic-clipped composition

The ratio-preserving scalar estimate applies to the value,
velocity and acceleration of the normalized base along an
interior load line. Its original power has the given curvature
contract, and convexity supplies nonnegative acceleration.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip

open Gen.Curvature

variable {J : ℕ}

theorem power_second_formula (u : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u 0) (p : ℕ) :
    iteratedDeriv 2 (fun s => u s ^ p) 0 =
      (p : ℝ) * (u 0)^(p-1) * iteratedDeriv 2 u 0 +
        coef p * (u 0)^(p-2) * (deriv u 0)^2 := by
  have hf : ContDiffAt ℝ 2 (fun t : ℝ => t^p) (u 0) := by fun_prop
  simpa only [Function.comp_def,iteratedDeriv_pow,deriv_pow_field,
    Nat.cast_descFactorial_two,← coef_eq,add_comm] using iteratedDeriv_comp_two hf hu

theorem clip_second_formula (u : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u 0) (p : ℕ) :
    iteratedDeriv 2 (fun s => clip p (u s)) 0 =
      first p (u 0) * iteratedDeriv 2 u 0 + second p (u 0) * (deriv u 0)^2 := by
  have hf : ContDiffAt ℝ 2 (clip p) (u 0) := (contDiff_clip p).contDiffAt
  have he := iteratedDeriv_comp_two hf hu
  rw [iteratedDeriv_two_eq (clip p),deriv_clip,deriv_first] at he
  simpa only [Function.comp_def,add_comm] using he

-- Sketch: Divide the original power bound by r^p, apply the
-- ordinary second-derivative chain rule, and use the scalar
-- preservation inequality with the convex base's nonnegative
-- second derivative.
theorem cost_curvature {F : (Fin J → ℝ) → ℝ} {L r : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hr : 0 < r)
    (hn : ∀ x ∈ Nonneg J, 0 ≤ F x) (hconv : ConvexOn ℝ (Nonneg J) F)
    (hF : ContDiffOn ℝ 2 F (Nonneg J))
    (hpow : CurvatureBound L (fun x => F x ^ p)) :
    CurvatureBound L (cost F p r) := by
  apply CurvatureBound.of_smooth
  refine ⟨hpow.1,(cost_contDiff p r hF).mono positive_subset_nonneg,
    fun x hx => cost_nonneg p hr hn (positive_subset_nonneg hx),
    (cost_convex p hr hn hconv).subset positive_subset_nonneg posOrthant_convex,?_⟩
  intro x hx h hh
  let u : ℝ → ℝ := fun s => normalized F r (x+s•h)
  have hzero : x+(0 : ℝ)•h ∈ posOrthant := by simpa
  have hu : ContDiffAt ℝ 2 u 0 := line_smooth hF x h 0 hzero
  have ht : u 0 = F x/r := by simp [u,normalized]
  have ht0 : 0 ≤ u 0 := by rw [ht]; exact div_nonneg (hn x (positive_subset_nonneg hx)) hr.le
  have he : 0 ≤ iteratedDeriv 2 u 0 := line_second_nonneg hr hF hconv x h hx hh
  have hnormalized : iteratedDeriv 2 (fun s => u s ^ p) 0 ≤ L^2*(u 0)^p := by
    have hfun : (fun s => u s ^ p) = (fun s => F (x+s•h)^p / r^p) := by
      funext s
      exact div_pow _ _ _
    rw [hfun,iteratedDeriv_div_const,ht,div_pow]
    have hs : ContDiffAt ℝ 2 (fun s : ℝ => F (x+s•h)^p) 0 :=
      (contDiffAt_line F x h 0 ((hF.mono positive_subset_nonneg).contDiffAt
        (posOrthant_isOpen.mem_nhds hzero))).pow p
    exact (div_le_div_of_nonneg_right (hpow.smoothEq2 x hx h hh hs) (pow_nonneg hr.le p)).trans_eq
      (by ring)
  rw [power_second_formula u hu p] at hnormalized
  change iteratedDeriv 2 (fun s => clip p (u s)) 0 ≤ L^2 * clip p (F x/r)
  rw [← ht,clip_second_formula u hu p]
  exact preserve hp ht0 he hnormalized

end BlockFlow.Applications.Scaling.SmoothClip
