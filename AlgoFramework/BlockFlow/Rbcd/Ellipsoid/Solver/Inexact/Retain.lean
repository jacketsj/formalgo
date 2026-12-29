import BlockFlow.Rbcd.Ellipsoid.Solver.Monotone

/-! # Stability of a central cut under relative error in its normal -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Inexact
open scoped RealInnerProductSpace
open Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Sketch: for z in the half ball, z + r/(2‖g‖) • g is in the
-- certified ball. Test the original cut there and use Cauchy–Schwarz
-- on the perturbation. Both z and x are in the starting ball.
theorem retain {c u x g v : E} {R r : ℝ} (hr : 0 < r) (hg : g ≠ 0)
    (hx : x ∈ closedBall c R) (hs : closedBall u r ⊆ closedBall c R)
    (hcut : closedBall u r ⊆ {z | ⟪g,z-x⟫ ≤ 0})
    (herr : 4*R*‖v-g‖ ≤ r*‖g‖) :
    closedBall u (r/2) ⊆ {z | ⟪v,z-x⟫ ≤ 0} := by
  intro z hz
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let a := r / (2 * ‖g‖)
  have ha : 0 ≤ a := div_nonneg hr.le (by positivity)
  have hstep : a * ‖g‖ = r/2 := by
    unfold a
    field_simp
  have hzdist : ‖z-u‖ ≤ r/2 := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hy : z + a • g ∈ closedBall u r := by
    rw [mem_closedBall,dist_eq_norm,show z + a • g - u = (z-u) + a • g by abel]
    have hb := norm_add_le (z-u) (a • g)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,hstep] at hb
    linarith
  have hmargin := hcut hy
  change ⟪g,z + a • g - x⟫ ≤ 0 at hmargin
  rw [show z + a • g - x = (z-x) + a • g by abel,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hmargin
  have hstep' : a * ‖g‖^2 = (r*‖g‖)/2 := by
    rw [pow_two,← mul_assoc,hstep]
    ring
  rw [hstep'] at hmargin
  have hzr : z ∈ closedBall u r := by
    rw [mem_closedBall,dist_eq_norm]
    linarith
  have hzc := hs hzr
  rw [mem_closedBall,dist_eq_norm] at hx hzc
  have hdist : ‖z-x‖ ≤ 2*R := by
    have hb := norm_sub_le_norm_sub_add_norm_sub z c x
    rw [norm_sub_rev c x] at hb
    linarith
  have hpert := real_inner_le_norm (v-g) (z-x)
  have hbound : ‖v-g‖ * ‖z-x‖ ≤ ‖v-g‖ * (2*R) :=
    mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
  have hdecomp : ⟪v,z-x⟫ = ⟪v-g,z-x⟫ + ⟪g,z-x⟫ := by
    rw [inner_sub_left]
    ring
  change ⟪v,z-x⟫ ≤ 0
  rw [hdecomp]
  nlinarith [hmargin,hpert,hbound,herr]

end BlockFlow.Rbcd.Ellipsoid.Solver.Inexact
