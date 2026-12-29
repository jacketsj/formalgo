import BlockFlow.Rbcd.Ellipsoid.Solver.Inexact.Retain

namespace BlockFlow.Rbcd.Ellipsoid.Solver

open scoped RealInnerProductSpace
open Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Approximate probes retain the same starting and domain checks.
An accepted gradient test certifies the original residual target ω,
while a rejected test retains the protected concentric half ball. -/
-- Sketch: The absolute plus relative error budget at p.tolerance
-- forces a rejected approximate test to have true gradient norm
-- above p.tolerance. The second budget upgrades that inequality to
-- the relative cut-normal error required by Inexact.retain. For
-- acceptance, the first budget gives relative error at most 1/2;
-- rearranging the norm triangle inequality bounds the true norm by
-- 3*p.tolerance = ω. The outside and domain cuts preserve the full
-- original ball and therefore its concentric half.
theorem MonotoneData.probe_valid_inexact {p : ProbeData E} (h : MonotoneData p)
    (approx : E → E) {ω a b : ℝ} (hω : p.tolerance = ω / 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*p.tolerance ≤ p.tolerance/2)
    (hretain : 4*p.radius*(a + b*p.tolerance) ≤ h.r*p.tolerance)
    (herr : ∀ z ∈ closedBall p.center p.radius, z ∈ h.D →
      ‖approx z - p.gradient z‖ ≤ a + b*‖p.gradient z‖)
    (x : E) :
    ProbeSpec h.u (h.r/2)
      (fun z => z∈closedBall p.center p.radius ∧ z∈h.D ∧ ‖p.gradient z‖≤ω)
      x ({ p with gradient := approx, tolerance := (3/2 : ℝ)*p.tolerance }.probe x) := by
  have hhalf : closedBall h.u (h.r/2) ⊆ closedBall h.u h.r :=
    closedBall_subset_closedBall (by linarith [h.r_pos])
  unfold ProbeData.probe
  dsimp only
  by_cases ho : p.radius < ‖x-p.center‖
  · rw [if_pos ho]
    refine ⟨?_,hhalf.trans (h.start_ball.trans (outside_ball_cut ho.le))⟩
    intro hn
    rw [hn,norm_zero] at ho
    exact (not_lt_of_ge h.hR.le) ho
  · rw [if_neg ho]
    have hx : x ∈ closedBall p.center p.radius := by
      rw [mem_closedBall,dist_eq_norm]
      exact le_of_not_gt ho
    have hdom := h.domain_cut x hx
    cases hd : p.domain x with
    | some normal =>
      rw [hd] at hdom
      exact ⟨hdom.1,hhalf.trans hdom.2⟩
    | none =>
      rw [hd] at hdom
      have ht := h.htol
      have hR := h.hR
      have he := herr x hx hdom
      have htrue : ‖p.gradient x‖ ≤ ‖approx x‖+‖approx x-p.gradient x‖ := by
        calc
          _ = ‖approx x-(approx x-p.gradient x)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      have happ : ‖approx x‖ ≤ ‖p.gradient x‖+‖approx x-p.gradient x‖ := by
        calc
          _ = ‖p.gradient x+(approx x-p.gradient x)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      by_cases htest : ‖approx x‖ ≤ (3/2 : ℝ)*p.tolerance
      · rw [if_pos htest]
        refine ⟨hx,hdom,?_⟩
        have hbhalf : b ≤ 1/2 := by
          apply (mul_le_mul_iff_right₀ ht).mp
          linarith
        have hnorm : ‖p.gradient x‖ ≤ 3*p.tolerance := by
          by_contra! hn
          have hm := mul_le_mul_of_nonneg_right hbhalf
            (sub_nonneg.mpr (show p.tolerance ≤ ‖p.gradient x‖ by linarith))
          nlinarith only [hsmall,he,htest,htrue,hm,hn]
        linarith only [hω,hnorm]
      · rw [if_neg htest]
        have hreject : p.tolerance < ‖p.gradient x‖ := by
          by_contra! hn
          have hm := mul_le_mul_of_nonneg_left hn hb
          linarith only [hsmall,he,happ,hm,hn,lt_of_not_ge htest]
        have hg : p.gradient x ≠ 0 := norm_pos_iff.mp (ht.trans hreject)
        have hrelative : 4*p.radius*‖approx x-p.gradient x‖ ≤ h.r*‖p.gradient x‖ := by
          have hrelative' : ‖approx x-p.gradient x‖ * p.tolerance ≤
              (a+b*p.tolerance)*‖p.gradient x‖ := by
            calc
              _ ≤ (a+b*‖p.gradient x‖)*p.tolerance := mul_le_mul_of_nonneg_right he ht.le
              _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hreject.le ha]
          have hh := mul_le_mul_of_nonneg_left hrelative' (by positivity : 0 ≤ 4*p.radius)
          have hk := mul_le_mul_of_nonneg_right hretain (norm_nonneg (p.gradient x))
          apply (mul_le_mul_iff_right₀ ht).mp
          nlinarith only [hh,hk]
        have hcut := monotone_cut p.gradient h.u x h.hK h.hμ h.stationary
          h.lipschitz (h.mono x hx hdom) hreject
        refine ⟨?_,Inexact.retain h.r_pos hg hx h.start_ball hcut hrelative⟩
        intro hn
        rw [hn,norm_zero] at htest
        exact htest (by positivity)

end BlockFlow.Rbcd.Ellipsoid.Solver
