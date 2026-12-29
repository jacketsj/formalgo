import BlockFlow.Applications.Scaling.Piecewise.Line
import BlockFlow.Applications.Scaling.Piecewise.ScalarBound
import BlockFlow.Applications.Scaling.Piecewise.Branches

/-! # Curvature of exact tangent clipping

The normalized powered cost and the base have finitely many
exceptional points on each positive segment. Two additional
breakpoints suffice for the clipping branches. The original
curvature constant remains valid on every resulting piece.
-/
namespace BlockFlow.Applications.Scaling.Piecewise

open Gen.Curvature Set Filter
open scoped Topology

variable {J : ℕ}

-- Sketch: Outside the combined exceptional set, the cost locally
-- equals either the normalized power or its linear continuation.
-- The upper continuation has curvature controlled by the second
-- derivative of the power via power_acceleration.
theorem cost_curvature {F : (Fin J → ℝ) → ℝ} {L r : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hr : 0 < r)
    (hn : ∀ x ∈ Nonneg J, 0 ≤ F x)
    (hv : ConvexOn ℝ (Nonneg J) F)
    (hc : ContDiffOn ℝ 1 F posOrthant)
    (hreg : Gen.Piecewise.LineRegular F)
    (hpow : CurvatureBound L (fun x => F x ^ p)) :
    CurvatureBound L (cost F p r) := by
  refine ⟨hpow.1, cost_c1 p r hc,
    fun x hx => cost_nonneg p hr hn (positive_subset_nonneg hx),
    (cost_convex p hr hn hv).subset positive_subset_nonneg posOrthant_convex, ?_⟩
  classical
  intro x h a b hseg
  let u : ℝ → ℝ := fun s => normalized F r (x + s • h)
  let g : ℝ → ℝ := fun s => clipped p (u s)
  obtain ⟨badF,hbadF⟩ := hreg x h a b hseg
  obtain ⟨badP,hbadP⟩ := hpow.2.2.2.2 x h a b hseg
  obtain ⟨badB,hbadB⟩ := branch_pieces (line_continuous r hc x h hseg)
    (line_convex hr hv x h hseg)
  refine ⟨badF ∪ badP ∪ badB, fun t ht htb => ?_⟩
  simp only [Finset.mem_union, not_or] at htb
  have hu : ContDiffAt ℝ 2 u t := (hbadF t ht htb.1.1).div_const r
  have hP := hbadP t ht htb.1.2
  have hpbound (k : ℝ) (hk : 0 < k) (hd : ∀ j, |h j| ≤ k * (x + t • h) j) :
      iteratedDeriv 2 (fun s => u s ^ p) t ≤ (k * L) ^ 2 * (u t) ^ p := by
    have he : (fun s => u s ^ p) = (fun s => F (x + s • h) ^ p / r ^ p) :=
      funext fun _ => div_pow _ _ _
    rw [he, iteratedDeriv_div_const]
    change _ ≤ (k * L) ^ 2 * (F (x + t • h) / r) ^ p
    rw [div_pow]
    exact (div_le_div_of_nonneg_right (hP.2 k hk hd) (pow_nonneg hr.le p)).trans_eq (by ring)
  rcases hbadB t ht htb.2 with hlo | hhi
  · have he : g =ᶠ[𝓝 t] (fun s => u s ^ p) := by
      filter_upwards [hlo] with z hz
      exact if_pos hz
    have hg : ContDiffAt ℝ 2 g t := (hu.pow p).congr_of_eventuallyEq he
    refine ⟨hg, ?_⟩
    intro k hk hd
    change iteratedDeriv 2 g t ≤ (k * L) ^ 2 * g t
    rw [he.iteratedDeriv_eq 2, he.eq_of_nhds]
    exact hpbound k hk hd
  · have he : g =ᶠ[𝓝 t] (fun s => 1 + (p : ℝ) * (u s - 1)) := by
      filter_upwards [hhi] with z hz
      exact if_neg (not_le_of_gt hz)
    have hgu : ContDiffAt ℝ 2 (fun s => 1 + (p : ℝ) * (u s - 1)) t := by fun_prop
    refine ⟨hgu.congr_of_eventuallyEq he, ?_⟩
    intro k hk hd
    have ht1 : 1 < u t := hhi.self_of_nhds
    have hb := hpbound k hk hd
    rw [power_second u t hu p] at hb
    have ha := power_acceleration hp (zero_lt_one.trans ht1) hb
    change iteratedDeriv 2 g t ≤ (k * L) ^ 2 * g t
    rw [he.iteratedDeriv_eq 2, upper_second, he.eq_of_nhds]
    exact ha.trans (mul_le_mul_of_nonneg_left (upper_value_ge hp ht1.le) (sq_nonneg _))

end BlockFlow.Applications.Scaling.Piecewise
