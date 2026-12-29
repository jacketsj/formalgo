import BlockFlow.Rbcd.BlockSolver.Rounded

/-! # Dyadic precision for each rounded ellipsoid solve -/
namespace BlockFlow.Ipm.Nonlinear.Work

open Rbcd Ellipsoid Ellipsoid.Solver BlockSolver

-- Sketch: Bound the minimum separation by M⁻⁴. Halving and
-- multiplying by strong monotonicity divided by slope costs at
-- most a further factor of M⁵.
theorem retained_lower {S : SaddleSystem} {i : Fin S.q} {R ω ρ L M : ℝ}
    (hM : 2 ≤ M) (hd : (Fintype.card (Axis S i) : ℝ) ≤ M)
    (hr : 0 ≤ R) (hR : R ≤ M) (he : 1 / M ≤ ω) (hp : 1 / M ≤ ρ)
    (hl : 0 ≤ L) (hL : L ≤ M) :
    1 / M^10 ≤ retained S i R ω ρ L := by
  have h0 : 0 < M := by linarith
  have h1 : 1 ≤ M := by linarith
  have hm : 1+R ≤ M^2 := by nlinarith
  have hk := slope_pos S i hl
  have hk' : slope S i L ≤ M^3 := by
    unfold BlockSolver.slope
    rw [show M^3 = M * M^2 by ring]
    exact mul_le_mul hd (by nlinarith) (by positivity) h0.le
  have hmin : 1 / M ≤ min 1 ρ := le_min ((div_le_iff₀ h0).mpr (by linarith)) hp
  have hs : 1 / M^4 ≤ separationDistance (min 1 ρ) (slope S i L) ω := by
    apply le_min
    · exact le_trans (one_div_le_one_div_of_le h0 (le_self_pow₀ h1 (by decide : 4 ≠ 0))) hmin
    · rw [show 1 / M^4 = (1/M) / M^3 by field_simp]
      exact div_le_div₀ ((by positivity : 0 ≤ 1/M).trans he) he hk hk'
  have hh : 1 / M^5 ≤ separationDistance (min 1 ρ) (slope S i L) ω / 2 := by
    rw [show 1 / M^5 = (1 / M^4) / M by field_simp]
    exact div_le_div₀ ((by positivity : 0 ≤ 1 / M^4).trans hs) hs (by norm_num) hM
  apply le_min
  · exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (by decide : 5 ≤ 10))).trans hh
  · rw [show 1 / M^10 = (1 / M^2 * (1 / M^5)) / M^3 by field_simp]
    have hl' := mul_le_mul (one_div_le_one_div_of_le (by positivity) hm) hh
      (by positivity) (by positivity)
    exact div_le_div₀ ((by positivity : 0 ≤ 1/M^2 * (1/M^5)).trans hl') hl' hk hk'

end BlockFlow.Ipm.Nonlinear.Work
