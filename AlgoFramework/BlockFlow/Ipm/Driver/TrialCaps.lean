import BlockFlow.Ipm.Driver.ScalarCapsSize

/-!
# L5: all actual scalar-plan caps

Paper §5.2. The data, gap and local error bounds supply logarithmic
bounds on the actual bit count and three local-search limits in
scalarPlan. The rough polynomial K bound is included to size
precision; TrialSize retains the sharper leading iteration bound.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Gen BlockFlow.Algo

/-- Uniform caps on the actual solver plan. -/
structure TrialCaps (plan : SolvePlan) (R : ℝ) (k : ℕ) : Prop where
  draw_bits : plan.bits ≤ (34 * k + 1272) * scaleBits R
  up : plan.nUp ≤ (k + 35) * scaleBits R
  down : plan.nDown ≤ (4 * k + 99) * scaleBits R
  bis : plan.nBis ≤ (43 * k + 1830) * scaleBits R
  iterations : (plan.K : ℝ) ≤ dyadicScale R ^ (7 * k + 97)

variable {S : SaddleSystem}

/-- The numerical bounds imply all the caps of the actual scalar
solver plan. -/
-- Sketch: Obtain the gap, K and Y bounds, then the local response
-- error bound. Apply the four count lemmas to their actual formulas.
theorem scalarPlan_caps (a : ScalarData S) {R U m : ℝ} {s k : ℕ} {p : RefineParameters}
    (hR : 2 ≤ R) (hm : 0 ≤ m) (hmB : m ≤ dyadicScale R)
    (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hdrawdim : (S.p : ℝ) + S.q ≤ U)
    (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hp : ParameterSizes p (dyadicScale R) k) (hh : a.h = p.h) (hmu : S.mu = p.mu) :
    TrialCaps (scalarPlan a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))) R k := by
  let B := dyadicScale R
  let Bmin := 1 / (p.alpha * p.h)
  let Bmax := (m + 1) / (p.alpha * p.h)
  let z := scalarGapTolerance a U s p.eta Bmin Bmax
  let K := steps U s S.mu z
  let Y := a.priceBound (cutoff U)
  let err := localError z K (SaddleSystem.lam Y s)
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have ha0 : 0 < p.alpha := by linarith [hp.alpha_lower]
  have hh0 : 0 < p.h := lt_of_lt_of_le (by positivity) hp.h_lower
  have hcoef := scalar_coefficient_sizes hB hmB hp
  have hbmax0 : 0 ≤ Bmax := by unfold Bmax; positivity
  have hz : 1 / B ^ (23 * k + 1081) ≤ z :=
    scalar_gap_lower a hB hU hUB hdim (Nat.cast_nonneg s) hs
      (hh.symm ▸ hp.h_lower) (hh.symm ▸ hp.h_upper) hcoef.1 hbmax0 hcoef.2 hp.eta_lower
  have hK : (K : ℝ) ≤ B ^ (7 * k + 97) := scalarPlan_K_power a hR hm hmB hU hUB hdim hs hp hh hmu
  have hY := scalar_priceBound_power a hB hU hUB hdim (hh.symm ▸ hp.h_lower)
  have hY0 : 0 ≤ Y :=
    (a.responseBound_nonneg _).trans (a.responseBound_le_priceBound _)
  have herr : 1 / B ^ (33 * k + 1366) ≤ err :=
    localError_lower hB hz hK hY0 hY (Nat.cast_nonneg s) hs
  refine ⟨?_, ?_, ?_, ?_, hK⟩
  · change drawBits U z S.p S.q s K ≤ _
    exact drawBits_le_scale hR hU hUB hdrawdim hs hz hK
  · exact scalar_upCap_log hR hU hUB
  · exact scalar_downCap_log hR hU hUB hs hcoef.1 hcoef.2
  · exact scalar_bisCap_log a hR hU hUB hdim hs
      (hh.symm ▸ hp.h_lower) (hh.symm ▸ hp.h_upper) hcoef.1 hbmax0 hcoef.2 herr

end BlockFlow.Ipm.Driver
