import BlockFlow.Rbcd.Scalar.Existence
import BlockFlow.Impl.Finite.KernelSolver
import BlockFlow.Ipm.Driver.TrialCaps

/-!
# Selecting an actual finite program from the scalar schedule

Use the scalar plan's draw width and iteration count on the minimum
block grid. The stopping and local error tolerances are derived in
the proof. They are not additional parameters of the executed loop.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Algo BlockFlow.Ipm.Driver BlockFlow.Ipm

variable {S : SaddleSystem}

noncomputable def scalarProgram (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R U m : ℝ) (s k : ℕ) (p : RefineParameters) :
    AttemptSpec S (2 ^ (scalarPlan a U s p.eta (1 / (p.alpha * p.h))
      ((m + 1) / (p.alpha * p.h))).bits) :=
  let plan := scalarPlan a U s p.eta (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h))
  ⟨a, d, R, k, 106 * k + 3286, blockGridMin R k, s, U,
    1 / (p.alpha * p.h), (m + 1) / (p.alpha * p.h), p.eta, plan.K⟩

-- Sketch: Use the public size bounds to fund the actual local error.
-- Both coordinates of each sampled pair use the scalar schedule's
-- dyadic alphabet. The sampling and iteration obligations then hold
-- by the defining equalities of drawBits and steps.
theorem scalarProgram_funded (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}
    (hd : d.Rep S) {R U m : ℝ} {s k : ℕ} {p : RefineParameters}
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    (hu : Initial S rs vs U) (hrow : S.RowSupport s) (hs1 : 1 ≤ s)
    (hb : a.Bounds (1 / (p.alpha * p.h)) ((m + 1) / (p.alpha * p.h)))
    (hR : 2 ≤ R) (hm : 0 ≤ m) (hmB : m ≤ dyadicScale R)
    (hUB : U ≤ dyadicScale R ^ (k + 20)) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hp : ParameterSizes p (dyadicScale R) k) (hh : a.h = p.h) (hmu : S.mu = p.mu) :
    ∃ ε ζ, (scalarProgram a d R U m s k p).Funded rs vs ε ζ := by
  let B := dyadicScale R
  let lo := 1 / (p.alpha * p.h)
  let hi := (m + 1) / (p.alpha * p.h)
  let Y := a.priceBound (cutoff U)
  let ζ := scalarGapTolerance a U s p.eta lo hi
  let K := steps U s S.mu ζ
  let ε := localError ζ K (SaddleSystem.lam Y s)
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have ha0 : 0 < p.alpha := zero_lt_one.trans_le hp.alpha_lower
  have hh0 : 0 < p.h := lt_of_lt_of_le (by positivity) hp.h_lower
  have hcoef := scalar_coefficient_sizes hB hmB hp
  have hhi : 0 ≤ hi := by unfold hi; positivity
  have hlow : 1 / B ^ 85 ≤ a.h := hh.symm ▸ hp.h_lower
  have hhigh : a.h ≤ 15 := hh.symm ▸ hp.h_upper
  have hz : 1 / B ^ (23 * k + 1081) ≤ ζ :=
    scalar_gap_lower a hB hu.one_le hUB hu.dim (Nat.cast_nonneg s) hs
      hlow hhigh hcoef.1 hhi hcoef.2 hp.eta_lower
  have hK : (K : ℝ) ≤ B ^ (7 * k + 97) :=
    scalarPlan_K_power a hR hm hmB hu.one_le hUB hu.dim hs hp hh hmu
  have hY := scalar_priceBound_power a hB hu.one_le hUB hu.dim hlow
  have hY0 : 0 ≤ Y := (a.responseBound_nonneg _).trans (a.responseBound_le_priceBound _)
  have he : 1 / B ^ (33 * k + 1366) ≤ ε :=
    localError_lower hB hz hK hY0 hY (Nat.cast_nonneg s) hs
  have hη : 0 < p.eta := lt_of_lt_of_le (by positivity) hp.eta_lower
  have hζ : 0 < ζ := lt_of_lt_of_le (by positivity) hz
  have hε : 0 ≤ ε := le_trans (by positivity) he
  refine ⟨ε, ζ, ?_, hsol, hu, he, ?_, a.exists_response_fn hd⟩
  · exact ⟨hd, hR, hu.one_le, hu.dim, hUB, hs, hrow.mass,
      fun i => hrow.block i (rep_blk_filter_eq_singleton S d hd i),
      by exact_mod_cast hs1, hlow, hhigh, hb, hcoef.1, hcoef.2, hp.eta_lower, le_rfl, le_rfl⟩
  · exact ⟨hη, hζ, le_rfl, hε, le_rfl, le_rfl, le_rfl⟩

end BlockFlow.Impl.Finite
