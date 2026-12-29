import BlockFlow.Algo.SolvePlan
import BlockFlow.Algo.AttemptBudget
import BlockFlow.Algo.ScalarRegion
import BlockFlow.Rbcd.RowSupport

/-!
# L5: explicit solver settings for sparse scalar barriers

Paper §5.2, stopping and size of local solutions. Choose the gap from
the local radius, then the step count, and finally the sampling precision
and bisection depth. All quantities are determined before the trial starts.
Neither the solution nor the exact response is an input to the plan.
-/

namespace BlockFlow.Algo

open Engine Engine.Independent BlockFlow.Rbcd BlockFlow.Impl Finset
open BlockFlow.Rbcd.Budget

variable {S : SaddleSystem}

/-- The mathematical choice of loop limits for a scalar saddle system.
Each row touches at most L prices. -/
noncomputable def scalarPlan (a : ScalarData S) (U : ℝ) (L : ℕ) (η Bmin Bmax : ℝ) :
    SolvePlan :=
  let Y := a.priceBound (cutoff U)
  let ζ := accuracy Y (a.radius U L Bmin Bmax) η (a.lipschitz U L Bmin Bmax) L
  let K := steps U L S.mu ζ
  let ε := localError ζ K (SaddleSystem.lam Y L)
  { η := η
    B' := rate U L
    Bcut := cutoff U
    bits := drawBits U ζ S.p S.q L K
    nUp := ScalarData.upCap (cutoff U)
    nDown := ScalarData.downCap (cutoff U) U (rate U L) Bmin Bmax
    nBis := a.bisCap (cutoff U) U (rate U L) Bmin Bmax ε
    K := K }

-- Sketch: The row bound and singleton representation simultaneously
-- control the rate and the number of entries in the second draw.
-- Apply scalar response control at the derived accuracy and invoke
-- solve_budget on the actual dyadic alphabet.
theorem scalarPlan_failure (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    {resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {U η Bmin Bmax : ℝ} {L : ℕ} (hu : Initial S rs vs U) (hs : S.RowSupport L)
    (hη : 0 < η) (hb : a.Bounds Bmin Bmax) (t : ℕ) :
    let p := scalarPlan a U L η Bmin Bmax
    (Law.uniform p.Trial).probability t (fun gs => p.result S d gs = none) ≤
      (1 / 4 : ℚ) ^ t := by
  let Y := a.priceBound (cutoff U)
  let ζ := accuracy Y (a.radius U L Bmin Bmax) η (a.lipschitz U L Bmin Bmax) L
  let K := steps U L S.mu ζ
  let ε := localError ζ K (SaddleSystem.lam Y L)
  let D : ℕ := 2 ^ drawBits U ζ S.p S.q L K
  have hs0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hY : 0 ≤ Y := (a.responseBound_nonneg _).trans (a.responseBound_le_priceBound _)
  have hζ : 0 < ζ := accuracy_pos hY (a.radius_pos hu.one_le hs0 hb)
    hη (a.lipschitz_nonneg hb) hs0
  have hε : 0 < ε := localError_pos hζ (by unfold SaddleSystem.lam; positivity) K
  have hrate : 0 ≤ rate U L := zero_le_one.trans (rate_ge_one hu.one_le hs0)
  have hk : ∀ i, (S.blockDim i : ℝ) ≤ 1 := by
    intro i
    simp [SaddleSystem.blockDim, rep_blk_filter_eq_singleton S d hd i]
  have hr := attemptRegion_of_scalar a d hd hsol hu hs.mass hs0 hb hrate hε
    (fun r v _ h => hu.blockRate_le hs.mass hs0 hk r v h) resp hresp
  have b : TrialBudget S U L Y (a.radius U L Bmin Bmax) (a.lipschitz U L Bmin Bmax)
      η ζ ε L D K := ⟨hη, hζ, le_rfl, hε.le, le_rfl, le_rfl, le_rfl⟩
  exact solve_budget hd hsol hresp hu hs.mass hs0
    (fun i => hs.block i (rep_blk_filter_eq_singleton S d hd i)) hr b t

-- Sketch: Transfer the rational estimate to the PMF of complete trial tapes.
theorem scalarPlan_almost (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    {resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ}
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i))
    {U η Bmin Bmax : ℝ} {L : ℕ} (hu : Initial S rs vs U) (hs : S.RowSupport L)
    (hη : 0 < η) (hb : a.Bounds Bmin Bmax) (t : ℕ) :
    let p := scalarPlan a U L η Bmin Bmax
    Almost (p.tape t) (fun gs => ∃ z, p.result S d gs = some z ∧ Passes S η z)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) :=
  (scalarPlan a U L η Bmin Bmax).almost_of_failure S d t
    (scalarPlan_failure a hd hsol hresp hu hs hη hb t)

end BlockFlow.Algo
