import BlockFlow.Ipm.Driver.InitialComparison
import BlockFlow.Ipm.Driver.InitialNorms
import BlockFlow.Ipm.SaddleExistence
import BlockFlow.Ipm.SaddleSupport
import BlockFlow.Rbcd.Budget.Initial

/-!
# L5: near-linear initial budget for the saddle solver

Paper §4 and §5.2. The center comparison has l1 movement at most
9m and 290m. The L4 initial_of_comparison theorem then bounds the
true solution and initial potential, while the previous norm lemmas
bound g and F(0). The resulting U is linear in the dimension and
m(ℓ+s), with s the row mass bound. Sparse cut overlap supplies s.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Rbcd BlockFlow.Rbcd.Budget Finset

variable {I : BlockInstance}

/-- A common near-linear budget for both the exact solution and the trial data. -/
def refinementU (I : BlockInstance) (nCuts : ℕ) (p : RefineParameters) (rowMass : ℝ) : ℝ :=
  refineDimension I nCuts + 1200 * I.m * p.ell + 9 * I.m * rowMass + 12 * I.m

/-- An exact solution of the trimmed saddle system exists and satisfies
the initial trial budget. The estimate uses an abstract row-mass bound. -/
-- Sketch: Existence from system_potential and P8a; get the comparison
-- from trimmed_comparison, bound the potential by psi0_le and the two
-- data norms by InitialNorms, then apply initial_of_comparison.
theorem trimmed_initial_budget {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    {rowMass : ℝ} (hb : 0 ≤ rowMass)
    (hrow : ∀ c, ∑ j, |(system s.X s.y s.st (costGrad I.totalCost) cuts hyp
      hs.stage.tau_pos.le).M c j| ≤ rowMass) :
    let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
    ∃ (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ),
      S.IsSolution rs vs ∧ Initial S rs vs (refinementU I cuts.length p rowMass) := by
  let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
  let U := refinementU I cuts.length p rowMass
  have hφ := system_potential s.X s.y s.st cuts hcurv hyp hs.stage.tau_pos.le hs.stage.c_nonneg
  obtain ⟨⟨rs, vs⟩, hsol, _⟩ := SaddleSystem.exists_unique_solution hφ
  obtain ⟨r0, v0, hr0, h0p, h0d, hBr, hBv⟩ :=
    trimmed_comparison hcurv hG hm hε0 hε1 hs cuts hq hcover hcuts p hp hyp
  have hg : ∑ j, |S.g j| ≤ 9 * I.m * rowMass :=
    (comparison_g_norm h0p hrow).trans (mul_le_mul_of_nonneg_right hBr hb)
  have hf : ∑ c, |S.F 0 c| ≤ 12 * I.m :=
    trimmed_Fzero_bound hcurv hm hε0 hε1 hq hs cuts p hp hyp
  have hψ : SaddleSystem.psi0 (9 * I.m) (290 * I.m) ≤ 600 * I.m * p.ell :=
    psi0_le (by positivity) (by positivity) (by linarith) hm (by linarith [hp.ell_lo]) hp.log_m
  have hdim : (S.N : ℝ) + S.p = refineDimension I cuts.length := rfl
  have hdim0 : 0 ≤ refineDimension I cuts.length := by unfold refineDimension; positivity
  have hell : 0 ≤ p.ell := by linarith [hp.ell_lo]
  have hU : 1 ≤ U := by
    unfold U refinementU
    have h1 : 0 ≤ 1200 * I.m * p.ell := by positivity
    have h2 : 0 ≤ 9 * I.m * rowMass := by positivity
    linarith
  have hsize : (S.N : ℝ) + S.p + 2 * SaddleSystem.psi0 (9 * I.m) (290 * I.m) ≤ U := by
    rw [hdim]
    unfold U refinementU
    have h1 : 0 ≤ 9 * I.m * rowMass := by positivity
    linarith only [hψ, h1, hm]
  have hgU : ∑ j, |S.g j| ≤ U := by
    unfold U refinementU
    have h1 : 0 ≤ 1200 * I.m * p.ell := by positivity
    linarith
  have hfU : ∑ c, |S.F 0 c| ≤ U := by
    unfold U refinementU
    have h1 : 0 ≤ 1200 * I.m * p.ell := by positivity
    have h2 : 0 ≤ 9 * I.m * rowMass := by positivity
    linarith
  exact ⟨rs, vs, hsol, initial_of_comparison hsol hr0 h0p h0d hBr hBv hU hsize hgU hfU⟩

/-- Sparse overlap of the cut oracle supplies the row-mass factor of U. -/
-- Sketch: The system's row support is at most 2·overlap+1,
-- hence its mass is at most that count. Apply trimmed_initial_budget.
theorem sparse_initial_budget {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q overlap)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu) :
    let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
    ∃ (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ),
      S.IsSolution rs vs ∧ Initial S rs vs (refinementU I cuts.length p (2 * overlap + 1)) := by
  have hrow := system_rowSupport s.y s.st hyp hs.stage.tau_pos.le hcuts.overlap
  exact trimmed_initial_budget hcurv hG hm hε0 hε1 hs cuts hq hcuts.cover hcuts.quality p hp hyp
    (by positivity) (fun c => by simpa using hrow.mass c)

end BlockFlow.Ipm.Driver
