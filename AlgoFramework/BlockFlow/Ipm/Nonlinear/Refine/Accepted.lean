import BlockFlow.Ipm.Driver.RefineAccepted
import BlockFlow.Ipm.Transport
import BlockFlow.Ipm.Nonlinear.Refine.System
import BlockFlow.Ipm.Nonlinear.Refine.Budget

/-!
# Nonlinear saddle solve in an active IPM refinement

Paper §§4–5.2 and Lemma 2.2. Use the initial budget for the original
gradient, preserve load blocks, and apply the block retry law.
Every accepted result gives the IPM transition as in the deterministic
refinement lemma.
-/

namespace BlockFlow.Ipm.Nonlinear.Refine

open BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Algo BlockFlow.Spec Engine

variable {I : BlockInstance}

/-- The mathematical block response for the nonlinear saddle system. -/
noncomputable def systemResponse {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (cuts : List (Finset (Fin (I.n + I.m)))) {L h α mu : ℝ}
    (hcurv : CurvatureBound L I.totalCost)
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    (hc : ∀ i, 0 ≤ st.c i) :
    Response (systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ) :=
  exactResponse (system_potential_with X y st cuts eC eP eB hcurv hyp hτ hc)

-- Sketch: The response is a witness to the true block equation for costGrad.
theorem systemResponse_spec_with {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (cuts : List (Finset (Fin (I.n + I.m)))) {L h α mu : ℝ}
    (hcurv : CurvatureBound L I.totalCost)
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    (hc : ∀ i, 0 ≤ st.c i) :
    let S := systemWith X y st (costGrad I.totalCost) cuts eC eP eB hyp hτ
    ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i
      (systemResponse y st cuts hcurv hyp hτ hc r v i) :=
  exactResponse_spec (system_potential_with X y st cuts eC eP eB hcurv hyp hτ hc)

/-- `systemResponse_spec_with` in the arbitrary numbering. -/
theorem systemResponse_spec {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    (cuts : List (Finset (Fin (I.n + I.m)))) {L h α mu : ℝ}
    (hcurv : CurvatureBound L I.totalCost)
    (hyp : Hyp I X cuts (costGrad I.totalCost) h α mu) (hτ : 0 ≤ st.tau)
    (hc : ∀ i, 0 ≤ st.c i) :
    let S := system X y st (costGrad I.totalCost) cuts hyp hτ
    ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i
      (systemResponse y st cuts hcurv hyp hτ hc r v i) :=
  systemResponse_spec_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _)
    y st cuts hcurv hyp hτ hc

/-- The solver on a trimmed state, with explicit width and overlap bounds.
The local numerical contract is required for an exact solution satisfying
the initial budget and the chosen public settings. -/
-- Sketch: Use Initial for the full saddle system. Cut overlap supplies
-- row mass, block width supplies the total-rate and block support bounds.
theorem trimmed_solve_almost_with {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap k : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q overlap)
    (hk : BlockWidth I k)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (approx : Response (systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp hs.stage.tau_pos.le))
    {Y radius LF ζ err : ℝ} {D K : ℕ} [NeZero D]
    (b : TrialBudget (systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp hs.stage.tau_pos.le)
      (refinementU I cuts.length p (2 * overlap + 1)) (2 * overlap + 1) k
      Y radius LF p.eta ζ err (k * (2 * overlap + 1)) D K)
    (hregion :
      let S := systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp hs.stage.tau_pos.le
      let U := refinementU I cuts.length p (2 * overlap + 1)
      ∀ rs vs, S.IsSolution rs vs → Initial S rs vs U →
        Region S rs (systemResponse s.y s.st cuts hcurv hyp hs.stage.tau_pos.le hs.stage.c_nonneg)
          approx (cutoff U) Y err LF radius)
    (t : ℕ) :
    let S := systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp hs.stage.tau_pos.le
    let U := refinementU I cuts.length p (2 * overlap + 1)
    Almost (tape D K t) (fun gs =>
      ∃ z, result S approx p.eta (rate U ((2 * overlap + 1 : ℝ) * k)) (cutoff U) D K gs = some z ∧
        Passes S p.eta z) (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  obtain ⟨rs, vs, hsol, hu⟩ :=
    sparse_initial_budget_with hcurv hG hm hε0 hε1 hs cuts hq hcuts p hp hyp eC eP eB
  have hrow : (systemWith s.X s.y s.st (costGrad I.totalCost) cuts eC eP eB hyp
      hs.stage.tau_pos.le).RowSupport (2 * overlap + 1) := system_rowSupport_with hcuts.overlap
  have hresp := systemResponse_spec_with (eC := eC) (eP := eP) (eB := eB) s.y s.st cuts hcurv hyp hs.stage.tau_pos.le hs.stage.c_nonneg
  have hdim := system_blockDim_with (eC := eC) (eP := eP) (eB := eB) s.y s.st hyp hs.stage.tau_pos.le hk
  have hsup := system_block_support_with (eC := eC) (eP := eP) (eB := eB) s.y s.st hyp hs.stage.tau_pos.le hk hcuts.overlap
  exact solve_almost hsol hresp hu (fun c => by simpa using hrow.mass c)
    (by positivity) (fun i => by exact_mod_cast hdim i) (by positivity)
    hsup (hregion rs vs hsol hu) b t

/-- `trimmed_solve_almost_with` in the arbitrary numbering. -/
theorem trimmed_solve_almost {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap k : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q overlap)
    (hk : BlockWidth I k)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (approx : Response (system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le))
    {Y radius LF ζ err : ℝ} {D K : ℕ} [NeZero D]
    (b : TrialBudget (system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le)
      (refinementU I cuts.length p (2 * overlap + 1)) (2 * overlap + 1) k
      Y radius LF p.eta ζ err (k * (2 * overlap + 1)) D K)
    (hregion :
      let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
      let U := refinementU I cuts.length p (2 * overlap + 1)
      ∀ rs vs, S.IsSolution rs vs → Initial S rs vs U →
        Region S rs (systemResponse s.y s.st cuts hcurv hyp hs.stage.tau_pos.le hs.stage.c_nonneg)
          approx (cutoff U) Y err LF radius)
    (t : ℕ) :
    let S := system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le
    let U := refinementU I cuts.length p (2 * overlap + 1)
    Almost (tape D K t) (fun gs =>
      ∃ z, result S approx p.eta (rate U ((2 * overlap + 1 : ℝ) * k)) (cutoff U) D K gs = some z ∧
        Passes S p.eta z) (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) :=
  trimmed_solve_almost_with (eC := Fintype.equivFin _) (eP := Fintype.equivFin _) (eB := Fintype.equivFin _)
    hcurv hG hm hε0 hε1 hs cuts hq hcuts hk p hp hyp approx b hregion t

/-- The active driver's refinement is correct on a good nonlinear solver tape. -/
-- Sketch: Apply the trimmed solve theorem and transport the good-tape
-- postcondition through the native deterministic acceptance lemma.
theorem refine_almost {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ q : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap k : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q overlap)
    (hk : BlockWidth I k)
    (p : RefineParameters) (hp : p.Valid I.m (trimState s lam).Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I (trimState s lam).X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (approx : Response (system (trimState s lam).X s.y s.st (costGrad I.totalCost)
      cuts hyp hs.ipm.1.tau_pos.le))
    {Y radius LF ζ err : ℝ} {D K : ℕ} [NeZero D]
    (b : TrialBudget (system (trimState s lam).X s.y s.st (costGrad I.totalCost)
      cuts hyp hs.ipm.1.tau_pos.le)
      (refinementU I cuts.length p (2 * overlap + 1)) (2 * overlap + 1) k
      Y radius LF p.eta ζ err (k * (2 * overlap + 1)) D K)
    (hregion :
      let S := system (trimState s lam).X s.y s.st (costGrad I.totalCost)
        cuts hyp hs.ipm.1.tau_pos.le
      let U := refinementU I cuts.length p (2 * overlap + 1)
      ∀ rs vs, S.IsSolution rs vs → Initial S rs vs U →
        Region S rs (systemResponse s.y s.st cuts hcurv hyp hs.ipm.1.tau_pos.le hs.ipm.1.c_nonneg)
          approx (cutoff U) Y err LF radius)
    (t : ℕ) :
    let S := system (trimState s lam).X s.y s.st (costGrad I.totalCost)
      cuts hyp hs.ipm.1.tau_pos.le
    let U := refinementU I cuts.length p (2 * overlap + 1)
    Almost (tape D K t) (fun gs =>
      ∃ z, result S approx p.eta (rate U ((2 * overlap + 1 : ℝ) * k)) (cutoff U) D K gs = some z ∧
        RefineOK (costGrad I.totalCost) ε s (refineResult (trimState s lam) cuts p z.1 z.2))
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  have ht := active_trim_invariant hcurv hm hs hlam
  have ha := trimmed_solve_almost hcurv hG hm hε0 hε1 ht cuts hq hcuts hk p hp hyp approx b hregion t
  refine ha.monoOn ?_
  intro gs _ hg
  obtain ⟨z, hz, hpz⟩ := hg
  exact ⟨z, hz, active_refine_accepted hcurv hG hm hε0 hε1 facts hs hlam
    cuts hq hcuts.cover hcuts.quality p hp hyp z.1 z.2 hpz⟩

end BlockFlow.Ipm.Nonlinear.Refine
