import BlockFlow.Ipm.Driver.LinearAccepted
import BlockFlow.Ipm.Driver.LinearInitial
import BlockFlow.Ipm.Scalar
import BlockFlow.Rbcd.Scalar.Existence
import BlockFlow.Algo.ScalarPlan

/-!
# L5: randomized refinement at an active IPM state

Paper §5.2. The explicit scalar solver plan is chosen using only the
trimmed state and the lower-layer contracts: the numerical parameters,
sparse cut guarantee and represented solver data. The initial
near-linear budget, exact solution and scalar response bounds prove
the probability of passing the residual check. The deterministic
refinement proof then establishes the L6 step contract on every
passing result, over the same explicit trial tape.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Algo BlockFlow.Impl BlockFlow.Rbcd BlockFlow.Spec Engine

variable {I : BlockInstance}

/-- The scalar retry plan on the actual numbered linear saddle system. -/
noncomputable def linearPlan (s : IpmState I) (w : Fin I.J → ℝ)
    (cuts : List (Finset (Fin (I.n + I.m)))) (p : RefineParameters) (overlap : ℕ)
    (hyp : Hyp I s.X cuts (fun _ => w) p.h p.alpha p.mu) (hτ : 0 ≤ s.st.tau) : SolvePlan :=
  scalarPlan (scalarData_num s.X s.y s.st w cuts hyp hτ)
    (refinementU I cuts.length p (2 * overlap + 1)) (2 * overlap + 1) p.eta
    (1 / (p.alpha * p.h)) ((I.m + 1) / (p.alpha * p.h))

/-- The solver returns an accepted iterate with probability at least
1−4⁻ᵗ for a tape of t trials at a trimmed linear state. -/
-- Sketch: Use the exact solution and Initial bound on sysE, the
-- scalar response existence theorem, row support from cut overlap
-- and the numbered scalar barrier bounds in scalarPlan_almost.
theorem linear_solve_almost {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q overlap)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (fun _ => w) p.h p.alpha p.mu)
    (d : SysData ℝ (sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le).N
      (sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le).p
      (sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le).q)
    (hd : d.Rep (sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le)) (t : ℕ) :
    let S := sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le
    let plan := linearPlan s w cuts p overlap hyp hs.stage.tau_pos.le
    Almost (plan.tape t) (fun gs => ∃ z, plan.result S d gs = some z ∧
      BlockFlow.Algo.Passes S p.eta z) (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  let S := sysE I s.X s.y s.st w cuts hyp hs.stage.tau_pos.le
  let data := scalarData_num s.X s.y s.st w cuts hyp hs.stage.tau_pos.le
  obtain ⟨rs, vs, hsol, hu⟩ :=
    linear_initial_budget hcurv hG hm hε0 hε1 w hlin hs cuts hq hcuts p hp hyp
  obtain ⟨resp, hresp⟩ := data.exists_response_fn hd
  have hrow := system_rowSupport s.y s.st hyp hs.stage.tau_pos.le hcuts.overlap
  have hrowE : S.RowSupport (2 * overlap + 1) := hrow.reindexE
    ((Fintype.equivFin I.Coord).symm.trans (numC I))
    ((Fintype.equivFin (Fin cuts.length ⊕ Fin I.J)).symm.trans (numP I cuts.length))
    ((Fintype.equivFin (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)).symm.trans (numB I))
  have hb := scalarData_num_bounds s.X s.y s.st w cuts hyp hs.stage.tau_pos.le
  exact scalarPlan_almost data hd hsol hresp hu hrowE hp.eta_pos hb t

/-- The actual point and prices reconstructed by the numbered refinement. -/
noncomputable def linearResult (s : IpmState I) (lam : Fin I.J → ℝ)
    (cuts : List (Finset (Fin (I.n + I.m)))) (p : RefineParameters)
    (r : Fin (I.m + (I.m + I.J)) → ℝ) (v : Fin (cuts.length + I.J) → ℝ) : IpmState I :=
  ⟨moved I (trimState s lam).X p.h (fun c => r (numC I c)),
    movedPrices I (trimState s lam).X cuts s.y p.alpha p.h (fun k => v (numP I cuts.length k)),
    s.st, s.Γ / 2⟩

/-- On each good solver tape, the actual trim-then-refine result satisfies
RefineOK, the refinement transition contract of L6. -/
-- Sketch: Use active_trim_invariant and linear_solve_almost, then transfer
-- the good-tape event through linear_refine_accepted.
theorem linear_refine_almost {a : Schedule I} {X0 : I.Coord → ℝ}
    {L ε δ ξ q : ℝ} (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q overlap)
    (p : RefineParameters)
    (hp : p.Valid I.m (trimState s lam).Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I (trimState s lam).X cuts (fun _ => w) p.h p.alpha p.mu)
    (d : SysData ℝ (I.m + (I.m + I.J)) (cuts.length + I.J) (I.m + (I.m + I.K)))
    (hd : d.Rep (sysE I (trimState s lam).X s.y s.st w cuts hyp hs.ipm.1.tau_pos.le))
    (t : ℕ) :
    let S := sysE I (trimState s lam).X s.y s.st w cuts hyp hs.ipm.1.tau_pos.le
    let plan := linearPlan (trimState s lam) w cuts p overlap hyp hs.ipm.1.tau_pos.le
    Almost (plan.tape t) (fun gs => ∃ z, plan.result S d gs = some z ∧
      RefineOK (costGrad I.totalCost) ε s (linearResult s lam cuts p z.1 z.2))
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  have ht := active_trim_invariant hcurv hm hs hlam
  have ha := linear_solve_almost hcurv hG hm hε0 hε1 w hlin ht cuts hq hcuts p hp hyp d hd t
  refine ha.monoOn ?_
  intro gs _ hgood
  obtain ⟨z, hz, hpass⟩ := hgood
  exact ⟨z, hz, linear_refine_accepted hcurv hG hm hε0 hε1 w hlin facts hs hlam
    cuts hq hcuts.cover hcuts.quality p hp hyp z hpass⟩

end BlockFlow.Ipm.Driver
