import BlockFlow.Ipm.Driver.LinearSolve
import BlockFlow.Ipm.Driver.ParameterChoice
import BlockFlow.Ipm.Driver.RandomStep
import BlockFlow.Impl.BuildWitness

/-!
# L5: input and reply law for a concrete linear refinement

Paper §§4–5.2. The refinement call uses a successful trim and a
sparse cut oracle, then determines its scalar parameters and builds
the real solver data. The proof of availability of the builder
input uses the singleton-block bijection, as in the max-flow
reduction. The mathematical reply law maps the explicit trial tape
through the accepted iterate of SolveSaddle, with a certificate of
RefineOK for every returned iterate.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Algo BlockFlow.Impl BlockFlow.Rbcd Engine

variable {I : BlockInstance}

/-- Prepared refinement data. All the values precede the solver draws.
The proof fields record the trim, cut, parameter and builder contracts. -/
structure LinearCallInput (s : IpmState I) (w : Fin I.J → ℝ) (L ε : ℝ)
    (hτ : 0 ≤ s.st.tau) where
  lam : Fin I.J → ℝ
  trim_ok : TrimOK s lam
  cuts : List (Finset (Fin (I.n + I.m)))
  quality : ℝ
  quality_nonneg : 0 ≤ quality
  overlap : ℕ
  sparse : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
    (splitWeights I (trimState s lam).X) cuts quality overlap
  params : RefineParameters
  params_valid : params.Valid I.m (trimState s lam).Γ L ε quality (refineDimension I cuts.length)
  hyp : Hyp I (trimState s lam).X cuts (fun _ => w) params.h params.alpha params.mu
  data : SysData ℝ (I.m + (I.m + I.J)) (cuts.length + I.J) (I.m + (I.m + I.K))
  data_rep : data.Rep (sysE I (trimState s lam).X s.y s.st w cuts hyp hτ)

namespace LinearCallInput

variable {s : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ} {hτ : 0 ≤ s.st.tau}

/-- The saddle system represented by the data of this prepared call. -/
noncomputable def saddle (c : LinearCallInput s w L ε hτ) : SaddleSystem :=
  sysE I (trimState s c.lam).X s.y s.st w c.cuts c.hyp hτ

/-- The solver plan of this prepared call. -/
noncomputable def plan (c : LinearCallInput s w L ε hτ) : SolvePlan :=
  linearPlan (trimState s c.lam) w c.cuts c.params c.overlap c.hyp hτ

end LinearCallInput

/-- Prepare the mathematical input from a trim and a sparse cut reply.
The chosen parameters are explicit, and the data are the exact
evaluation of the represented L3a builder. -/
noncomputable def prepareLinearCall {a : Schedule I} {L ε : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w) (hb : Function.Bijective I.block)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) {q : ℝ} (hq : 0 ≤ q) {overlap : ℕ}
    (hcuts : Gen.CutCoords.SparseGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q overlap) :
    LinearCallInput s w L ε hs.ipm.1.tau_pos.le := by
  let t := trimState s lam
  have ht := active_trim_invariant hcurv hm hs hlam
  let p := chosenRefineParameters I.m t.Γ L ε q (refineDimension I cuts.length)
  have hN : 0 ≤ refineDimension I cuts.length := by unfold refineDimension; positivity
  have hm0 : 0 < (I.m : ℝ) := by linarith
  have hp := chosen_refine_parameters_valid hm0 ht.gamma_pos hcurv.1 hε0 hq hN
  have hyp' := refinement_hyp hcurv hm0 hε0 hε1 hq ht cuts p hp
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  have hyp : Hyp I t.X cuts (fun _ => w) p.h p.alpha p.mu := by rwa [hg] at hyp'
  let hxex := (ipmIn_exists_iff t.X s.y s.st w cuts p.alpha p.h p.mu).mpr hb
  let x := Classical.choose hxex
  have hx := Classical.choose_spec hxex
  exact ⟨lam, hlam, cuts, q, hq, overlap, hcuts, p, hp, hyp, (buildVal x).1,
    hx.buildVal_rep hyp hs.ipm.1.tau_pos.le⟩

/-- Interpret the actual retry result on a tape as a certified
refinement reply. Acceptance is required on every returned iterate. -/
noncomputable def decodeLinearCall {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    (c : LinearCallInput s w L ε hs.ipm.1.tau_pos.le) (gs : List c.plan.Trial) :
    RefinementReply (costGrad I.totalCost) ε s :=
  match hr : c.plan.result c.saddle c.data gs with
  | none => none
  | some z => some ⟨linearResult s c.lam c.cuts c.params z.1 z.2,
    linear_refine_accepted hcurv hG hm hε0 hε1 w hlin facts hs c.trim_ok c.cuts
      c.quality_nonneg c.sparse.cover c.sparse.quality c.params c.params_valid c.hyp z
      (solveVal_passes c.saddle c.data _ _ _ _ _ _ _ _ gs z hr)⟩

/-- The mathematical probability law of the prepared linear call. -/
noncomputable def linearCallLaw {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    (c : LinearCallInput s w L ε hs.ipm.1.tau_pos.le) (t : ℕ) :
    PMF (RefinementReply (costGrad I.totalCost) ε s) :=
  (c.plan.tape t).map (decodeLinearCall hcurv hG hm hε0 hε1 w hlin facts hs c)

/-- The linear call returns a certified refinement with failure
probability at most 4⁻ᵗ. -/
-- Sketch: Map the accepted solver event of linear_refine_almost through
-- the actual decoder.
theorem linearCallLaw_almost {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    (c : LinearCallInput s w L ε hs.ipm.1.tau_pos.le) (t : ℕ) :
    Almost (linearCallLaw hcurv hG hm hε0 hε1 w hlin facts hs c t)
      (fun out => out ≠ none) (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  apply Almost.map
  have ha := linear_refine_almost hcurv hG hm hε0 hε1 w hlin facts hs c.trim_ok
    c.cuts c.quality_nonneg c.sparse c.params c.params_valid c.hyp c.data c.data_rep t
  refine ha.monoOn ?_
  intro gs _ h
  obtain ⟨z, hz, _⟩ := h
  have hres : c.plan.result c.saddle c.data gs = some z := hz
  unfold decodeLinearCall
  split
  · rename_i heq
    exact False.elim ((Option.some_ne_none z) (hres.symm.trans heq))
  · exact Option.some_ne_none _

end BlockFlow.Ipm.Driver
