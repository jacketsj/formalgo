import BlockFlow.Ipm.Driver.LinearCall
import BlockFlow.Ipm.Driver.TrimChoice

/-!
# L6: concrete refinement laws from a sparse cut oracle

Paper §§4–6. The cut oracle is a reusable service at the current
positive split weights, with fixed quality and overlap bounds.
It may fail with a stated conditional probability. A refinement
first trims, queries that oracle at the trimmed point, prepares
the scalar solver call and samples its explicit tape. The two
conditional risks add by Almost.bind.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.PriceRep BlockFlow.Gen.Curvature Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- A successful sparse cut-family reply at the current positive point. -/
abbrev SparseCutReply (I : BlockInstance) (X : I.Coord → ℝ) (quality : ℝ) (overlap : ℕ) :=
  {cuts : List (Finset (Fin (I.n + I.m))) //
    Gen.CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I X) cuts quality overlap}

/-- Conditional sparse cut oracle. The quality and overlap caps
are fixed across every state that the refinement may reach. -/
structure CutOracle (I : BlockInstance) (quality : ℝ) (overlap : ℕ) (risk : ℝ≥0∞) where
  quality_nonneg : 0 ≤ quality
  draw : ∀ X : I.Coord → ℝ, I.Pos X → PMF (Option (SparseCutReply I X quality overlap))
  almost : ∀ X hX, Almost (draw X hX) (fun out => out ≠ none) risk

/-- The conditional refinement law using a trim, a sparse cut reply and
the actual linear solver tape. -/
noncomputable def linearRefinementLaw {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ q : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w) (hb : Function.Bijective I.block)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s) (retries : ℕ) :
    PMF (RefinementReply (costGrad I.totalCost) ε s) :=
  let lam := chooseTrim s hs.ipm.2.1 w hb
  let ht := active_trim_invariant hcurv hm hs lam.property
  (oracle.draw (trimState s lam.val).X ht.pos).bind fun out =>
    match out with
    | none => PMF.pure none
    | some reply =>
      let c := prepareLinearCall hcurv hm hε0 hε1 w hlin hb hs lam.property
        reply.val oracle.quality_nonneg reply.property
      linearCallLaw hcurv hG hm hε0 hε1 w hlin facts hs c retries

-- The nested dependent input records require a larger elaboration budget.
set_option maxHeartbeats 1000000 in
/-- The conditional failure bound of one refinement combines the sparse
cut oracle's risk and the linear solver's retry failure risk. -/
-- Sketch: Condition on the successful cut reply, then use the
-- linearCallLaw guarantee for the plan prepared from that reply.
theorem linearRefinementLaw_almost {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ q : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w) (hb : Function.Bijective I.block)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s) (retries : ℕ) :
    Almost (linearRefinementLaw hcurv hG hm hε0 hε1 w hlin hb facts oracle hs retries)
      (fun out => out ≠ none) (cutRisk + ENNReal.ofReal ((1 / 4 : ℝ) ^ retries)) := by
  let lam := chooseTrim s hs.ipm.2.1 w hb
  let ht := active_trim_invariant hcurv hm hs lam.property
  let next (reply : SparseCutReply I (trimState s lam.val).X q overlap) :=
    let c := prepareLinearCall hcurv hm hε0 hε1 w hlin hb hs lam.property
      reply.val oracle.quality_nonneg reply.property
    linearCallLaw hcurv hG hm hε0 hε1 w hlin facts hs c retries
  change Almost ((oracle.draw (trimState s lam.val).X ht.pos).bind fun o =>
    match o with | none => PMF.pure none | some reply => next reply)
    (fun out => out ≠ none) (cutRisk + ENNReal.ofReal ((1 / 4 : ℝ) ^ retries))
  have hnext : ∀ reply, Almost (next reply) (fun out => out ≠ none)
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ retries)) := by
    intro reply
    exact linearCallLaw_almost hcurv hG hm hε0 hε1 w hlin facts hs _ retries
  have h := refinement_with_preparation (gC := costGrad I.totalCost) (ε := ε) (s := s)
    (oracle.draw (trimState s lam.val).X ht.pos) (oracle.almost _ _) next hnext
  convert h using 1
  congr 1
  funext o
  cases o <;> rfl

/-- The actual refinement provider and valid deterministic stage-end
choices together give driver actions with a uniform conditional bound. -/
noncomputable def linearActions {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ q : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
    (hb : Function.Bijective I.block)
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {overlap : ℕ} {cutRisk : ℝ≥0∞} (oracle : CutOracle I q overlap cutRisk) (retries : ℕ) :
    DriverActions a (costGrad I.totalCost) ε δ
      (cutRisk + ENNReal.ofReal ((1 / 4 : ℝ) ^ retries)) :=
  DriverActions.ofRefinement bounds facts
    (fun _ _ _ hs => linearRefinementLaw hcurv hG hm bounds.eps_pos bounds.eps_le_one
      w hlin hb facts oracle hs retries)
    (fun _ _ _ hs => linearRefinementLaw_almost hcurv hG hm bounds.eps_pos bounds.eps_le_one
      w hlin hb facts oracle hs retries)

end BlockFlow.Ipm.Driver
