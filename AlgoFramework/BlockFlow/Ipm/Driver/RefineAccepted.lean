import BlockFlow.Ipm.Driver.RefineParameters
import BlockFlow.Ipm.RefineStep
import BlockFlow.Algo.Solve

/-!
# L5/L6: accepted saddle solve establishes RefineOK

Paper Lemma 2.2 and Lemma 3.1. A3b inflates Γ by five during trimming;
A3c contracts it by ten after a passing saddle iterate. Hence the L6
refinement contract halves the original Γ, preserves the stage and
gives the stronger cost bound.

This module uses the mathematical acceptance predicate of SolveSaddle
on the system with the original coordinate numbering.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep BlockFlow.Gen.Curvature BlockFlow.Algo

variable {I : BlockInstance}

/-- The point, prices and error budget after the solve on a trimmed state. -/
noncomputable def refineResult (s : IpmState I) (cuts : List (Finset (Fin (I.n + I.m))))
    (p : RefineParameters) (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ) : IpmState I :=
  ⟨moved I s.X p.h (fun i => r (Fintype.equivFin I.Coord i)),
    movedPrices I s.X cuts s.y p.alpha p.h (fun k => v (Fintype.equivFin _ k)),
    s.st, s.Γ / 10⟩

/-- A passing iterate establishes the postcondition of A3c on the trimmed state. -/
-- Sketch: The trim invariant and the parameter contract are exactly
-- the premises of refine_step_inv. Use the center existence/KKT facts,
-- the supplied center-cost and congestion guarantees, and Passes.
theorem refine_accepted {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : IpmState I} (hs : TrimmedInv (costGrad I.totalCost) ε s)
    (hGs : ∀ Xs, Center.IsCenter I s.st Xs → I.Gval s.st Xs ≤ 20 * I.m / ε)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : Gen.CutCoords.CongestionGuarantee (splitGraph I.G) (splitWeights I s.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m s.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I s.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : BlockFlow.Algo.Passes (system s.X s.y s.st (costGrad I.totalCost) cuts hyp hs.stage.tau_pos.le)
      p.eta (r, v)) :
    IpmInv I (costGrad I.totalCost) ε (refineResult s cuts p r v) ∧
      I.Gval (refineResult s cuts p r v).st (refineResult s cuts p r v).X ≤ 40 * I.m / ε := by
  obtain ⟨hex, hprices⟩ := trimmed_center_facts hs
  exact refine_step_inv hcurv hG hε0 hε1 hm rfl (card_coord_le I) s hs.stage hs.pos
    hs.gamma_pos hs.gamma_le hs.progress hs.residual hs.cost hs.stage.tau_pos hs.stage.c_nonneg
    hs.trimmed hGs hprices hex cuts hq hcover hcuts hyp hp.h_lo hp.h_hi hp.alpha_lo hp.ell_lo
    hp.log_m hp.log_dim hp.eta_pos.le hp.eta_mu hp.eta_J hp.eta_Phi hp.eta_res hp.eta_price
    r v hpass.2.2 hpass.1 hpass.2.1

/-- A successful refinement of an active driver state (trim and passing solve)
establishes RefineOK, the step contract of the mathematical Dynamics. -/
-- Sketch: active_trim_invariant supplies the inflated state invariant;
-- active_center_facts supplies its unchanged center-cost bound.
-- refine_accepted contracts the trimmed budget 5Γ by ten.
theorem active_refine_accepted {a : Schedule I} {X0 : I.Coord → ℝ} {L ε δ ξ q : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : Gen.CutCoords.CongestionGuarantee (splitGraph I.G)
      (splitWeights I (trimState s lam).X) cuts q)
    (p : RefineParameters)
    (hp : p.Valid I.m (trimState s lam).Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I (trimState s lam).X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (r : Fin (Fintype.card I.Coord) → ℝ) (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : BlockFlow.Algo.Passes (system (trimState s lam).X s.y s.st (costGrad I.totalCost)
      cuts hyp hs.ipm.1.tau_pos.le) p.eta (r, v)) :
    RefineOK (costGrad I.totalCost) ε s (refineResult (trimState s lam) cuts p r v) := by
  have ht := active_trim_invariant hcurv hm hs hlam
  have hGs : ∀ Xs, Center.IsCenter I (trimState s lam).st Xs →
      I.Gval (trimState s lam).st Xs ≤ 20 * I.m / ε :=
    fun Xs hXs => ((active_center_facts facts hs).2 Xs hXs).2
  obtain ⟨hinv, hcost⟩ := refine_accepted hcurv hG hm hε0 hε1 ht hGs cuts hq hcover hcuts
    p hp hyp r v hpass
  refine ⟨rfl, ?_, hinv, hcost⟩
  change 5 * s.Γ / 10 = s.Γ / 2
  ring

end BlockFlow.Ipm.Driver
