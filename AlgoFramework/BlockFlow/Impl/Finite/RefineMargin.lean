import BlockFlow.Impl.Finite.RefineMarginBounds
import BlockFlow.Ipm.Driver.RefineAccepted

/-!
# Accepted refinement with explicit rounding margins

A passing saddle iterate at any trimmed state satisfies the original
post-refinement invariant, along with a smaller progress bound and
the single-root weighted residual bound. These facts provide room
for the finite primal and price readout.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow.Ipm BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Algo BlockFlow.Rbcd

variable {I : BlockInstance}

/-- A stronger post-refinement invariant with spare accuracy for
rounding its primal and dual coordinates. -/
structure RefineMargin (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ)
    (s : IpmState I) : Prop where
  inv : IpmInv I gC ε s
  cost : I.Gval s.st s.X ≤ 40 * I.m / ε
  residual : I.weightedResidual gC s.st s.X s.y ≤ Real.sqrt (I.m*s.Γ)
  progress : ∀ Xs, Center.IsCenter I s.st Xs →
    I.Jmeas gC s.st Xs s.X ≤ (5/8 : ℝ)*s.Γ

/-- Acceptance at the original coordinate numbering retains
both spare-accuracy estimates. -/
-- Sketch: The original refinement theorem gives positivity, cost
-- and the loop invariant. Use the explicit P8 estimate at one
-- center for residual and every center for progress. The
-- strengthened parameter bounds retain the desired margins.
theorem refine_accepted_margin {L ε q : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hG : I.G.Connected) (hm : 1 ≤ (I.m:ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t : IpmState I} (ht : TrimmedInv (costGrad I.totalCost) ε t)
    (hGs : ∀ Xs, Center.IsCenter I t.st Xs → I.Gval t.st Xs ≤ 20*I.m/ε)
    (cuts : List (Finset (Fin (I.n + I.m)))) (hq : 0 ≤ q)
    (hcover : ∀ u, ({u} : Finset (Fin (I.n + I.m))) ∈ cuts)
    (hcuts : BlockFlow.Gen.CutCoords.CongestionGuarantee (splitGraph I.G)
      (splitWeights I t.X) cuts q)
    (p : RefineParameters) (hp : p.Valid I.m t.Γ L ε q (refineDimension I cuts.length))
    (hyp : Hyp I t.X cuts (costGrad I.totalCost) p.h p.alpha p.mu)
    (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ)
    (hpass : Passes (system t.X t.y t.st (costGrad I.totalCost) cuts hyp ht.stage.tau_pos.le)
      p.eta (r,v)) :
    RefineMargin (costGrad I.totalCost) ε (refineResult t cuts p r v) := by
  obtain ⟨hinv,hcost⟩ := refine_accepted hcurv hG hm hε0 hε1 ht hGs cuts hq hcover
    hcuts p hp hyp r v hpass
  obtain ⟨hex,hcen⟩ := trimmed_center_facts ht
  -- The residual conclusion does not depend on the selected center.
  obtain ⟨Xs,hXs⟩ := hex
  obtain ⟨ys,hys⟩ := hcen Xs hXs
  have he := refine_explicit hcurv t.X t.y t.st ht.stage.tau_pos ht.stage.c_nonneg cuts hyp hG hq
      hcover hcuts hXs.2.1 hXs.1 hys ht.gamma_pos.le (ht.progress Xs hXs)
      r v hpass.2.2 hp.eta_pos.le hp.eta_mu hpass.1 hpass.2.1
  dsimp only at he
  have hr := trimmed_residual_margin hcurv hm hε0 hε1 hq ht cuts p hp r v he.2.1
  refine ⟨hinv,hcost,he.2.2.trans hr,?_⟩
  intro Xs hXs
  obtain ⟨ys,hys⟩ := hcen Xs hXs
  have he := refine_explicit hcurv t.X t.y t.st ht.stage.tau_pos ht.stage.c_nonneg cuts hyp hG hq
      hcover hcuts hXs.2.1 hXs.1 hys ht.gamma_pos.le (ht.progress Xs hXs)
      r v hpass.2.2 hp.eta_pos.le hp.eta_mu hpass.1 hpass.2.1
  have hb := trimmed_progress_margin hcurv hm hε0 hε1 hq ht cuts p hp
  have hj := he.1.trans hb
  change _ ≤ (5/8 : ℝ)*(t.Γ/10)
  exact hj.trans (by ring_nf; exact le_rfl)

end BlockFlow.Impl.Finite
