import BlockFlow.Ipm.Driver.RefineAccepted
import BlockFlow.Ipm.StepGlue

/-!
# L5/L6: acceptance with the numbered linear saddle system

Paper Lemma 2.2 in the numbering used by A2. The supplied iterate is
a passing result of SolveSaddle on sysE; the A3n transfer gives the
same residual and domain bounds on the original system. The point
and price updates are exactly the updates exposed by refineStepM_spec.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Algo BlockFlow.Impl BlockFlow.Rbcd BlockFlow.Spec

variable {I : BlockInstance}

-- Sketch: Substitute equal gradients; the hypothesis arguments are proofs.
private theorem passes_grad_congr {s : IpmState I} {cuts : List (Finset (Fin (I.n + I.m)))}
    {gC gC' : (Fin I.J → ℝ) → Fin I.J → ℝ} (hg : gC = gC')
    {h α mu : ℝ} (hyp : Hyp I s.X cuts gC h α mu) (hyp' : Hyp I s.X cuts gC' h α mu)
    (hτ : 0 ≤ s.st.tau) (η : ℝ) (r : Fin (Fintype.card I.Coord) → ℝ)
    (v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ) :
    BlockFlow.Algo.Passes (system s.X s.y s.st gC cuts hyp hτ) η (r, v) ↔
      BlockFlow.Algo.Passes (system s.X s.y s.st gC' cuts hyp' hτ) η (r, v) := by
  subst gC'
  rfl

/-- A passing result of SolveSaddle in the explicit numbering establishes
RefineOK for the exact state represented by the A2 output. -/
-- Sketch: Transfer Passes and the updates by passes_transfer (A3n),
-- substitute the constant-gradient equation, then apply active_refine_accepted.
theorem linear_refine_accepted {a : Schedule I} {X0 : I.Coord → ℝ}
    {L ε δ ξ q : ℝ} (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected)
    (hm : 1 ≤ (I.m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (w : Fin I.J → ℝ) (hlin : ∀ z, costGrad I.totalCost z = w)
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
    (hyp : Hyp I (trimState s lam).X cuts (fun _ => w) p.h p.alpha p.mu)
    (it : Iter (sysE I (trimState s lam).X s.y s.st w cuts hyp hs.ipm.1.tau_pos.le))
    (hpass : BlockFlow.Algo.Passes
      (sysE I (trimState s lam).X s.y s.st w cuts hyp hs.ipm.1.tau_pos.le) p.eta it) :
    RefineOK (costGrad I.totalCost) ε s
      ⟨moved I (trimState s lam).X p.h (fun c => it.1 (numC I c)),
        movedPrices I (trimState s lam).X cuts s.y p.alpha p.h
          (fun k => it.2 (numP I cuts.length k)), s.st, s.Γ / 2⟩ := by
  let t := trimState s lam
  let r : Fin (Fintype.card I.Coord) → ℝ :=
    fun d => it.1 (numC I ((Fintype.equivFin I.Coord).symm d))
  let v : Fin (Fintype.card (Fin cuts.length ⊕ Fin I.J)) → ℝ :=
    fun j => it.2 (numP I cuts.length ((Fintype.equivFin _).symm j))
  have ht := passes_transfer t.X s.y s.st w cuts hyp hs.ipm.1.tau_pos.le p.eta it hpass
  change (∀ j, |(system t.X t.y t.st (fun _ => w) cuts hyp
      hs.ipm.1.tau_pos.le).priceResidual r v j| ≤ p.eta) ∧
    (∀ c, |(system t.X t.y t.st (fun _ => w) cuts hyp
      hs.ipm.1.tau_pos.le).primalResidual r v c| ≤ p.eta) ∧
    (∀ c, -1 / p.h < r c) ∧
    moved I t.X p.h (fun d => r (Fintype.equivFin I.Coord d)) =
      moved I t.X p.h (fun c => it.1 (numC I c)) ∧
    movedPrices I t.X cuts t.y p.alpha p.h (fun k => v (Fintype.equivFin _ k)) =
      movedPrices I t.X cuts t.y p.alpha p.h (fun k => it.2 (numP I cuts.length k)) at ht
  have hg : costGrad I.totalCost = fun _ => w := funext hlin
  have hyp' : Hyp I t.X cuts (costGrad I.totalCost) p.h p.alpha p.mu := by
    rw [hg]
    exact hyp
  have hpass' : BlockFlow.Algo.Passes
      (system t.X t.y t.st (costGrad I.totalCost) cuts hyp' hs.ipm.1.tau_pos.le) p.eta (r, v) := by
    exact (passes_grad_congr (s := t) hg hyp' hyp hs.ipm.1.tau_pos.le p.eta r v).mpr
      ⟨ht.1, ht.2.1, ht.2.2.1⟩
  have hres := active_refine_accepted hcurv hG hm hε0 hε1 facts hs hlam cuts hq hcover
    hcuts p hp hyp' r v hpass'
  have hresult : refineResult t cuts p r v =
      ⟨moved I t.X p.h (fun c => it.1 (numC I c)),
        movedPrices I t.X cuts t.y p.alpha p.h (fun k => it.2 (numP I cuts.length k)),
        s.st, s.Γ / 2⟩ := by
    unfold refineResult
    rw [ht.2.2.2.1, ht.2.2.2.2]
    congr 1
    change 5 * s.Γ / 10 = s.Γ / 2
    ring
  rwa [hresult] at hres

end BlockFlow.Ipm.Driver
