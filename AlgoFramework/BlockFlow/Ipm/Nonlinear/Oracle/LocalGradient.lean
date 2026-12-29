import BlockFlow.Ipm.Nonlinear.Oracle.LocalCost

/-! # The local cost-gradient oracle is the original block gradient

The total-cost gradient on the selected load coordinates agrees
with the gradient of the original block cost in local coordinates.
A separately priced oracle for that local gradient therefore
satisfies the actual saddle block-map contract. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Saddle Rbcd Rbcd.BlockSolver Gen.Curvature Engine BlockFlow.Spec

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

private theorem line_deriv {k : Nat} (C : Vec ℝ k→ℝ) (z : Vec ℝ k) (l : Fin k)
    (hC : DifferentiableAt ℝ C z) :
    HasDerivAt (fun t : ℝ=>C (z+t • Pi.single l (1:ℝ))) (costGrad C z l) 0 := by
  let e : Vec ℝ k := Pi.single l (1:ℝ)
  have ha : HasDerivAt (fun t : ℝ=>z+t • e) e 0 := by
    simpa using ((hasDerivAt_id' (x:=(0:ℝ))).smul_const e).const_add z
  have hF : HasFDerivAt C (fderiv ℝ C z) (z+(0:ℝ) • e) := by simpa using hC.hasFDerivAt
  exact hF.comp_hasDerivAt 0 ha

-- Sketch: Both derivatives are along a single corresponding
-- coordinate. The local cost is the composed total cost minus
-- a constant independent of z, and the extension sends the
-- local coordinate line exactly to the original load line.
theorem local_gradient {k : Nat} {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (i : Fin (sys).q) (index : Fiber sys i≃Fin k) (z : Vec ℝ k) (hz : ∀ l,0 < z l)
    (c : Fiber sys i) {j : Fin I.J} (hj : coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val=.inr (.inr j)) :
    costGrad (localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) z (index c)=costGrad I.totalCost (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z) j := by
  have hk := fiber_key (eC := eC) (eP := eP) (eB := eB) hyp hτ i c
  rw [hj] at hk
  have hb : blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i=.inr (.inr (I.block j)) := hk.symm
  have hD : DifferentiableAt ℝ I.totalCost (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z) :=
    (contDiffAt_of_mem_posOrthant hcurv (extendLoad_pos (eC := eC) (eP := eP) (eB := eB) hyp hτ i index hz)).differentiableAt (by norm_num)
  let C0 := ∑ B'∈Finset.univ.erase (I.block j),I.cost B' (fun _=>1)
  have hfun : localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index=fun w=>I.totalCost (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index w)-C0 :=
    funext fun w=>localCost_eq (eC := eC) (eP := eP) (eB := eB) hyp hτ i index hb w
  have hlocal : DifferentiableAt ℝ (localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) z := by
    rw [hfun]
    exact (hD.comp z (extendLoad_differentiable (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z)).sub_const C0
  have hl := line_deriv (localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) z (index c) hlocal
  have hglobal := line_deriv I.totalCost (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z) j hD
  have hline : (fun t : ℝ=>localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index (z+t • Pi.single (index c) (1:ℝ)))=
      fun t : ℝ=>I.totalCost (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z+t • Pi.single j (1:ℝ))-C0 := by
    funext t
    rw [hfun]
    dsimp only
    rw [extendLoad_line (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z c hj t]
  rw [hline] at hl
  exact hl.unique (hglobal.sub_const C0)

-- Sketch: A cost-gradient service for the local value function
-- gives exactly the required original gradient entries by the
-- preceding derivative identity. No further global gradient
-- queries are needed to instantiate CostSpec.
theorem localCost_oracle_spec {k : Nat} {L : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hg : gC=costGrad I.totalCost) (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (cost : CostCall ℝ k)
    (hc : ∀ z,(∀ l,0 < z l)→evalExact (cost z)=costGrad (localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) z) :
    CostSpec (eC := eC) (eP := eP) (eB := eB) hyp hτ i index cost := by
  intro z hz c j hj
  rw [hc z hz]
  exact (local_gradient (eC := eC) (eP := eP) (eB := eB) hyp hτ hcurv i index z hz c hj).trans
    (congrArg (fun g=>g (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z) j) hg.symm)

end BlockFlow.Ipm.Nonlinear.Oracle
