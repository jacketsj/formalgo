import BlockFlow.Ipm.Nonlinear.Oracle.Reference

/-! # The original block cost in local coordinates

The value function presented to a load-block oracle is precisely
its original cost on the local vector and a dummy extension by
one. All other cost terms are constant as this local vector
varies. These definitions also specify the source of the cost
oracle when the original cost gradient is supplied directly. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Saddle Rbcd Rbcd.BlockSolver Gen.Curvature Finset

variable {I : BlockInstance}
  {X : I.Coord→ℝ} {y : I.Row→ℝ} {st : I.Stage}
  {gC : (Fin I.J→ℝ)→Fin I.J→ℝ} {cuts : List (Finset (Fin (I.n+I.m)))}
  {h α mu : ℝ} (hyp : Hyp I X cuts gC h α mu) (hτ : 0 ≤ st.tau)

variable {eC : CoordNum I} {eP : CutNum I cuts.length} {eB : BlockNum I}

local notation "sys" => systemWith X y st gC cuts eC eP eB hyp hτ

noncomputable def localCost {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) (z : Vec ℝ k) : ℝ :=
  match blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr B) => I.cost B (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z)

theorem extendLoad_outside {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    {B : Fin I.K} (hB : blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i=.inr (.inr B)) (z : Vec ℝ k) (j : Fin I.J)
    (hj : I.block j≠B) : extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z j=1 := by
  unfold extendLoad
  dsimp only
  split
  · rename_i hc
    have hk := fiber_key (eC := eC) (eP := eP) (eB := eB) hyp hτ i ⟨eC (.inr (.inr j)),hc⟩
    simp only [coordAt,Equiv.symm_apply_apply,blkOf,hB,Sum.inr.injEq] at hk
    exact (hj hk).elim
  · rfl

-- Sketch: Every other block sees only dummy coordinates, so its
-- cost is independent of z. Removing those terms expresses the
-- selected original cost as the total cost less a constant.
theorem localCost_eq {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    {B : Fin I.K} (hB : blockAt (eC := eC) (eP := eP) (eB := eB) hyp hτ i=.inr (.inr B)) (z : Vec ℝ k) :
    localCost (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z=I.totalCost (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z)-
      ∑ B'∈univ.erase B,I.cost B' (fun _=>1) := by
  classical
  unfold localCost BlockInstance.totalCost
  rw [hB,← Finset.sum_erase_add _ _ (mem_univ B)]
  have hsum : ∑ B'∈univ.erase B,I.cost B' (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z)=
      ∑ B'∈univ.erase B,I.cost B' (fun _=>1) := by
    apply sum_congr rfl
    intro B' hB'
    apply I.cost_local B'
    intro j hj
    exact extendLoad_outside (eC := eC) (eP := eP) (eB := eB) hyp hτ i index hB z j (hj ▸ (mem_erase.mp hB').1)
  rw [hsum]
  ring

-- Sketch: The extension map is differentiable because each
-- coordinate is either a fixed projection or a constant.
theorem extendLoad_differentiable {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k) (z : Vec ℝ k) :
    DifferentiableAt ℝ (extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index) z := by
  apply differentiableAt_pi.mpr
  intro j
  unfold extendLoad
  dsimp only
  split
  · exact differentiableAt_apply _ _
  · exact differentiableAt_const _

-- Sketch: Extend a local coordinate line. Its single nonzero
-- direction is exactly the original coordinate line on that load.
theorem extendLoad_line {k : Nat} (i : Fin (sys).q) (index : Fiber sys i≃Fin k)
    (z : Vec ℝ k) (c : Fiber sys i) {j : Fin I.J} (hj : coordAt (eC := eC) (eP := eP) (eB := eB) hyp hτ c.val=.inr (.inr j))
    (t : ℝ) :
    extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index (z+t • Pi.single (index c) (1:ℝ))=
      extendLoad (eC := eC) (eP := eP) (eB := eB) hyp hτ i index z+t • Pi.single j (1:ℝ) := by
  have hc : eC (.inr (.inr j))=c.val := by
    rw [← hj,coordAt,Equiv.apply_symm_apply]
  have hmem : (sys).blk (eC (.inr (.inr j)))=i := hc ▸ c.property
  funext j'
  by_cases he : j'=j
  · subst j'
    simp only [extendLoad,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,dif_pos hmem]
    have heq : (⟨eC (.inr (.inr j)),hmem⟩ : Fiber sys i)=c := Subtype.ext hc
    rw [heq,Pi.single_eq_same]
  · simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne he,smul_eq_mul,mul_zero,add_zero]
    unfold extendLoad
    dsimp only
    split
    · rename_i hm
      have hneq : index ⟨eC (.inr (.inr j')),hm⟩≠index c := by
        intro hh
        have hv := congrArg Subtype.val (index.injective hh)
        rw [← hc] at hv
        exact he (Sum.inr.inj (Sum.inr.inj ((eC).injective hv)))
      simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne hneq,smul_eq_mul,mul_zero,add_zero]
    · rfl

end BlockFlow.Ipm.Nonlinear.Oracle
