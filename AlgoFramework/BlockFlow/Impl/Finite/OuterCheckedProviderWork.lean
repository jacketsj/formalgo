import BlockFlow.Impl.Finite.OuterCheckedProviderData
import BlockFlow.Impl.Finite.OuterGuardedFamilyLaw
import BlockFlow.Impl.Finite.OuterGuardedFamilyWork
import BlockFlow.Impl.Finite.OuterGuardedFamilyWithin
import BlockFlow.Impl.Finite.OuterGraphWork
import BlockFlow.Impl.Finite.OuterGraphGuard

/-! Actual checked refinement provider. It reuses the installed
rounded hierarchy and exact numerical callbacks with the public
pre-execution guards. Both success probability and unconditional
pathwise work apply to the same adaptive method. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep
open BlockFlow.Impl BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open scoped ENNReal

variable (P : Input)

/-- All represented threshold contexts have a common all-reply
work bound for the checked numerical provider. Even an inaccurate
family or malformed numerical state cannot spend the rejected
serializer, tape or retry budget. -/
-- Sketch: Use the graph's all-reply family and work guarantee.
-- On its present family, the guarded numerical callback has its
-- uniform path bound independently of the mathematical invariant.
theorem checkedProviderCore_bounded (hcap : ∀ e, 0<P.cap e) (a g : ℕ) :
    FiniteProvider.Bounded P g (P.checkedProviderCore a g)
      (P.checkedProviderCoreBill (scaleBits P.decisionScale) a g) := by
  intro F hF b hb S hS c q
  let w := P.weightsPlan q S
  have hg := P.finiteGraphCall_work b (Method.readVector w.value) a
  have hsize : P.n+P.redEdges ≤ Online.bound b.ell :=
    (P.reduced_sizePow F hF hcap b hb).trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by change b.ell ≤ 35*b.ell; omega))
  unfold checkedProviderCore
  dsimp only
  rw [Method.ensures_bind,←hb.bits]
  refine hg.weaken ?_
  intro z hz
  have hprior : w.work+z.work ≤ (⟨8*P.redEdges+1,2*P.redEdges,0⟩ : FiniteWork)+P.graphBill b.ell a :=
    FiniteWork.add_le_add (FiniteWork.le_refl _) hz.1
  cases hval : z.value with
  | none =>
    apply (Method.ensures_pure _ _).mpr
    apply FiniteWork.le_trans hprior
    unfold checkedProviderCoreBill
    have h := FiniteWork.add_le_add
      (FiniteWork.le_refl ((⟨8*P.redEdges+1,2*P.redEdges,0⟩ : FiniteWork)+P.graphBill b.ell a))
      (FiniteWork.zero_le (P.familyCheckedBill b.ell a g))
    rw [FiniteWork.add_zero] at h
    exact h
  | some f =>
    rw [Method.ensures_bind]
    refine (P.familyCheckedM_work b hb.bits hsize S a g c q f (hz.2 f hval) finiteBit).weaken ?_
    intro out hout
    exact (Method.ensures_pure _ _).mpr (FiniteWork.add_le_add hprior hout)

/-- The complete installed guarded provider fits its work cap on
every represented threshold context and every reply. -/
-- Sketch: The split-envelope check has fixed work. Its failing
-- branch stops; its passing branch adds the bounded core bill.
theorem checkedProvider_bounded (hcap : ∀ e, 0<P.cap e) (a g : ℕ) :
    FiniteProvider.Bounded P g (P.checkedProvider a g)
      (P.checkedProviderBill (scaleBits P.decisionScale) a g) := by
  intro F hF b hb S hS c q
  let ck := splitGuardPlan q S b.ell
  unfold checkedProvider checkedProviderBill
  dsimp only
  rw [←hb.bits]
  by_cases h : ck.value=true
  · rw [if_pos h,Method.ensures_bind]
    have hw := P.checkedProviderCore_bounded hcap a g F hF b hb S hS c q
    refine hw.weaken ?_
    intro out hout
    apply (Method.ensures_pure _ _).mpr
    have hck : (⟨0,0,ck.cost⟩ : FiniteWork) ≤ ⟨0,0,120*b.ell+22*P.redEdges+6⟩ :=
      ⟨le_rfl,le_rfl,(splitGuardPlan_cost q S b.ell).le⟩
    rw [←hb.bits] at hout
    exact FiniteWork.add_le_add hck hout
  · rw [if_neg h]
    apply (Method.ensures_pure _ _).mpr
    rw [←FiniteWork.add_zero (⟨0,0,ck.cost⟩ : FiniteWork)]
    have hck : (⟨0,0,ck.cost⟩ : FiniteWork) ≤ ⟨0,0,120*b.ell+22*P.redEdges+6⟩ :=
      ⟨le_rfl,le_rfl,(splitGuardPlan_cost q S b.ell).le⟩
    exact FiniteWork.add_le_add hck (FiniteWork.zero_le (P.checkedProviderCoreBill b.ell a g))

end BlockFlow.MaxFlow.Input
