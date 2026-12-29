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

/-- Fair random request bound on all observed graph and numerical
replies. The count precheck is performed before each tape draw. -/
-- Sketch: Compose the installed graph request allowance with the
-- guarded family request allowance, using the same randomPrice.
theorem checkedProviderCore_within (a g : ℕ) (F : ℕ) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges) :
    (P.checkedProviderCore a g F b S c q).Within randomPrice (P.checkedProviderBitBill b.ell a) := by
  let w := P.weightsPlan q S
  have hbit : finiteBit.Within randomPrice 1 := Method.within_ask (R:=FiniteRandomRet) (Sum.inr ()) _
  let k : FiniteMeter (Option (Family (P.n+P.redEdges))) →
      Method FiniteRandomRet (FiniteMeter (Option (PointData P.n P.redEdges P.redEdges))) := fun z =>
    match z.value with
    | none => pure (⟨none,w.work+z.work⟩ : FiniteMeter (Option (PointData P.n P.redEdges P.redEdges)))
    | some f => do
      let out ← P.familyCheckedM b S a g c q f.rows finiteBit
      pure (out.prepend (w.work+z.work))
  change ((P.finiteGraphCall (P.graphInput b) (Method.readVector w.value) b.ell a) >>= k).Within
    randomPrice (P.graphBitBill b.ell a+tapeCap a b.ell (P.n+P.redEdges))
  have hk (z : FiniteMeter (Option (Family (P.n+P.redEdges)))) :
      (k z).Within randomPrice (tapeCap a b.ell (P.n+P.redEdges)) := by
    unfold k
    cases z.value with
    | none => exact Method.within_pure _ _
    | some f =>
      have h := P.familyCheckedM_within b S a g c q f.rows finiteBit randomPrice hbit
      exact h.map (FiniteMeter.prepend (w.work+z.work))
  exact (P.finiteGraphCall_within b (Method.readVector w.value) a).bind hk

/-- The graph envelope guard uses no random request, so the full
provider retains the core binary digit allowance. -/
-- Sketch: A failed guard stops immediately; a passed guard invokes
-- the separately bounded concrete core with the same request fee.
theorem checkedProvider_within (a g : ℕ) (F : ℕ) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges) :
    (P.checkedProvider a g F b S c q).Within randomPrice (P.checkedProviderBitBill b.ell a) := by
  let ck := splitGuardPlan q S b.ell
  change (if ck.value then
    FiniteMeter.prepend ⟨0,0,ck.cost⟩ <$> P.checkedProviderCore a g F b S c q
    else pure ⟨none,⟨0,0,ck.cost⟩⟩).Within randomPrice (P.checkedProviderBitBill b.ell a)
  split
  · exact (P.checkedProviderCore_within a g F b S c q).map _
  · exact Method.within_pure _ _

end BlockFlow.MaxFlow.Input
