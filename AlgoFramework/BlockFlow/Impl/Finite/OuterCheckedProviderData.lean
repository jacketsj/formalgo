import BlockFlow.Impl.Finite.OuterGuardedFamilyWork
import BlockFlow.Impl.Finite.OuterGraphWork
import BlockFlow.Impl.Finite.OuterGraphGuard

/-! Actual checked refinement provider. It reuses the installed
rounded hierarchy and exact numerical callbacks with the public
pre-execution guards. Both success probability and unconditional
pathwise work apply to the same adaptive method. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library Engine.FixedGrid.Storage
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.GridTrim
open BlockFlow.Impl BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling BlockFlow.Impl.Services
open scoped ENNReal

variable (P : Input)

/-- The fully installed provider with guarded numerical work. -/
def checkedProviderCore (a g : ℕ) : P.FiniteProvider FiniteRandomRet :=
  fun _ b S c q => do
    let w := P.weightsPlan q S
    let z ← P.finiteGraphCall (P.graphInput b) (Method.readVector w.value) b.ell a
    let prep := w.work+z.work
    match z.value with
    | none => pure ⟨none,prep⟩
    | some f =>
      let out ← P.familyCheckedM b S a g c q f.rows finiteBit
      pure (out.prepend prep)

/-- Uniform three-counter bill of a complete guarded refinement.
The graph and numerical bounds are both on the actual split size. -/
def checkedProviderCoreBill (ell a g : ℕ) : FiniteWork :=
  ⟨8*P.redEdges+1,2*P.redEdges,0⟩+P.graphBill ell a+P.familyCheckedBill ell a g

/-- Uniform maximum number of binary digits consumed by a complete
guarded refinement, including sign-table generation. -/
def checkedProviderBitBill (ell a : ℕ) : ℕ :=
  P.graphBitBill ell a+tapeCap a ell (P.n+P.redEdges)

/-- The actual finite provider checks the common split-weight
capacity envelope before invoking graph arithmetic. -/
def checkedProvider (a g : ℕ) : P.FiniteProvider FiniteRandomRet := fun F b S c q => do
  let ck := splitGuardPlan q S b.ell
  if ck.value then
    let out ← P.checkedProviderCore a g F b S c q
    pure (out.prepend ⟨0,0,ck.cost⟩)
  else pure ⟨none,⟨0,0,ck.cost⟩⟩

/-- Complete public guarded-provider bill, including the actual
split-envelope check before the graph service. -/
def checkedProviderBill (ell a g : ℕ) : FiniteWork :=
  ⟨0,0,120*ell+22*P.redEdges+6⟩+P.checkedProviderCoreBill ell a g

end BlockFlow.MaxFlow.Input
