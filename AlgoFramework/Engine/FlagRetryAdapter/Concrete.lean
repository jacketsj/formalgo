import Engine.FlagRetryAdapter.Wire
import Engine.PlanAllocation
import MachineKit.QuoteInvariantProgram

/-!
# The adapter actions on concrete types

Arithmetic and tape filling can enlarge the word bound, so they are
lowered by the compiler at concrete layouts. The header and answer
types never occur here.
-/

namespace Engine.FlagRetry.Glue
open MachineKit.Control Engine

noncomputable def incr : KernelRegion (Kernel.act (fun n : Nat => n + 1)) :=
  .ofMobile (compile_invariant_region(InvariantProgram.infer (Kernel.act (fun n : Nat => n + 1))))

noncomputable def mulPair : KernelRegion (Kernel.act (fun y : Nat × Nat => y.1 * y.2)) :=
  .ofMobile (compile_invariant_region(
    InvariantProgram.infer (Kernel.act (fun y : Nat × Nat => y.1 * y.2))))

noncomputable def addPair : KernelRegion (Kernel.act (fun y : Nat × Nat => y.1 + y.2)) :=
  .ofMobile (compile_invariant_region(
    InvariantProgram.infer (Kernel.act (fun y : Nat × Nat => y.1 + y.2))))

/-- The slice fill used by `FlagRetry.fetch`. -/
def slicePlan := Algorithm.fillRows (fun y : (Nat × List Nat) × Nat => y.1.1)
  (fun y j => y.1.2.getD (j + y.1.1 * y.2) 0)

/-- The reservation copy used by `FlagRetry.cutPlan`. -/
def cutFill := Algorithm.fillRows (fun y : Nat × Nat × List Nat => y.1)
  (fun y j => y.2.2.getD (j + y.2.1) 0)

noncomputable def sliceCode : KernelRegion slicePlan.kernel :=
  .ofMobile (compile_invariant_region(InvariantProgram.infer slicePlan.kernel))

noncomputable def cutCode : KernelRegion cutFill.kernel :=
  .ofMobile (compile_invariant_region(InvariantProgram.infer cutFill.kernel))

theorem fillRows_positive {A V : Type} [Inhabited V] (len : A → Nat) (value : A → Nat → V) :
    Positive (Algorithm.fillRows len value).kernel := by
  intro x y k h
  obtain ⟨_, i, j, alloc, _, rfl⟩ := h
  have : 0 < i := by
    have h' := alloc.2
    omega
  omega

end Engine.FlagRetry.Glue
