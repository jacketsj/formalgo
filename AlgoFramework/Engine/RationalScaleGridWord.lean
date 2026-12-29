import Engine.RationalScaleGrid
import Engine.RationalReductionWord

/-! # Compiled scaling of a natural grid coordinate

The product is a natural-word multiplication and the remaining
arithmetic is the shared verified canonical rational reducer.
-/

namespace Engine.RationalWords
open MachineKit.Control

instance : Growth scaleGridWork := by
  unfold scaleGridWork
  infer_instance

attribute [charge_atom] scaleGridWork

-- Sketch: Preparing the product costs one pure action, and
-- the retained reducer implements the canonical quotient.
theorem scaleGridSolves :
    scaleGridPlan.kernel.Solves (fun x y => y = scaleGrid x) scaleGridWork :=
  scaleGridPlan.correct.bound scaleGridPlan_cost

noncomputable def scaleGridTree : InvariantProgram scaleGridPlan.kernel :=
  .thenDo (.infer _) cachedReduceTree

noncomputable def scaleGridCode := compile_invariant_region(scaleGridTree)

noncomputable def cachedScaleGridTree : InvariantProgram scaleGridPlan.kernel :=
  .cached scaleGridCode scaleGridTree

build_word scaleGridCompiled from (Mobile.certificate scaleGridCode scaleGridSolves)

end Engine.RationalWords
