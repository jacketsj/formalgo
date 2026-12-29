import Engine.RationalGridFloor
import Engine.RationalReductionWord

/-! # Compiled grid floor

The word program constructs the signed floor dividend, executes
the verified natural quotient loop, and canonically reduces
the resulting integer multiple of the grid unit.
-/

namespace Engine.RationalWords
open MachineKit.Control

instance : Growth gridFloorWork := by
  unfold gridFloorWork bits FixedGrid.magnitude
  infer_instance

attribute [charge_atom] gridFloorWork

-- Sketch: Both compiled phases use the corresponding functional
-- plan, and the cost inequality bounds their sequential costs.
theorem gridFloorSolves :
    gridFloorPlan.kernel.Solves (fun x y => y = gridFloor x) gridFloorWork :=
  gridFloorPlan.correct.bound gridFloorPlan_cost

noncomputable def gridFloorTree : InvariantProgram gridFloorPlan.kernel :=
  .thenDo (.infer _) cachedReduceTree

noncomputable def gridFloorCode := compile_invariant_region(gridFloorTree)

noncomputable def cachedGridFloorTree : InvariantProgram gridFloorPlan.kernel :=
  .cached gridFloorCode gridFloorTree

build_word gridFloorCompiled from (Mobile.certificate gridFloorCode gridFloorSolves)

end Engine.RationalWords
