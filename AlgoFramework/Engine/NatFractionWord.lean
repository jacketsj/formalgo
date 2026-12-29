import Engine.NatFractionPlan
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! Machine publication for the generic natural fractional rounding
primitives. The source cost bounds count the software division levels.
The compiler checks integer operands, branch arithmetic, and loop storage. -/

namespace Engine.NatFraction
open MachineKit.Control

theorem scaleFloorSolves : scaleFloorPlan.kernel.Solves
    (fun x y => y = scaleFloor x.1 x.2) floorWork :=
  scaleFloorPlan.correct.bound scaleFloorPlan_cost

theorem scaleCeilSolves : scaleCeilPlan.kernel.Solves
    (fun x y => y = scaleCeil x.1 x.2) ceilWork :=
  scaleCeilPlan.correct.bound scaleCeilPlan_cost

build_word scaleFloorCompiled from scaleFloorSolves
build_word scaleCeilCompiled from scaleCeilSolves

/-- All five rational arithmetic operations have fixed-sized natural
expressions and make a bounded number of comparisons. -/
def arithmeticPlan : Algorithm (fun x : Parts × Parts =>
    (add x.1 x.2, mul x.1 x.2, div x.1 x.2, min x.1 x.2, max x.1 x.2)) :=
  Algorithm.act _

theorem arithmeticSolves : arithmeticPlan.kernel.Solves
    (fun x y => y = (add x.1 x.2, mul x.1 x.2, div x.1 x.2, min x.1 x.2, max x.1 x.2))
    (fun _ => 1) := arithmeticPlan.correct

build_word arithmeticCompiled from arithmeticSolves

end Engine.NatFraction
