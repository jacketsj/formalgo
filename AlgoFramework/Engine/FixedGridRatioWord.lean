import Engine.FixedGridRatioPlan
import MachineKit.QuoteProgram
import MachineKit.WordDispatch

/-! Actual word execution of signed ratio conversion with the same
logarithmic software division cost. -/

namespace Engine.FixedGrid
open MachineKit.Control

instance : Growth ratioDividend :=
  Growth.of_le (g := fun x : RatioInput => x.1 * (x.2.1.1 + x.2.1.2))
    (fun x => Nat.mul_le_mul_left x.1 (normalize_magnitude x.2.1))

theorem ofRatioSolves : ofRatioPlan.kernel.Solves
    (fun x y => y = ofRatio x.1 x.2.1 x.2.2) ofRatioWork :=
  ofRatioPlan.correct.bound ofRatioPlan_cost

build_word ofRatioCompiled from ofRatioSolves

end Engine.FixedGrid
