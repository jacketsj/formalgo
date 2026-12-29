import Engine.FixedGridError
import Engine.MethodFunctionCompiler
import MachineKit.WordDispatch

/-! Compile finite signed grid arithmetic to an actual TD word RAM.
The published predicates are stated in the mathematical real interpretation,
including the quantization error and total zero-divisor behavior. -/
namespace FixedGridTest
open Engine Engine.FixedGrid

abbrev Input := Nat × Parts × Parts

theorem product : Method.FunctionSolves (fun x : Input => FixedGrid.mul x.1 x.2.1 x.2.2)
    (fun x r => canonical r ∧
      (0 < x.1 → |value x.1 r - value x.1 x.2.1 * value x.1 x.2.2| < 1 / (x.1 : ℝ))) :=
  fun _ => ⟨mul_canonical _ _ _, fun h => mul_error _ h _ _⟩

theorem quotient : Method.FunctionSolves (fun x : Input => FixedGrid.div x.1 x.2.1 x.2.2)
    (fun x r => canonical r ∧
      (0 < x.1 → |value x.1 r - value x.1 x.2.1 / value x.1 x.2.2| < 1 / (x.1 : ℝ)) ∧
      (raw x.2.2 = 0 → raw r = 0)) :=
  fun _ => ⟨div_canonical _ _ _, fun h => div_error _ h _ _, raw_div_zero _ _ _⟩

build_word productMachine from product
#machine_check productMachine
build_word quotientMachine from quotient
#machine_check quotientMachine

-- The product and quotient truncate toward zero, including a negative sign.
example : FixedGrid.mul 10 (0, 17) (23, 0) = (0, 39) := rfl
example : FixedGrid.div 10 (0, 17) (23, 0) = (0, 7) := rfl
example : FixedGrid.div 10 (7, 0) (3, 3) = (0, 0) := rfl
example : FixedGrid.div 10 (0, 17) (0, 23) = (7, 0) := rfl

end FixedGridTest
