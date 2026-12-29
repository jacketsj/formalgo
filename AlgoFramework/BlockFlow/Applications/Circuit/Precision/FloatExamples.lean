import BlockFlow.Applications.Circuit.Precision.FloatWordCode
import BlockFlow.Applications.Circuit.Precision.FloatForward

/-! Finite arithmetic regressions covering normalization, truncation,
negative exponents, widely separated exponents, and zero operands.
The same definitions are the outputs of the checked word programs.
-/
namespace BlockFlow.Applications.Circuit.Precision.FloatWords

#machine_check mulCompiled
#machine_check divCompiled
#machine_check addCompiled

private def a : Words := ((2,0),9)
private def c : Words := ((1,0),12)

-- At scale eight these inputs represent 4.5 and 3.
example : mulWords (8,a,c) = ((3,0),13) := by decide
example : divWords (8,a,c) = ((0,0),12) := by decide
example : addWords (8,a,c) = ((2,0),15) := by decide
example : addWords (8,c,a) = ((2,0),15) := by decide

-- A carry increases the shared exponent.
example : addWords (8,((0,0),12),((0,0),12)) = ((1,0),12) := by decide

-- A large exponent difference uses the capped alignment factor.
example : addWords (8,((50,0),9),((0,20),15)) = ((50,0),9) := by decide
example : mulWords (8,((0,2),9),c) = ((0,1),13) := by decide

-- A zero denominator is totalized at the primitive boundary.
example : divWords (8,a,((0,0),0)) = ((0,0),0) := by decide

end BlockFlow.Applications.Circuit.Precision.FloatWords
