import Engine.RationalArithmeticWord
import Engine.RationalServiceWord

/-! Compile arithmetic and the tagged service through the actual word
RAM certificate. Mathematical checks exercise cancellation, opposite
signs, total division by zero, and the Boolean reply encoding. -/

namespace RationalArithmeticTest
open Engine.RationalWords

#machine_check addCompiled
#machine_check subCompiled
#machine_check mulCompiled
#machine_check divCompiled
#machine_check absCompiled
#machine_check leCompiled
#machine_check Service.compiled

example : add (((3,0),4),((0,1),6)) = ((7,0),12) := rfl
example : sub (((0,2),3),((1,0),3)) = ((0,1),1) := rfl
example : mul (((0,2),3),((9,0),4)) = ((0,3),2) := rfl
example : div (((0,2),3),((0,4),9)) = ((3,0),2) := rfl
example : div (((0,2),3),zero) = zero := rfl
example : Engine.RationalWords.abs ((0,9),12) = ((3,0),4) := rfl
example : le (((0,2),3),((0,5),6)) = false := rfl
example : Service.reply (6, ((0,2),3), ((0,5),6)) = (1, zero, 0) := rfl
example : Service.reply (6, ((0,5),6), ((0,2),3)) = (1, zero, 1) := rfl
example : Service.reply (7, ((0,2),3), zero) = Service.failure := rfl
example : Service.reply (8, ((0,2),3), zero) = Service.failure := rfl

example (a b : ℚ) : div (encode a, encode b) = encode (a / b) := div_encode a b

end RationalArithmeticTest
