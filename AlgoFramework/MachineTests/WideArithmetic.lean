import Engine.Wide.ArithmeticConcrete

/-! Every operation is exercised through the actual composed
arithmetic service. Malformed operands are clamped to bits and
positive and zero widths share the same checked word RAM boundary. -/
namespace WideArithmeticTest

open Engine.Wide Engine.Wide.VM

#machine_check binaryArithmeticCompiled

example : binaryArithmetic.out (0,9,4,[],[]) = ([1,0,0,1],0) := by decide

example : binaryArithmetic.out (1,0,4,Bits.encode 4 5,Bits.encode 4 7) =
    (Bits.encode 4 12,0) := by decide

example : binaryArithmetic.out (2,0,4,Bits.encode 4 12,Bits.encode 4 5) =
    (Bits.encode 4 7,0) := by decide

example : binaryArithmetic.out (3,0,5,Bits.encode 5 5,Bits.encode 5 6) =
    (Bits.encode 5 30,0) := by decide

example : binaryArithmetic.out (4,0,5,Bits.encode 5 29,Bits.encode 5 6) =
    (Bits.encode 5 4,0) := by decide

example : binaryArithmetic.out (4,0,4,Bits.encode 4 13,Bits.encode 4 0) =
    (Bits.encode 4 0,0) := by decide

example : binaryArithmetic.out (5,0,4,Bits.encode 4 3,Bits.encode 4 8) =
    (Bits.encode 4 1,0) := by decide

example : binaryArithmetic.out (11,0,4,Bits.encode 4 3,Bits.encode 4 3) =
    (Bits.encode 4 3,1) := by decide

example : binaryArithmetic.out (11,0,4,Bits.encode 4 3,Bits.encode 4 8) =
    (Bits.encode 4 8,0) := by decide

example : binaryArithmetic.out (6,0,3,[17],[0,9])=([0,1,0],0) := by decide

example : binaryArithmetic.out (5,0,0,[],[])=([],0) := by decide

example : binaryArithmetic.out (11,0,0,[],[])=([],1) := by decide

end WideArithmeticTest
