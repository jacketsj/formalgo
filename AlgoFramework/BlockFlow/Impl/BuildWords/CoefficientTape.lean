import Engine.RationalRegistersFixed
import Engine.Coordinates

/-! One fixed arithmetic tape computes the three local barrier
coefficients and their auxiliary absolute product. The three
coordinate kinds differ only in the raw scalar field selection;
the tape itself is constructed from constant instructions. -/

namespace BlockFlow.Impl.BuildWords.CoefficientTape
open Engine.RationalWords

/-- Primal, denominator alpha*h, two balance prices, extra price,
multiplier, multiplied price, cost, and reciprocal numerator. -/
abbrev Fields := Words × Words × Words × Words × Words × Words × Words × Words × Words
abbrev RatFields := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
abbrev Input := Nat × Fields
abbrev Result := Nat × Words × Words × Words × Words

def encodeFields (f : RatFields) : Fields :=
  (encode f.1,encode f.2.1,encode f.2.2.1,encode f.2.2.2.1,encode f.2.2.2.2.1,
    encode f.2.2.2.2.2.1,encode f.2.2.2.2.2.2.1,encode f.2.2.2.2.2.2.2.1,
    encode f.2.2.2.2.2.2.2.2)

def instruction (i : Nat) : Registers.Instruction :=
  if i = 0 then (4,9,0,1)
  else if i = 1 then (2,10,2,3)
  else if i = 2 then (1,11,10,4)
  else if i = 3 then (3,12,5,6)
  else if i = 4 then (2,13,11,12)
  else if i = 5 then (2,14,7,13)
  else if i = 6 then (4,15,8,0)
  else if i = 7 then (2,16,14,15)
  else if i = 8 then (3,17,9,16)
  else (5,18,17,17)

def register (x : Input) (i : Nat) : Words :=
  if i = 0 then x.2.1
  else if i = 1 then x.2.2.1
  else if i = 2 then x.2.2.2.1
  else if i = 3 then x.2.2.2.2.1
  else if i = 4 then x.2.2.2.2.2.1
  else if i = 5 then x.2.2.2.2.2.2.1
  else if i = 6 then x.2.2.2.2.2.2.2.1
  else if i = 7 then x.2.2.2.2.2.2.2.2.1
  else if i = 8 then x.2.2.2.2.2.2.2.2.2
  else zero

def seed (x : Input) : Registers.Input := Registers.Fixed.seed Prod.fst 10 19 instruction register x

def run (x : Input) : Registers.Input := Registers.output (seed x)

def result (x : Registers.Input) : Result :=
  (x.2.1, Engine.Coordinates.read x.2.2 9, Engine.Coordinates.read x.2.2 14,
    Engine.Coordinates.read x.2.2 15, Engine.Coordinates.read x.2.2 18)

def compute (x : Input) : Result := result (run x)

def work (x : Input) : Nat := Registers.Fixed.charge Prod.fst 10 19 x

def plan : Engine.Algorithm run := Registers.Fixed.program Prod.fst 10 19 instruction register

end BlockFlow.Impl.BuildWords.CoefficientTape
