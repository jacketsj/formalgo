import Engine.NativeRealLocal
import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Floor

/-! # Native fixed-grid projection rounder

The bank receives the public integer exponent b, integer denominator
D, and scalar x. The code constructs a symmetric dyadic bracket for
D*x, halves its width until one, and divides the selected integer
lower endpoint by D. Both loops have fixed finite control graphs.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor

open Engine NativeReal LocalCode RegisterProgram Formalgo

abbrev Bank := LocalCode.Bank 14

/-- Input cells 0,1,2 hold b,D,x; the result is cell 3. -/
structure Input (b D : ℕ) (x : ℝ) (v : Bank) : Prop where
  budget : v 0 = b
  denom : v 1 = D
  point : v 2 = x

def init : RegisterProgram.Program 14 :=
  [.binary 4 .mul 1 2,.literal 6 1,.literal 7 0,.literal 8 1,.literal 9 2,.binary 10 .add 0 9]

def grow : RegisterProgram.Program 14 := [.binary 6 .add 6 6,.binary 7 .add 7 8]
def growLoop : LocalCode.Block := LocalCode.loop (n := 14) 7 10 (emit grow)

def prepare : RegisterProgram.Program 14 := [.literal 5 0,.binary 11 .div 6 9,.binary 5 .sub 5 11]

/-- Each midpoint is a represented integer, including negative ones.
The less flag selects the right half exactly when the midpoint
is at most the scaled projection coordinate. -/
def halve : RegisterProgram.Program 14 :=
  [.binary 6 .div 6 9,.binary 11 .add 5 6,.binary 12 .less 4 11,
    .binary 12 .sub 8 12,.binary 13 .mul 6 12,.binary 5 .add 5 13]

def halveLoop : LocalCode.Block := LocalCode.loop (n := 14) 6 8 (emit halve)
def finish : Step 14 := .binary 3 .div 5 1

def setupBlock : LocalCode.Block := LocalCode.seq (emit init) (LocalCode.seq growLoop (emit prepare))

def block : LocalCode.Block := LocalCode.seq setupBlock (LocalCode.seq halveLoop (instruction finish))

def code (r : ℕ) := block r

structure Growing (b D : ℕ) (x : ℝ) (j : ℕ) (v : Bank) : Prop where
  input : Input b D x v
  scaled : v 4 = (D:ℝ)*x
  width : v 6 = (2:ℝ)^j
  counter : v 7 = j
  one : v 8 = 1
  two : v 9 = 2
  limit : v 10 = (b+2:ℕ)

structure Bracket (b D : ℕ) (x : ℝ) (lo : ℤ) (k : ℕ) (v : Bank) : Prop where
  input : Input b D x v
  scaled : v 4 = (D:ℝ)*x
  lower : v 5 = lo
  width : v 6 = (2:ℝ)^k
  one : v 8 = 1
  two : v 9 = 2

end BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor
