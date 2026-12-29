import Mathlib.Data.List.Basic

/-!
# Machine-independent expressions over a stream of pairs

LLM-generated; not checked by a human.
-/

namespace CompilerLab

/-- A client chooses its own finite vocabulary of binary operations. -/
inductive Term (Op : Type) where
  | left
  | right
  | app (op : Op) (a b : Term Op)
  deriving Repr

variable {Op V : Type}

def Term.eval (f : Op → V → V → V) (x y : V) : Term Op → V
  | .left => x
  | .right => y
  | .app op a b => f op (a.eval f x y) (b.eval f x y)

/-- Evaluate on each record, then combine in stream order. -/
def reduce (e : Term Op) (f : Op → V → V → V) (combine : V → V → V)
    (init : V) (xs : List (V × V)) : V :=
  xs.foldl (fun z p => combine z (e.eval f p.1 p.2)) init

inductive Arith where
  | add
  | mul
  deriving Repr, DecidableEq

def Arith.eval [Add V] [Mul V] : Arith → V → V → V
  | .add => (· + ·)
  | .mul => (· * ·)

def dot : Term Arith := .app .mul .left .right

def energy : Term Arith :=
  .app .add (.app .mul .left .left) (.app .mul .right .right)

end CompilerLab
