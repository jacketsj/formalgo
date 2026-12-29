import CompilerLab.Source

/-!
# A bounded store transducer

LLM-generated; not checked by a human.

Each input carries an index and payload. Each successful update returns the new
value of its addressed cell. A missing cell returns zero and causes no update.
-/

namespace MachineKit

abbrev Term := CompilerLab.Term CompilerLab.Arith
abbrev Requests := List (ℕ × ℕ)
abbrev Input := ℕ × Requests
abbrev Update := ℕ → ℕ → ℕ → ℕ

/-- First and second expression inputs are the index and payload. -/
inductive Rule where
  | keep
  | set (v : Term)
  | add (v : Term)
  | ifLt (v : Term) (yes no : Rule)
  deriving Repr

def Rule.eval (r : Rule) (i x old : ℕ) : ℕ :=
  match r with
  | .keep => old
  | .set t => t.eval CompilerLab.Arith.eval i x
  | .add t => old + t.eval CompilerLab.Arith.eval i x
  | .ifLt t l h => if old < t.eval CompilerLab.Arith.eval i x then
      l.eval i x old else h.eval i x old

def trace (f : Update) (a : Array ℕ) : Requests → List ℕ
  | [] => []
  | (i,x) :: xs =>
    if h : i < a.size then
      let y := f i x a[i]
      y :: trace f (a.set i y) xs
    else 0 :: trace f a xs

def run (f : Update) (p : Input) := trace f (Array.replicate p.1 0) p.2
end MachineKit
