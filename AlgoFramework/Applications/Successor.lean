import Engine.TraverseCompiler
import Engine.WalkFacts

namespace Successor
open Engine.Access

def start : Request := fun _ i x => if x = 0 then pure i else do
  write i x
  pure 0

def step : Request := fun _ i _ => read i
def finish : Request := fun _ i _ => pure i
def p : Traversal := ⟨start, step, finish⟩

def hops (a : Array ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i => if i = 0 then 0 else hops a k (cell a i)

theorem walk_hops (a : Array ℕ) (n x k i : ℕ) :
    (walk step n x k i).run a = (hops a k i, a) := by
  induction k generalizing i with
  | zero => walk_step [hops]
  | succ k ih => by_cases h : i = 0 <;> walk_step [h, hops, step, ih]

theorem query (a : Array ℕ) (n i : ℕ) :
    (p.request n i 0).run a = (hops a n i, a) := by
  walk_step [p, start, finish, walk_hops]

derive_machine fast for p.spec

example : hops #[0, 2, 1] 3 1 = 2 := by decide
end Successor
