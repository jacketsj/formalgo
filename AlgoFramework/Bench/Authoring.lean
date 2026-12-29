import Engine.Author

/-! Independent checks for inference, evaluation order, guard handling and
the source-to-target path. -/
namespace Bench.Authoring
open Engine

def shift : Transition (ℕ × ℕ) := fun _ x p => (p.2, (x,p.1))
derive_machine shiftFast for stream shift

#guard Access.outputs (fun _ => streamStep shift) 2 (2,0,0) [(0,4),(0,5),(0,6)] == [0,0,4]
#guard Access.outputs (fun _ => streamStep shift) 1 (1,0,0) [(0,4),(0,5),(0,6)] == [0,0,0]

def parallel : Rule := fun i j s => (s (s j), (s.set i (s j)).set j (s i))
def sequential : Rule := fun i j s =>
  let t := s.set i j
  (t j, t.set j (t i))
derive_machine parallelFast for parallel.spec
derive_machine sequentialFast for sequential.spec

private def initial := ((Cells.empty 3).set 1 2).set 2 1
#guard (parallel 1 2 initial).2.get 2 == 2
#guard (sequential 1 1 initial).1 == 1
#guard (sequential 3 1 initial).2.get 1 == 0

theorem preserveRepeat (k n : ℕ) : n ≤ Nat.repeat Nat.succ k n := by
  prove_steps []

theorem preserveIteration (f : ℕ → ℕ) (k n : ℕ) (h : ∀ x, x ≤ f x) :
    n ≤ f^[k] n := by
  maintain
  all_goals establish []

theorem explicitInvariant (xs : List ℕ) :
    (xs.foldl (fun z x => z + x) 5) ≠ 0 := by
  maintain (fun n => 5 ≤ n)
  all_goals establish []

end Bench.Authoring
