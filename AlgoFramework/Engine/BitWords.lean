import Engine.Iterate
import Engine.Tabulate
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Loading fixed-width words from a flat bit tape

Read exactly b cells per output word, most significant digit first.
Clamp malformed digits to one, missing digits to zero and each
intermediate result to the supplied magnitude cap.
-/

namespace Engine.BitWords

abbrev Slice := List Nat × Nat × Nat

def step (s : Slice) (acc j : Nat) :=
  min s.2.2 (min 1 (s.1.getD (j + s.2.1) 0) + 2 * acc)

def word (s : Slice) (b : Nat) := (List.range b).foldl (step s) 0

/-- Number of words, digits per word, value cap and flat tape. -/
abbrev Input := Nat × Nat × Nat × List Nat

def view (x : Input) (i : Nat) : Slice := (x.2.2.2, x.2.1 * i, x.2.2.1)

def entry (x : Input) (i : Nat) := word (view x i) x.2.1

def build (x : Input) := (List.range x.1).map (entry x)

def entryPlan : Algorithm (fun z : Input × Nat => entry z.1 z.2) :=
  (Algorithm.rangeFoldWith step).prepare (fun z : Input × Nat =>
    (z.1.2.1, view z.1 z.2, 0))

def plan : Algorithm build := Algorithm.tabulate Prod.fst entry entryPlan

def work (x : Input) := x.1 * (1 + (2 * x.2.1 + 4) + 5) + x.1 + 5

theorem cost (x : Input) : plan.cost x = work x := by
  change ((List.range x.1).map (fun _ => 1 + (2 * x.2.1 + 4) + 5)).sum + x.1 + 5 = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  rfl

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound fun x => (cost x).le

end Engine.BitWords
