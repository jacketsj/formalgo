import Engine.Library.Radix.Pass
import Engine.Library.BitLength
import Engine.IterationPlan
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.Ring

/-!
# Indexed radix sort with a runtime key bound

Keep the caller's data and return a permutation of its indices.
Each pass allocates only as many words as there are keys. The
bound controls the number of passes through its binary length.
-/

namespace Engine.Library.Radix

variable {X : Type} (len bound : X → Nat) (key : X → Nat → Nat)

def bits (x : X) := (bound x).log2 + 1

def run (x : X) (t : Nat) : State :=
  (List.range t).foldl (fun s _ => pass len bound key x s) (1, List.range (len x))

def order (x : X) : List Nat := (run len bound key x (bits bound x)).2

/-- Compute the number of passes and tabulate the initial permutation. -/
def seedPlan : Algorithm (fun x => ((bits bound x, x), (1, List.range (len x)))) :=
  let depth := (log2.first X).prepare (fun x => (bound x, x))
  let indices := Algorithm.fillRows (fun z : Nat × X => len z.2) (fun _ i => i)
  ((depth.thenDo indices).map (fun z => ((z.1.1 + 1, z.1.2), 1, z.2))).congr fun x => by
    simp [bits]

def work (x : X) := bits bound x * (5 * len x + 18) + 3 * len x + 11

/-- Uniform traversal cost independent of the intermediate permutation. -/
def plan : Algorithm (fun x => (x, order len bound key x)) :=
  let step (z : Nat × X) (s : State) (_ : Nat) := pass len bound key z.2 s
  let body := (passPlan len bound key).prepare
    (fun y : (Nat × X) × State × Nat => (y.1.2, y.2.1))
  let loop := Algorithm.rangeCallsBounded Prod.fst step body
    (fun z _ => 5 * len z.2 + 13) (by
      intro y
      change 1 + (passPlan len bound key).cost (y.1.2, y.2.1) ≤ _
      rw [passPlan_cost]
      simp only
      omega)
  ((seedPlan len bound).thenDo loop).map (fun z => (z.1.2, z.2.2))

-- Sketch: Logarithm, identity permutation and one pass per digit.
theorem plan_cost (x : X) : (plan len bound key).cost x = work len bound x := by
  change 1 + (2 * (bound x).log2 + 3) + (len x + 1 + (2 * len x + 3)) + 1 +
    (((List.range (bits bound x)).map (fun _ => 5 * len x + 13 + 3)).sum + 3) + 1 = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id,
    work, bits]
  ring

end Engine.Library.Radix
