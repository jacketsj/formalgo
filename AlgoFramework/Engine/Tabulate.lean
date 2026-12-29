import Engine.CallRange
import Engine.PlanAllocation

/-! Allocate a result array once and fill it with independently certified
entry computations. The index range never becomes a stored list. -/
namespace Engine.Kernel

variable {A : Type}

/-- Fill a prefix in order, preserving the untouched suffix. -/
theorem fold_range_set (f : Nat → A) (xs : List A) (k : Nat) (h : k ≤ xs.length) :
    (List.range k).foldl (fun ys i => ys.set i (f i)) xs =
      (List.range k).map f ++ xs.drop k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
    rw [List.set_append_right _ _ (by simp), List.length_map, List.length_range, Nat.sub_self]
    have hd := List.drop_eq_getElem_cons (l := xs) (i := k) (by omega)
    rw [hd]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
    rfl

end Engine.Kernel

namespace Engine.Algorithm

variable {X A : Type}

private def tabulateStep (entry : X → Nat → A)
    (inner : Algorithm (fun z : X × Nat => entry z.1 z.2)) :
    Algorithm (fun z : X × List A × Nat => z.2.1.set z.2.2 (entry z.1 z.2.2)) :=
  ((inner.first (List A × Nat)).prepare (fun z : X × List A × Nat =>
    ((z.1, z.2.2), (z.2.1, z.2.2)))).map (fun y => y.2.1.set y.2.2 y.1)

/-- Evaluate each entry against the original input and store it into a
supplied vector. This traversal can fill either a result or a workspace. -/
def fillEntries (len : X → Nat) (entry : X → Nat → A)
    (inner : Algorithm (fun z : X × Nat => entry z.1 z.2)) :
    Algorithm (fun z : X × List A => (z.1, (List.range (len z.1)).foldl
      (fun ys i => ys.set i (entry z.1 i)) z.2)) :=
  rangeCalls len (fun x (xs : List A) i => xs.set i (entry x i)) (tabulateStep entry inner)

/-- Fill a result array by invoking the supplied entry algorithm at
each index. The cost charges allocation exactly once. -/
def tabulate [Inhabited A] (len : X → Nat) (entry : X → Nat → A)
    (inner : Algorithm (fun z : X × Nat => entry z.1 z.2)) :
    Algorithm (fun x => (List.range (len x)).map (entry x)) := by
  let allocated := appendRowsDefault A len
  let body := tabulateStep entry inner
  let traverse := rangeCallsBounded len (fun x (xs : List A) i => xs.set i (entry x i)) body
    (fun x i => inner.cost (x, i) + 2) (by
      intro z
      change 1 + inner.cost (z.1, z.2.2) + 1 ≤ inner.cost (z.1, z.2.2) + 2
      omega)
  let plan : Algorithm (fun x => (List.range (len x)).map (entry x)) :=
    ((allocated.thenDo traverse).map Prod.snd).congr (fun x => by
      change (List.range (len x)).foldl (fun ys i => ys.set i (entry x i))
        (List.replicate (len x) default) = (List.range (len x)).map (entry x)
      rw [Kernel.fold_range_set _ _ _ (by simp)]
      simp)
  exact plan.bound
    (fun x => ((List.range (len x)).map (fun i => inner.cost (x, i) + 5)).sum + len x + 5)
    (fun x => by
      change len x + 1 +
        (((List.range (len x)).map (fun i => inner.cost (x, i) + 5)).sum + 3) + 1 ≤ _
      omega)

/-- Compute a fresh field alongside its input by filling a new vector.
The traversal charges the actual cost of the subroutine at each index. -/
def appendEntries [Inhabited A] (len : X → Nat) (entry : X → Nat → A)
    (inner : Algorithm (fun z : X × Nat => entry z.1 z.2)) :
    Algorithm (fun x => (x, (List.range (len x)).map (entry x))) :=
  ((appendRowsDefault A len).thenDo (fillEntries len entry inner)).congr (fun x => by
    refine Prod.ext rfl ?_
    change (List.range (len x)).foldl (fun ys i => ys.set i (entry x i))
      (List.replicate (len x) default) = (List.range (len x)).map (entry x)
    rw [Kernel.fold_range_set _ _ _ (by simp)]
    simp)

/-- Produce the actual list of consecutive indices when it is itself
the requested output. -/
def indices : Algorithm List.range :=
  (tabulateAction id (fun _ i => i)).congr (fun x => by simp)

end Engine.Algorithm
