import Engine.Library.Radix.Correct

/-!
# Sorting sparse records by a finite key

The public universe affects the digit count only. The order plan
indexes the array of records and never tabulates the whole universe.
-/

namespace Engine.Library.GroupRuns

variable {u : Nat} {α : Type}

/-- Total indexed access. The fallback is unused on valid indices. -/
def fetch (d : Fin u × α) (a : Array (Fin u × α)) (i : Nat) := a[i]?.getD d

def key (d : Fin u × α) (a : Array (Fin u × α)) (i : Nat) := (fetch d a i).1.val

def sortedWith (d : Fin u × α) (xs : List (Fin u × α)) :=
  let a := xs.toArray
  (Radix.order Array.size (fun _ => u) (key d) a).map (fetch d a)

/-- The empty case needs no element of either type. -/
def sorted : List (Fin u × α) → List (Fin u × α)
  | [] => []
  | x :: xs => sortedWith x (x :: xs)

-- Sketch: The radix plan permutes the complete index range.
theorem sortedWith_perm (d : Fin u × α) (xs : List (Fin u × α)) :
    (sortedWith d xs).Perm xs := by
  refine ((Radix.order_perm Array.size (fun _ => u) (key d) xs.toArray).map
    (fetch d xs.toArray)).trans ?_
  apply List.Perm.of_eq
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [fetch, hj]

-- Sketch: Supply the head as a fallback only on nonempty input.
theorem sorted_perm (xs : List (Fin u × α)) : (sorted xs).Perm xs := by
  cases xs with
  | nil => exact .nil
  | cons x xs => exact sortedWith_perm x _

-- Sketch: Drop the index tie breaker from radix order.
theorem sorted_mono (xs : List (Fin u × α)) :
    (sorted xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    unfold sorted sortedWith
    apply List.pairwise_map.mpr
    apply (Radix.order_sorted Array.size (fun _ => u) (key x) (x :: xs).toArray
      (fun i _ => (fetch x _ i).1.isLt.le)).imp
    intro i j h
    exact h.elim Nat.le_of_lt (fun h => h.1.le)

-- Sketch: Instantiate the verified radix cost with the record array.
theorem order_cost (d : Fin u × α) (xs : List (Fin u × α)) :
    (Radix.plan Array.size (fun _ => u) (key d)).cost xs.toArray =
    (u.log2 + 1) * (5 * xs.length + 18) + 3 * xs.length + 11 := by
  simp [Radix.plan_cost, Radix.work, Radix.bits]

end Engine.Library.GroupRuns
