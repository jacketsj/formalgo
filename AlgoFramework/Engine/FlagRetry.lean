import Engine.IndexedController
import Engine.SlicedRetry

/-!
# First success on slices with a natural verdict word

The passed callback operates only on its own slice. The counted
controller retains the full input and the last returned buffer.
An accepted answer is carried through all remaining iterations.
-/

namespace Engine.FlagRetry

open SlicedRetry

variable {P A : Type}

abbrev State (P A : Type) := IndexedController.State (Input P) (A × Nat)

def encode (y : A × Bool) : A × Nat := (y.1, if y.2 then 1 else 0)

variable (f : P × List Nat → A × Nat)

def step (x : Input P) (s : A × Nat) (i : Nat) :=
  if s.2 = 1 then s else f (argument x i)

variable [Inhabited A]

def start (x : Input P) : Input P × A × Nat := (x, default, 0)

def run (x : Input P) : A × Nat :=
  (List.range x.2.1).foldl (step f x) (default, 0)

-- Sketch: The encoding commutes with each step, including skips.
theorem run_eq (g : P × List Nat → A × Bool) (hf : ∀ x, f x = encode (g x))
    (x : Input P) : run f x = encode (SlicedRetry.run g x) := by
  have aux (is : List Nat) (s : A × Bool) :
      is.foldl (step f x) (encode s) = encode (is.foldl (SlicedRetry.step g x) s) := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih =>
      have he : step f x (encode s) i = encode (SlicedRetry.step g x s i) := by
        cases s with
        | mk a b => cases b <;> simp [step, encode, SlicedRetry.step, hf]
      rw [List.foldl_cons, List.foldl_cons, he]
      exact ih _
  exact aux _ (default, false)

variable (a : Algorithm f)

def stepPlan : Algorithm (fun z : Input P × (A × Nat) × Nat => step f z.1 z.2.1 z.2.2) :=
  Algorithm.branch (fun z : Input P × (A × Nat) × Nat => z.2.1.2 = 1)
    (Algorithm.act (fun z : Input P × (A × Nat) × Nat => z.2.1))
    ((argumentPlan.thenDo a).prepare (fun z : Input P × (A × Nat) × Nat => (z.1, z.2.2)))

def nextPlan : Algorithm (IndexedController.next (step f)) :=
  (((stepPlan f a).first (Input P × Nat)).prepare
    (fun z : State P A => ((z.1.1, z.1.2, z.2), (z.1.1, z.2)))).map
    (fun y => ((y.2.1, y.1), y.2.2 + 1))

def plan : Algorithm (run f) :=
  IndexedController.plan start (fun x => x.2.1) (step f) (nextPlan f a).cost Prod.snd

theorem expansion :
    Kernel.Expansion (Kernel.call (IndexedController.next (step f)) (nextPlan f a).cost)
      (nextPlan f a).kernel 1 := by
  constructor
  intro x y k h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨_, i, hr, rfl, hi⟩ := (nextPlan f a).correct x
  exact ⟨i, hr, by rw [Nat.one_mul]; omega⟩

-- Sketch: Reserve the full callback even when a previous
-- success makes the current branch constant work.
theorem cost_le (x : Input P) {unit : Nat}
    (h : ∀ i, 3 * x.2.2.1 + 12 + a.cost (argument x i) ≤ unit) :
    (plan f a).cost x ≤ x.2.1 * unit + 3 := by
  let fee := IndexedController.charge (step f) (nextPlan f a).cost (start x)
  have hi (i : Nat) : fee i ≤ unit := by
    change 1 + (1 + max 1 (1 + (1 + (x.2.2.1 + 1 + (2 * x.2.2.1 + 3) + 1) +
      a.cost (argument x i)))) + 1 + 2 ≤ _
    have := h i
    omega
  have aux (is : List Nat) : (is.map fee).sum ≤ is.length * unit := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (hi i)
  have ht := aux (List.range x.2.1)
  rw [List.length_range] at ht
  exact Nat.add_le_add ht le_rfl

end Engine.FlagRetry
