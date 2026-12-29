import Engine.FlagRetry

/-!
# Retry controller with separate storage for each call

The callback can consume its header. Give it a freshly copied header
and a freshly filled tape slice. The original tape stays available to
later attempts without a full copy. Charge the copy at its actual
input-dependent price.
-/

namespace Engine.FlagRetry

open SlicedRetry

variable {P A : Type} (copy : Algorithm (fun x : P => (x, x)))
variable (f : P × List Nat → A × Nat) (a : Algorithm f)

abbrev Saved (P : Type) := Input P × Nat

def fetch : Algorithm (fun z : State P A =>
    (argument z.1.1 z.2, z.1.1, z.2)) :=
  let slicePlan := Algorithm.fillRows (fun y : (Nat × List Nat) × Nat => y.1.1)
    (fun y j => y.1.2.getD (j + y.1.1 * y.2) 0)
  let split := copy.first (Nat × (Nat × List Nat) × Nat)
  let fill := (slicePlan.second Nat).second (P × P)
  ((split.thenDo fill).prepare (fun z : State P A =>
    (z.1.1.1, z.1.1.2.1, z.1.1.2.2, z.2))).map
    (fun y => ((y.1.2, y.2.2.2), (y.1.1, y.2.1, y.2.2.1.1), y.2.2.1.2))

def preserve (z : State P A) : State P A := (z.1, z.2 + 1)

def advance (y : (A × Nat) × Saved P) : State P A :=
  ((y.2.1, y.1), y.2.2 + 1)

def ownedNextPlan : Algorithm (IndexedController.next (step f)) :=
  (Algorithm.branch (fun z : State P A => z.1.2.2 = 1) (Algorithm.act preserve)
    (((fetch copy).thenDo (a.first (Saved P))).map advance)).congr (by
      intro z
      unfold IndexedController.next step
      split <;> rfl)

def ownedBody :=
  Kernel.call (IndexedController.next (step f)) (ownedNextPlan copy f a).cost

theorem ownedExpansion :
    Kernel.Expansion (ownedBody copy f a) (ownedNextPlan copy f a).kernel 1 := by
  constructor
  intro x y k h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨_, i, hr, rfl, hi⟩ := (ownedNextPlan copy f a).correct x
  exact ⟨i, hr, by rw [Nat.one_mul]; omega⟩

variable [Inhabited A]

def ownedPlan : Algorithm (run f) :=
  IndexedController.plan start (fun x => x.2.1) (step f) (ownedNextPlan copy f a).cost Prod.snd

-- Sketch: Reserve the full callback even when a previous
-- success makes the current branch constant work.
theorem owned_cost_le (x : Input P) {unit : Nat}
    (h : ∀ i, 3 * x.2.2.1 + 12 + a.cost (argument x i) ≤ unit) :
    (ownedPlan copy f a).cost x ≤ x.2.1 * (copy.cost x.1 + unit) + 3 := by
  let fee := IndexedController.charge (step f) (ownedNextPlan copy f a).cost (start x)
  have hi (i : Nat) : fee i ≤ copy.cost x.1 + unit := by
    change 1 + max 1 (1 + (copy.cost x.1 + (x.2.2.1 + 1 + (2 * x.2.2.1 + 3))) +
      1 + a.cost (argument x i) + 1) + 2 ≤ _
    have := h i
    omega
  have aux (is : List Nat) : (is.map fee).sum ≤ is.length * (copy.cost x.1 + unit) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (hi i)
  have ht := aux (List.range x.2.1)
  rw [List.length_range] at ht
  exact Nat.add_le_add ht le_rfl

end Engine.FlagRetry
