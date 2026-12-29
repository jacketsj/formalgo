import Engine.Author

open Engine

namespace Intervals

abbrev Interval := ℕ × ℕ
abbrev State := ℕ × Interval

def start (capacity : ℕ) : State := (capacity, (0, 0))

def intersects (left right : Interval) : Prop :=
  max left.1 right.1 ≤ min left.2 right.2

instance (left right : Interval) : Decidable (intersects left right) :=
  inferInstanceAs (Decidable (max left.1 right.1 ≤ min left.2 right.2))

def step (key payload : ℕ) (state : State) : ℕ × State :=
  let current := (key, payload)
  (if 2 ≤ state.1 ∧ intersects current state.2 then 1 else 0, (state.1, current))

def impl : Rule := fun key payload s =>
  let hit := if 2 ≤ s.size then
    if key ≤ payload ∧ s 0 ≤ s 1 ∧ key ≤ s 1 ∧ s 0 ≤ payload then 1 else 0
    else 0
  (hit, (s.set 0 key).set 1 payload)

theorem correct : impl.Implements start step := by
  relate_by (fun n s a =>
    s.size = n ∧ a.1 = n ∧ (2 ≤ n → a.2 = (s 0, s 1)))
    with [impl, start, step, intersects]

derive_machine fast from correct.refines

end Intervals
