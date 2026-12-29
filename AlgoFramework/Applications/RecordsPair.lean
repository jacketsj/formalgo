import Engine.Author

open Engine

namespace RecordsPair

def impl : Rule := fun _ payload s =>
  if s.size < 2 then (0, s)
  else if s 0 < payload then
    if s 1 < s 0 then (s 1, (s.set 0 payload).set 1 (s 0))
    else (s 1, s.set 0 payload)
  else if s 1 < payload then (s 1, s.set 1 payload)
  else (s 1, s)

def start (capacity : ℕ) : Option (ℕ × ℕ) :=
  if capacity < 2 then none else some (0, 0)

def step (_ payload : ℕ) : Option (ℕ × ℕ) → ℕ × Option (ℕ × ℕ)
  | none => (0, none)
  | some (largest, second) =>
    (second, some (max largest payload, max second (min largest payload)))

theorem correct : impl.Implements start step := by
  model_by (fun s => if s.size < 2 then none else some (s 0, s 1)) with [impl, start, step]

derive_machine fast from correct.refines

end RecordsPair
