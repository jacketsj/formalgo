import Engine.Author

open Engine

namespace Recent

def cache : Rule := fun _ payload s =>
  if s.size < 2 then (0, s)
  else if payload = 0 then (0, s)
  else if payload = s 0 then (1, s)
  else if payload = s 1 then (1, (s.set 0 payload).set 1 (s 0))
  else (0, (s.set 0 payload).set 1 (s 0))

def start (n : ℕ) : Option (ℕ × ℕ) :=
  if n < 2 then none else some (0, 0)

def step (_ payload : ℕ) (entries : Option (ℕ × ℕ)) :
    ℕ × Option (ℕ × ℕ) :=
  match entries with
  | none => (0, none)
  | some (recent, older) =>
    if payload = 0 then (0, entries)
    else
      (if payload = recent ∨ payload = older then 1 else 0,
       if payload = recent then entries else some (payload, recent))

theorem correct : cache.Implements start step := by
  model_by (fun s => if s.size < 2 then none else some (s 0, s 1))
    with [cache, start, step]

derive_machine fast from correct.refines

end Recent
