import Engine.Author
open Engine

namespace Ledger

def step (p : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  if x % 2 = 0 then (p.1 + x, p.2) else (p.1, p.2 + 1)

def ledger (xs : List ℕ) : ℕ × ℕ := xs.foldl step (0, 0)

theorem correct (xs : List ℕ) :
    ledger xs = ((xs.filter (fun x => x % 2 = 0)).sum,
      (xs.filter (fun x => x % 2 ≠ 0)).length) := by
  prove_steps [ledger, step]

end Ledger
