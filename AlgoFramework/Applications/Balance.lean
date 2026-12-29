import Engine.Steps
open Engine

namespace Balance

def balanceStep (s : ℕ × ℕ) (job : ℕ) : ℕ × ℕ :=
  if s.1 ≤ s.2 then (s.1 + job, s.2) else (s.1, s.2 + job)

theorem balance (jobs : List ℕ) (limit : ℕ) (h : ∀ j ∈ jobs, j ≤ limit) :
    let s := jobs.foldl balanceStep (0, 0)
    s.1 ≤ s.2 + limit ∧ s.2 ≤ s.1 + limit := by
  prove_steps [balanceStep]

end Balance
