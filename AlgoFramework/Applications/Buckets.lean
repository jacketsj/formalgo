import Engine.Steps
open Engine

namespace Buckets

def buckets (p : ℕ → Bool) (xs : List ℕ) : List ℕ × List ℕ :=
  xs.foldl (fun s x => if p x then (x :: s.1, s.2) else (s.1, x :: s.2)) ([], [])

theorem buckets_correct (p : ℕ → Bool) (xs : List ℕ) :
    buckets p xs = ((xs.filter p).reverse, (xs.filter (fun x => !p x)).reverse) := by
  prove_steps [buckets]

end Buckets
