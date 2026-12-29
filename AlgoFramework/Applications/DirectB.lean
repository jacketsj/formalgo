import Engine.Rules

namespace DirectB

def charge (state : ℕ × ℕ) (price : ℕ) : ℕ × ℕ :=
  if price ≤ state.1 then (state.1 - price, state.2 + price)
  else (0, state.2 + state.1)

theorem exact_total (balance : ℕ) (prices : List ℕ) :
    prices.foldl charge (balance,0) = (balance - prices.sum, min balance prices.sum) := by
  have fold (prices : List ℕ) (balance paid : ℕ) :
      prices.foldl charge (balance, paid) =
        (balance - prices.sum, paid + min balance prices.sum) := by
    induction prices generalizing balance paid with
    | nil => simp
    | cons price prices ih =>
      simp only [List.foldl_cons, List.sum_cons, charge]
      split <;> rw [ih] <;> apply Prod.ext <;>
        simp only [Nat.min_def] <;>
        (repeat' split) <;> omega
  simpa using fold prices balance 0

end DirectB
