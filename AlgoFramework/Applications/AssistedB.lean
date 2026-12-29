import Engine.Steps

namespace AssistedB
open Engine

def charge (state : ℕ × ℕ) (price : ℕ) : ℕ × ℕ :=
  if price ≤ state.1 then (state.1 - price, state.2 + price)
  else (0, state.2 + state.1)

theorem exact_total (balance : ℕ) (prices : List ℕ) :
    prices.foldl charge (balance,0) = (balance - prices.sum, min balance prices.sum) := by
  by_prefix prices with [charge]

end AssistedB
