import Engine.Rules

namespace DirectA

def charge (state : ℕ × ℕ) (price : ℕ) : ℕ × ℕ :=
  if price ≤ state.1 then (state.1 - price, state.2 + price)
  else (0, state.2 + state.1)

theorem exact_total (balance : ℕ) (prices : List ℕ) :
    prices.foldl charge (balance,0) = (balance - prices.sum, min balance prices.sum) := by
  have aux (xs : List ℕ) (b paid : ℕ) :
      xs.foldl charge (b, paid) = (b - xs.sum, paid + min b xs.sum) := by
    induction xs generalizing b paid with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.sum_cons]
      by_cases h : x ≤ b
      · simp only [charge, h, ↓reduceIte, ih]
        congr 1 <;> omega
      · simp only [charge, h, ↓reduceIte, ih]
        congr 1 <;> omega
  simpa using aux prices balance 0

end DirectA
