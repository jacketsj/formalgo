import Engine.Visits
import Engine.FinitePairing

/-! Interpret visit counts as finite vectors and their weighted totals
as finite pairings. -/

namespace Engine.Visits

open scoped BigOperators
open FinitePairing

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] (x : Nat → ι) (t : Nat)

/-- Each visit contributes exactly one unit to the total count. -/
theorem total_visits : total (count x t) = t := total_count x t

/-- Pair visit counts with the weights of the visited coordinates. -/
theorem pair_count (f : ι → Nat) : pair (count x t) f = ∑ k ∈ Finset.range t, f (x k) :=
  sum_count_mul x t f

/-- The reverse pairing gives the same weighted sum. -/
theorem count_pair (f : ι → Nat) : pair f (count x t) = ∑ k ∈ Finset.range t, f (x k) := by
  simpa only [pair, Nat.mul_comm] using pair_count x t f

/-- Each row product with visit counts sums its entries along the history. -/
theorem mulVec_count (a : κ → ι → Nat) (i : κ) :
    mulVec a (count x t) i = ∑ k ∈ Finset.range t, a i (x k) :=
  count_pair x t (a i)

omit [Fintype ι] in
/-- A pointwise increment history agrees with the finite visit-count function. -/
theorem history_pointwise (c : Nat → ι → Nat) (zero : ∀ i, c 0 i = 0)
    (step : ∀ k < t, ∀ i, c (k + 1) i = c k i + if x k = i then 1 else 0) :
    c t = count x t :=
  funext (history_count x c t zero step)

omit [Fintype ι] in
/-- The same correspondence when each increment is written as a functional update. -/
theorem history_eq (c : Nat → ι → Nat) (zero : ∀ i, c 0 i = 0)
    (step : ∀ k < t, c (k + 1) = Function.update (c k) (x k) (c k (x k) + 1)) :
    c t = count x t := by
  apply history_pointwise x t c zero
  intro k hk i
  rw [step k hk]
  by_cases hi : i = x k
  · subst i
    simp
  · simp [Function.update_of_ne hi, Ne.symm hi]

end Engine.Visits
