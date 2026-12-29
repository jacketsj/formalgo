import Engine.ChainBounds
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-! Geometric bounds for natural quantities along chains. -/

namespace Engine.ChainBounds

variable {A : Type*}

/-- A chain of weights decreasing by at least a factor of two has total
weight at most twice an upper bound on its first weight. -/
theorem sum_halving (w : A → Nat) {xs : List A} {M : Nat}
    (chain : xs.IsChain (fun a b => w b + w b ≤ w a))
    (cap : ∀ a ∈ xs.head?, w a ≤ M) :
    (xs.map w).sum ≤ M + M := by
  induction xs generalizing M with
  | nil => simp
  | cons a rest ih =>
    have ha := cap a (by simp)
    have hc := List.isChain_cons.mp chain
    have ht := ih (M := w a / 2) hc.2 (by
      intro b hb
      have hab := hc.1 b hb
      omega)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Dividing a fixed bound by successive positive, doubling spans gives
a geometrically decreasing sum. -/
theorem sum_div (span : A → Nat) (M : Nat) {xs : List A}
    (chain : xs.IsChain (fun a b => span a + span a ≤ span b))
    (pos : ∀ a ∈ xs, 0 < span a) :
    (xs.map (fun a => M / span a)).sum ≤ M + M := by
  apply sum_halving
  · apply chain.imp_of_mem_imp
    intro a b ha _ hab
    apply (Nat.le_div_iff_mul_le (pos a ha)).mpr
    calc
      (M / span b + M / span b) * span a =
          (M / span b) * (span a + span a) := by rw [Nat.add_mul, Nat.mul_add]
      _ ≤ (M / span b) * span b := Nat.mul_le_mul_left _ hab
      _ ≤ M := Nat.div_mul_le_self _ _
  · intro a _
    exact Nat.div_le_self _ _

/-- The same geometric bound applies when each numerator is individually
bounded by the fixed allowance. -/
theorem sum_div_le (span value : A → Nat) (M : Nat) {xs : List A}
    (chain : xs.IsChain (fun a b => span a + span a ≤ span b))
    (pos : ∀ a ∈ xs, 0 < span a) (bound : ∀ a ∈ xs, value a ≤ M) :
    (xs.map (fun a => value a / span a)).sum ≤ M + M := by
  refine le_trans ?_ (sum_div span M chain pos)
  exact List.sum_le_sum (fun a ha => Nat.div_le_div_right (bound a ha))

/-- Moving at least one positive spacing increases the integral quotient
by at least one. -/
theorem div_progress {d a b : Nat} (pos : 0 < d) (move : a + d ≤ b) :
    a / d + 1 ≤ b / d := by
  rw [← Nat.add_div_left a pos]
  exact Nat.div_le_div_right (by omega)

end Engine.ChainBounds

