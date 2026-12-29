import Engine.Algorithm
import Engine.RecursivePlan
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Binary long division. Descend by doubling a positive divisor while
it fits in the dividend, then reconstruct one quotient bit per frame.
The executable arithmetic uses comparisons and bounded subtraction. -/

namespace Engine.Library

private abbrev DivisionInput := Nat × Nat

private def divisionResult (x : DivisionInput) : Nat × Nat :=
  (x.1 / x.2, x.1 % x.2)

private def divisionDone (x : DivisionInput) : Prop :=
  x.2 = 0 ∨ x.1 - x.2 < x.2

private def divisionBase (x : DivisionInput) : Nat × Nat :=
  if x.2 = 0 ∨ x.1 < x.2 then (0, x.1) else (1, x.1 - x.2)

private def divisionChild (x : DivisionInput) : DivisionInput :=
  (x.1, x.1 - (x.1 - x.2 - x.2))

private def divisionCombine (x : DivisionInput) (y : Nat × Nat) : Nat × Nat :=
  let q := x.1 - (x.1 - y.1 - y.1)
  if x.2 ≤ y.2 then (q + 1, y.2 - x.2) else (q, y.2)

private def divisionRecursion : Recursion DivisionInput DivisionInput (Nat × Nat) where
  done := divisionDone
  base := divisionBase
  child := divisionChild
  save := id
  combine := divisionCombine

private theorem divisionBase_eq (x : DivisionInput) (h : divisionDone x) :
    divisionResult x = divisionBase x := by
  obtain ⟨n, d⟩ := x
  change d = 0 ∨ n - d < d at h
  by_cases hz : d = 0
  · subst d
    simp [divisionResult, divisionBase]
  by_cases ht : n < d
  · simp [divisionResult, divisionBase, ht, hz, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
  · have hp : 0 < d := by omega
    have he := (Nat.div_mod_unique (a := n) (b := d) (c := n - d) (d := 1) hp).2
      ⟨by omega, by omega⟩
    simp [divisionResult, divisionBase, hz, ht, he.1, he.2]

private theorem divisionStep_eq (x : DivisionInput) (h : ¬ divisionDone x) :
    divisionResult x = divisionCombine x (divisionResult (divisionChild x)) := by
  obtain ⟨n, d⟩ := x
  change ¬ (d = 0 ∨ n - d < d) at h
  have hp : 0 < d := by omega
  have hd : n - (n - d - d) = d * 2 := by omega
  simp only [divisionResult, divisionCombine, divisionChild, hd]
  let q := n / (d * 2)
  let r := n % (d * 2)
  change (n / d, n % d) = if d ≤ r then (n - (n - q - q) + 1, r - d) else (n - (n - q - q), r)
  have hr : r < d * 2 := Nat.mod_lt _ (by omega)
  have he : r + (d * 2) * q = n := Nat.mod_add_div _ _
  have hle : 2 * q ≤ n := by
    have hm := Nat.mul_le_mul_right (2 * q) (show 1 ≤ d by omega)
    nlinarith
  have hq : n - (n - q - q) = 2 * q := by omega
  rw [hq]
  by_cases ht : d ≤ r
  · rw [if_pos ht]
    have hu := (Nat.div_mod_unique (a := n) (b := d) (c := r - d) (d := 2 * q + 1) hp).2
      ⟨by have hs : r - d + d = r := Nat.sub_add_cancel ht; nlinarith, by omega⟩
    exact Prod.ext hu.1 hu.2
  · rw [if_neg ht]
    have hu := (Nat.div_mod_unique (a := n) (b := d) (c := r) (d := 2 * q) hp).2
      ⟨by nlinarith, by omega⟩
    exact Prod.ext hu.1 hu.2

private def divisionRank (x : DivisionInput) : Nat := Nat.log2 (x.1 / x.2)

private theorem divisionRank_drop (x : DivisionInput) (h : ¬ divisionDone x) :
    divisionRank (divisionChild x) < divisionRank x := by
  obtain ⟨n, d⟩ := x
  change ¬ (d = 0 ∨ n - d < d) at h
  have hp : 0 < d := by omega
  have hd : n - (n - d - d) = d * 2 := by omega
  have hq : 2 ≤ n / d := (Nat.le_div_iff_mul_le hp).2 (by omega)
  simp only [divisionRank, divisionChild, hd, ← Nat.div_div_eq_div_mul]
  rw [Nat.log2_def (n / d), if_pos hq]
  omega

private theorem divisionSolved :
    divisionRecursion.Solves (fun _ => True) divisionResult divisionRank where
  base_eq x _ := divisionBase_eq x
  step_eq x _ := divisionStep_eq x
  child_valid _ _ _ := trivial
  drop x _ := divisionRank_drop x

/-- The simultaneous natural quotient and remainder. For divisor zero the
result is `(0, n)`, as in Lean's natural division and remainder. -/
def divMod : Algorithm (fun x : Nat × Nat => (x.1 / x.2, x.1 % x.2)) where
  kernel := divisionRecursion.plan
  cost x := 4 * divisionRank x + 5
  correct x := divisionSolved.meets (a := x) trivial

/-- The natural quotient using binary long division. -/
def quotient : Algorithm (fun x : Nat × Nat => x.1 / x.2) := divMod.map Prod.fst

/-- The natural remainder using binary long division. -/
def remainder : Algorithm (fun x : Nat × Nat => x.1 % x.2) := divMod.map Prod.snd

@[simp] theorem divMod_cost (n d : Nat) :
    divMod.cost (n, d) = 4 * Nat.log2 (n / d) + 5 := rfl

@[simp] theorem quotient_cost (n d : Nat) :
    quotient.cost (n, d) = 4 * Nat.log2 (n / d) + 6 := rfl

@[simp] theorem remainder_cost (n d : Nat) :
    remainder.cost (n, d) = 4 * Nat.log2 (n / d) + 6 := rfl

private theorem divisionLog_le (n d : Nat) :
    Nat.log2 (n / d) ≤ Nat.log2 n - Nat.log2 d := by
  by_cases hq : n / d = 0
  · simp [hq]
  have hn : n ≠ 0 := by
    intro he
    subst n
    simp at hq
  have hd : d ≠ 0 := by
    intro he
    subst d
    simp at hq
  have hmul : 2 ^ (Nat.log2 (n / d) + Nat.log2 d) ≤ n := by
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul (Nat.log2_self_le hq) (Nat.log2_self_le hd)).trans
      (Nat.div_mul_le_self n d)
  have hlog := (Nat.le_log2 hn).2 hmul
  omega

/-- The number of descent levels is bounded by the difference in binary
logarithms of the dividend and divisor. -/
theorem divMod_cost_le (n d : Nat) :
    divMod.cost (n, d) ≤ 4 * (Nat.log2 n - Nat.log2 d) + 5 := by
  rw [divMod_cost]
  have h := divisionLog_le n d
  omega

theorem quotient_cost_le (n d : Nat) :
    quotient.cost (n, d) ≤ 4 * (Nat.log2 n - Nat.log2 d) + 6 := by
  rw [quotient_cost]
  have h := divisionLog_le n d
  omega

theorem remainder_cost_le (n d : Nat) :
    remainder.cost (n, d) ≤ 4 * (Nat.log2 n - Nat.log2 d) + 6 := by
  rw [remainder_cost]
  have h := divisionLog_le n d
  omega

end Engine.Library
