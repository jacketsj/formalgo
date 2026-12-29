import Engine.Algorithm
import Mathlib.Data.Nat.Log

/-! Compute the binary logarithm with a doubling loop. Subtraction from
the original input bounds the arithmetic in each guarded iteration. -/

namespace Engine.Library

private abbrev LogState := Nat × Nat × Nat

private def logStart (n : Nat) : LogState := (n, 1, 0)

private def logGuard (s : LogState) : Prop := s.2.1 ≤ s.1 - s.2.1

private def logNext (s : LogState) : LogState :=
  (s.1, s.1 - (s.1 - s.2.1 - s.2.1), s.2.2 + 1)

private def logInvariant (n : Nat) (s : LogState) : Prop :=
  s.1 = n ∧ s.2.1 = 2 ^ s.2.2 ∧ s.2.2 ≤ Nat.log2 n

private theorem logAdvance (n : Nat) (s : LogState)
    (hs : logInvariant n s) (hg : logGuard s) :
    logInvariant n (logNext s) ∧
      Nat.log2 n - (logNext s).2.2 < Nat.log2 n - s.2.2 := by
  obtain ⟨m, i, k⟩ := s
  obtain ⟨hm, hi, hk⟩ := hs
  change m = n at hm
  subst m
  change i = 2 ^ k at hi
  change i ≤ n - i at hg
  have hipos : 0 < i := hi.symm ▸ Nat.pow_pos (by decide)
  have hn : n ≠ 0 := by omega
  have hnext : n - (n - i - i) = 2 ^ (k + 1) := by
    rw [Nat.pow_succ, ← hi]
    omega
  have hbound : k + 1 ≤ Nat.log2 n :=
    (Nat.le_log2 hn).2 (by rw [← hnext]; omega)
  refine ⟨⟨rfl, hnext, hbound⟩, ?_⟩
  change Nat.log2 n - (k + 1) < Nat.log2 n - k
  omega

private theorem logFinish (n : Nat) (s : LogState)
    (hs : logInvariant n s) (hg : ¬ logGuard s) : s.2.2 = Nat.log2 n := by
  obtain ⟨m, i, k⟩ := s
  obtain ⟨hm, hi, hk⟩ := hs
  change m = n at hm
  subst m
  change i = 2 ^ k at hi
  change k ≤ Nat.log2 n at hk
  change ¬ i ≤ n - i at hg
  change k = Nat.log2 n
  by_cases hn : n = 0
  · subst n
    simpa using hk
  · symm
    apply (Nat.log2_eq_iff hn).2
    constructor
    · exact (Nat.le_log2 hn).1 hk
    · rw [Nat.pow_succ, ← hi]
      omega

/-- The floor of the binary logarithm, with the same zero convention as
`Nat.log2`. Each iteration advances one exponent using guarded arithmetic. -/
def log2 : Algorithm Nat.log2 where
  kernel := ((Kernel.loop logGuard (Kernel.act logNext)).prepare logStart).map
    (fun s => s.2.2)
  cost n := 2 * Nat.log2 n + 3
  correct := by
    intro n
    have initial : logInvariant n (logStart n) := ⟨rfl, rfl, Nat.zero_le _⟩
    have work := Kernel.meets_rank_loop (g := logGuard) logNext (logInvariant n)
      (fun s => Nat.log2 n - s.2.2) (logAdvance n) initial
    refine ((work.prepare logStart).map (fun s => s.2.2)
      (fun s hs => logFinish n s hs.1 hs.2)).weaken (fun _ h => h) ?_
    change 1 + (2 * (Nat.log2 n - 0) + 1) + 1 ≤ 2 * Nat.log2 n + 3
    omega

/-- The same binary logarithm algorithm for the general natural logarithm
specialized to base two. -/
def logTwo : Algorithm (Nat.log 2) :=
  log2.congr (fun _ => Nat.log2_eq_log_two)

@[simp] theorem logTwo_cost (n : Nat) : logTwo.cost n = log2.cost n := rfl

end Engine.Library
