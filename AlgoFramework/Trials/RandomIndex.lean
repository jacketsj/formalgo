import CompilerLab.Coin
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open CompilerLab

namespace RandomIndex

def choose : ℕ → Coin (Option (Fin 3))
  | 0 => .done none
  | n + 1 => .flip (.flip (.done (some 0)) (.done (some 1)))
      (.flip (.done (some 2)) (choose n))

theorem bit_bound (n : ℕ) : (choose n).bits ≤ 2 * n := by
  induction n with
  | zero => simp [choose, Coin.bits]
  | succ n ih => simp only [choose, Coin.bits]; omega

def failure (x : Option (Fin 3)) (_ : ℕ) : ℚ := if x = none then 1 else 0

theorem failure_exact (n : ℕ) : (choose n).expect failure = (1 / 4 : ℚ) ^ n := by
  induction n with
  | zero => simp [choose, Coin.expect, failure]
  | succ n ih =>
    simp only [choose, Coin.expect, failure, Option.some_ne_none, if_false]
    change ((0 + 0) / 2 + (0 + (choose n).expect failure) / 2) / 2 = _
    rw [ih, pow_succ]
    ring

def hit (i : Fin 3) (x : Option (Fin 3)) (_ : ℕ) : ℚ := if x = some i then 1 else 0

theorem uniform (i : Fin 3) (n : ℕ) :
    (choose n).expect (hit i) = (1 - (1 / 4 : ℚ) ^ n) / 3 := by
  induction n with
  | zero => simp [choose, Coin.expect, hit]
  | succ n ih =>
    change ((hit i (some 0) 0 + hit i (some 1) 0) / 2 +
      (hit i (some 2) 0 + (choose n).expect (hit i)) / 2) / 2 = _
    rw [ih, pow_succ]
    have h : hit i (some 0) 0 + hit i (some 1) 0 + hit i (some 2) 0 = 1 := by
      fin_cases i <;> norm_num [hit] <;> decide
    calc
      _ = ((hit i (some 0) 0 + hit i (some 1) 0 + hit i (some 2) 0) +
        (1 - (1 / 4 : ℚ) ^ n) / 3) / 4 := by ring
      _ = _ := by rw [h]; ring

end RandomIndex
