import Engine.History
import Mathlib.Data.Nat.Size

/-! A natural-valued quantity decreasing by a fixed fractional amount
per step must vanish after logarithmically many blocks of steps. -/

namespace Engine.History

/-- A discrete contraction with positive denominator `k`. -/
structure Contracts (v : Nat → Nat) (k : Nat) : Prop where
  positive : 0 < k
  step : ∀ t, v t + k * v (t + 1) ≤ k * v t

namespace Contracts

/-- A local contraction induces the same contraction along a history. -/
theorem observe {S : Type*} (next : S → S) (init : S) (value : S → Nat)
    {k : Nat} (hk : 0 < k) (step : ∀ s, value s + k * value (next s) ≤ k * value s) :
    Contracts (fun t => value (atStep next init t)) k :=
  ⟨hk, fun t => by simpa only [atStep_succ] using step (atStep next init t)⟩

variable {v : Nat → Nat} {k : Nat} (h : Contracts v k)
include h

/-- Contraction never increases the value. -/
theorem antitone : Antitone v := by
  apply antitone_nat_of_succ_le
  intro t
  apply Nat.le_of_mul_le_mul_left _ h.positive
  have hs := h.step t
  omega

/-- Each of the `k` successive decrements pays for the last value, so a
block of `k` steps decreases the original value by at least half. -/
theorem half (t : Nat) : 2 * v (t + k) ≤ v t := by
  have accum (m : Nat) : k * v (t + m) + m * v (t + m) ≤ k * v t := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hs := h.step (t + m)
      have he : t + m + 1 = t + (m + 1) := by omega
      rw [he] at hs
      have hm := Nat.mul_le_mul_left m (h.antitone (show t + m ≤ t + (m + 1) by omega))
      have hc : k * v (t + (m + 1)) + (m + 1) * v (t + (m + 1)) ≤
          k * v (t + m) + m * v (t + m) := by
        rw [Nat.add_mul, Nat.one_mul]
        have hv := h.antitone (show t + m ≤ t + (m + 1) by omega)
        omega
      exact hc.trans ih
  apply Nat.le_of_mul_le_mul_left _ h.positive
  rw [Nat.mul_left_comm k 2]
  have hk := accum k
  omega

/-- Repeating the halving bound gives one factor of two per full block. -/
theorem blocks (b : Nat) : 2 ^ b * v (k * b) ≤ v 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hb := Nat.mul_le_mul_left (2 ^ b) (h.half (k * b))
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.mul_succ] at hb
    exact hb.trans ih

/-- Once the number of completed blocks exceeds the binary logarithm of
an initial upper bound, the natural-valued history has reached zero. -/
theorem zero_of_le {upper t : Nat} (start : v 0 ≤ upper)
    (enough : k * (Nat.log2 upper + 1) ≤ t) : v t = 0 := by
  let b := Nat.log2 upper + 1
  have hb := (h.blocks b).trans start
  have hz : v (k * b) = 0 := by
    by_contra hn
    have hmul := Nat.mul_le_mul_left (2 ^ b) (Nat.pos_of_ne_zero hn)
    rw [Nat.mul_one] at hmul
    have hlt : upper < 2 ^ b := Nat.lt_log2_self
    omega
  have ht := h.antitone enough
  exact Nat.eq_zero_of_le_zero (ht.trans_eq hz)

end Contracts
end Engine.History
