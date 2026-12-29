import Engine.Iteration

/-! Pure client. No IR, machine operations, range parameters or memory model.
LLM-generated, unreviewed. -/

namespace Recurrence
open Formalgo Engine

abbrev euclid : Iteration (ℕ × ℕ) ℕ :=
  ⟨Prod.snd, fun (a,b) => (b, a % b), Prod.fst⟩

def goal : IOSpec (ℕ × ℕ) ℕ := ⟨fun (a,b) y => y = a.gcd b⟩

private theorem step (a b : ℕ) : a.gcd b = b.gcd (a % b) := by
  rw [Nat.gcd_comm a, Nat.gcd_rec b, Nat.gcd_comm (a % b)]

private theorem halve {r b : ℕ} (hr : r ≠ 0) (h : r < b) : 2 * (b % r) < b := by
  by_cases h₂ : 2 * r ≤ b
  · have := Nat.mod_lt b (Nat.pos_of_ne_zero hr)
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_lt h)]
    have := Nat.mod_le (b-r) r
    omega

theorem correct : euclid.Solves goal (fun x => 2 * x.2.size) := by
  rintro ⟨a,b⟩
  suffices ∀ n a b : ℕ, b < 2^n →
      ∃ y k, euclid.Stops (a,b) y k ∧ k ≤ 2*n ∧ y.1 = a.gcd b from
    this _ a b (Nat.lt_size_self b)
  intro n
  induction n with
  | zero =>
    intro a b hb
    have : b = 0 := by simpa using hb
    subst b
    exact ⟨_,0,.done rfl,Nat.le_refl _, (Nat.gcd_zero_right _).symm⟩
  | succ n ih =>
    intro a b hb
    by_cases hz : b = 0
    · subst b
      exact ⟨_,0,.done rfl,Nat.zero_le _, (Nat.gcd_zero_right _).symm⟩
    rw [step a b]
    by_cases hr : a % b = 0
    · refine ⟨_,1,.step hz (.done hr), by omega, ?_⟩
      change b = b.gcd (a % b)
      simp [hr]
    have := halve hr (Nat.mod_lt a (Nat.pos_of_ne_zero hz))
    rw [Nat.pow_succ] at hb
    obtain ⟨y,k,hs,hk,hy⟩ := ih (a % b) (b % (a % b)) (by omega)
    exact ⟨y,k+2,.step hz (.step hr hs),by omega, hy.trans (step _ _).symm⟩
end Recurrence
