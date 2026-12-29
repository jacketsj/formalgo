import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cache refresh accounting

LLM-generated; not checked by a human.

The sum of absolute cache errors bounds how many heap pops can be charged to a bounded
amount of movement. The model also permits forced refreshes.
-/

open scoped BigOperators

namespace FlowRefreshAudit

/-- Each charged pop resets an entry whose error has reached the threshold. If the values
move by at most `δ * B` in total at each step, the number of charged pops is at most `T * B`. -/
theorem card_pops_le {J : Type*} [Fintype J]
    (T B : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (θ cache : ℕ → J → ℝ) (pops : ℕ → Finset J)
    (hinit : ∀ j, cache 0 j = θ 0 j)
    (hcache : ∀ k < T, ∀ j, cache (k + 1) j = cache k j ∨ cache (k + 1) j = θ (k + 1) j)
    (hpop : ∀ k < T, ∀ j ∈ pops k,
      cache (k + 1) j = θ (k + 1) j ∧ δ ≤ |θ (k + 1) j - cache k j|)
    (hmove : ∀ k < T, (∑ j, |θ (k + 1) j - θ k j|) ≤ δ * (B : ℝ)) :
    (∑ k ∈ Finset.range T, (pops k).card) ≤ T * B := by
  classical
  let potential (k : ℕ) := ∑ j, |θ k j - cache k j|
  have hzero : potential 0 = 0 := by simp [potential, hinit]
  have hnonneg (k : ℕ) : 0 ≤ potential k :=
    Finset.sum_nonneg (fun j _ => abs_nonneg (θ k j - cache k j))
  have hstep (k : ℕ) (hk : k < T) :
      potential (k + 1) + δ * ((pops k).card : ℝ) ≤ potential k + δ * (B : ℝ) := by
    have hentry (j : J) :
        |θ (k + 1) j - cache (k + 1) j| + (if j ∈ pops k then δ else 0) ≤
          |θ k j - cache k j| + |θ (k + 1) j - θ k j| := by
      have htriangle :
          |θ (k + 1) j - cache k j| ≤ |θ k j - cache k j| + |θ (k + 1) j - θ k j| := by
        calc
          |θ (k + 1) j - cache k j| = |(θ (k + 1) j - θ k j) + (θ k j - cache k j)| := by
            rw [sub_add_sub_cancel]
          _ ≤ |θ (k + 1) j - θ k j| + |θ k j - cache k j| := abs_add_le _ _
          _ = _ := add_comm _ _
      by_cases hp : j ∈ pops k
      · obtain ⟨hreset, hthreshold⟩ := hpop k hk j hp
        simpa [hreset, hp] using le_trans hthreshold htriangle
      · rcases hcache k hk j with hstay | hreset
        · simpa [hstay, hp] using htriangle
        · simp only [hreset, hp, sub_self, abs_zero, if_false, add_zero]
          exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hentry j)
    have hcount : (∑ j, if j ∈ pops k then δ else 0) = δ * ((pops k).card : ℝ) := by
      simp [nsmul_eq_mul, mul_comm]
    simp only [Finset.sum_add_distrib, hcount] at hsum
    exact le_trans hsum (add_le_add le_rfl (hmove k hk))
  have hprefix (n : ℕ) (hn : n ≤ T) :
      potential n + δ * (∑ k ∈ Finset.range n, ((pops k).card : ℝ)) ≤
        (n : ℝ) * (δ * (B : ℝ)) := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
        have hnT : n < T := by omega
        have hprev := ih (Nat.le_of_lt hnT)
        have hnext := hstep n hnT
        simp only [Finset.sum_range_succ, Nat.cast_succ, mul_add, add_mul, one_mul]
        linarith
  have htotal := hprefix T le_rfl
  have hcount : δ * (∑ k ∈ Finset.range T, ((pops k).card : ℝ)) ≤ δ * ((T : ℝ) * (B : ℝ)) := by
    calc
      _ ≤ (T : ℝ) * (δ * (B : ℝ)) := le_trans (le_add_of_nonneg_left (hnonneg T)) htotal
      _ = _ := mul_left_comm _ _ _
  have hnat : ((∑ k ∈ Finset.range T, (pops k).card : ℕ) : ℝ) ≤ ((T * B : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul] using le_of_mul_le_mul_left hcount hδ
  exact_mod_cast hnat

end FlowRefreshAudit
