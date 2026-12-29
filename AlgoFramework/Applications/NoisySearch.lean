import Engine.Probability

namespace NoisySearch

open Engine
open scoped ENNReal

private def nextLower (rounds lower : Nat) (below : Bool) : Nat :=
  if below then lower else lower + 2 ^ rounds

/-- Every call asks whether the hidden value lies below the midpoint.
The reply selects the lower endpoint for the next round. -/
def search : Nat → Nat → Method (fun _ : Nat => Bool) Nat
  | 0, lower => .done lower
  | rounds + 1, lower =>
      .call (lower + 2 ^ rounds) fun below =>
        search rounds (nextLower rounds lower below)

/-- The output distribution under a provider of noisy answers. -/
noncomputable def distribution (oracle : Nat → PMF Bool) (rounds lower : Nat) : PMF Nat :=
  (search rounds lower).interpret oracle

/-- Charging one unit per query gives exactly the stated number of rounds
for every choice of replies. -/
theorem query_count (rounds lower : Nat) :
    (search rounds lower).Accounts (fun _ => 1) (fun _ queries => queries = rounds) := by
  induction rounds generalizing lower with
  | zero => rfl
  | succ rounds ih =>
    change ∀ below : Bool, (search rounds (nextLower rounds lower below)).Accounts
      (fun _ => 1) (fun _ queries => 1 + queries = rounds + 1)
    intro below
    exact (ih (nextLower rounds lower below)).weaken fun _ _ h => by omega

/-- The probability of returning a value different from the hidden value
is at most the number of rounds times the per-query error bound. -/
theorem error_le (oracle : Nat → PMF Bool) (hidden : Nat) (δ : ℝ≥0∞)
    (accurate : ∀ pivot, Almost (oracle pivot) (fun below => below = decide (hidden < pivot)) δ)
    (rounds lower : Nat) (lo : lower ≤ hidden) (hi : hidden < lower + 2 ^ rounds) :
    Almost (distribution oracle rounds lower) (fun answer => answer = hidden)
      ((rounds : ℝ≥0∞) * δ) := by
  induction rounds generalizing lower with
  | zero =>
    have correct : (search 0 lower).Ensures (fun answer => answer = hidden) := by
      change lower = hidden
      simp only [pow_zero] at hi
      omega
    simpa only [distribution, Nat.cast_zero, zero_mul] using correct.random oracle
  | succ rounds ih =>
    have accumulated : δ + (rounds : ℝ≥0∞) * δ = ((rounds + 1 : Nat) : ℝ≥0∞) * δ := by
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_comm _ _
    have split : 2 ^ (rounds + 1) = 2 ^ rounds + 2 ^ rounds := by
      rw [pow_succ, Nat.mul_two]
    rw [split] at hi
    rw [← accumulated]
    change Almost (oracle (lower + 2 ^ rounds) >>= fun below =>
      distribution oracle rounds (nextLower rounds lower below))
      (fun answer => answer = hidden) (δ + (rounds : ℝ≥0∞) * δ)
    apply (accurate (lower + 2 ^ rounds)).bind
    intro below _ correct
    subst below
    apply ih
    all_goals
      by_cases left : hidden < lower + 2 ^ rounds
      · simp [nextLower, left] <;> omega
      · (simp [nextLower, left]; omega)

end NoisySearch
