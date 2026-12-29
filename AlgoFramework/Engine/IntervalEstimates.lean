import Engine.FirstHit
import Engine.IntervalRate
import Engine.Likely

/-! Interval probabilities directly from integer estimates. A block may
be longer than the range of the first draw. This allows a proof to use
scaled or rounded data without converting each estimate to a field. -/
namespace Engine.Independent.Law

variable {n D : Nat} [NeZero n] [NeZero D]

/-- Test an independently sampled pair against a vector of thresholds. -/
def below (f : Fin n → Nat) (x : Fin n × Fin D) : Prop := x.2.val < f x.1

instance decideBelow (f : Fin n → Nat) : DecidablePred (below (D := D) f) :=
  fun x => inferInstanceAs (Decidable (x.2.val < f x.1))

abbrev pairs (n D : Nat) [NeZero n] [NeZero D] :=
  (uniform (Fin n)).product (uniform (Fin D))

theorem interval_hit (f : Fin n → Nat) (bound : ∀ i, f i ≤ D) (k l : Nat)
    (mass : D ≤ k * ∑ i, f i) :
    (pairs n D).Likely (k * n * l) (1 / 2^l) (fun xs => 0 < hits (below f) xs) := by
  apply likely_hit
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [Nat.cast_mul, mul_assoc]
  change 1 ≤ (k : ℚ) * ((n : ℚ) * (pairs n D).event (fun z => z.2.val < f z.1))
  rw [uniform_interval_rate f bound, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast mass

theorem interval_few (f : Fin n → Nat) (bound : ∀ i, f i ≤ D) (k l b : Nat)
    (mass : k * (∑ i, f i) ≤ b * D) :
    (pairs n D).Likely (k * n * l) (1 / 2^l)
      (fun xs => hits (below f) xs < 2 * (b * l) + l) := by
  apply likely_few
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_right_comm, mul_assoc (k : ℚ) n]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (k : ℚ) * ((n : ℚ) * (pairs n D).event (fun z => z.2.val < f z.1)) ≤ b
  rw [uniform_interval_rate f bound, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast mass

/-- The first draw under a larger threshold may witness any property
of the tape if it is also below the smaller threshold. -/
theorem interval_first (f g : Fin n → Nat) (bound : ∀ i, g i ≤ D)
    (sub : ∀ i, f i ≤ g i) (a b : Nat) (hb : 0 < b)
    (enough : a * D ≤ b * ∑ i, f i) (limited : (∑ i, g i) ≤ D)
    {P : List (Fin n × Fin D) → Prop}
    (win : ∀ xs, xs.length = n → ∀ x, below f x → FirstHit (below g) x xs → P xs) :
    (a : ℚ) / b / 2 ≤ (pairs n D).probability n P := by
  have hD := Nat.pos_of_ne_zero (NeZero.ne D)
  refine first_witness (pairs n D) n (below f) (below g)
    (fun x hx => Nat.lt_of_lt_of_le hx (sub x.1)) win _ ?_ ?_
  · rw [show (n : ℚ) * (pairs n D).event (below f) = _ from
      uniform_interval_rate f (fun i => (sub i).trans (bound i))]
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (b : ℚ)]
    exact_mod_cast enough
  · rw [show (n : ℚ) * (pairs n D).event (below g) = _ from uniform_interval_rate g bound]
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast limited

variable {Ω : Type*} [Fintype Ω] {d : Law Ω} {e r : ℚ} {t : Nat} {P Q : List Ω → Prop}

/-- State the final event and confidence in the goal. Only the
deterministic implication has to mention the actual output. -/
theorem Likely.conclude (h : d.Likely t e P) (price : r ≤ 1 - e)
    (step : ∀ xs, xs.length = t → P xs → Q xs) : r ≤ d.probability t Q :=
  price.trans (h.mono step).probability

end Engine.Independent.Law
