import BlockFlow.Gen.BinaryRounding.EulerPass

/-!
# G6b: binary rounding of an exact dyadic numerator

Repeat the charged Euler pass once per denominator bit. The
integer box and inflow are scaled down by two at each step.
The cost stays below the input's dyadic linear objective.
-/

namespace BlockFlow.Gen.BinaryRounding

open Engine Engine.Library Finset

variable {n m : ℕ}

/-- Executable binary rounding with the given denominator exponent. -/
def roundBitsPlan (x : Euler.Input n m) (cost : Vector ℤ m) :
    ℕ → Vector ℤ m → Charged (Vector ℤ m)
  | 0, N => Charged.free N
  | b + 1, N => (Charged.pay 1 N).thenDo fun v =>
      (roundPassPlan x cost v).thenDo (roundBitsPlan x cost b)

/-- Linear work per denominator bit. -/
-- Sketch: Induct over the number of passes and apply the uniform pass bound.
theorem roundBitsPlan_cost (x : Euler.Input n m) (cost : Vector ℤ m) (b : ℕ)
    (N : Vector ℤ m) :
    (roundBitsPlan x cost b N).cost ≤ b * (roundPassBudget n m + 1) := by
  induction b generalizing N with
  | zero => simp [roundBitsPlan]
  | succ b ih =>
    simp only [roundBitsPlan, Charged.thenDo_cost, Charged.pay_cost, Charged.pay_value,
      Nat.succ_mul]
    have hp := roundPassPlan_cost x cost N
    have hr := ih (roundPassPlan x cost N).value
    omega

/-- G6b: the executable plan turns a feasible dyadic numerator into a
feasible integral vector without increasing its scaled linear cost. -/
-- Sketch: One Euler pass halves the numerator, all bounds and all
-- inflows. Induct on the remaining bits. Multiplication by two
-- preserves the cost inequality, including for negative costs.
theorem roundBitsPlan_correct (x : Euler.Input n m) (cost : Vector ℤ m)
    (L H : Fin m → ℤ) (D : Fin n → ℤ) (b : ℕ) (N : Vector ℤ m)
    (hlo : ∀ e, (2 : ℤ) ^ b * L e ≤ vectorFn N e)
    (hhi : ∀ e, vectorFn N e ≤ (2 : ℤ) ^ b * H e)
    (hin : ∀ v, (storedGraph x).inflow (vectorFn N) v = (2 : ℤ) ^ b * D v) :
    let Y := vectorFn (roundBitsPlan x cost b N).value
    (∀ e, L e ≤ Y e ∧ Y e ≤ H e) ∧
      (storedGraph x).inflow Y = D ∧
      (2 : ℤ) ^ b * (∑ e, vectorFn cost e * Y e) ≤ ∑ e, vectorFn cost e * vectorFn N e := by
  induction b generalizing N with
  | zero =>
    simp only [pow_zero, one_mul, roundBitsPlan, Charged.free_value] at *
    exact ⟨fun e => ⟨hlo e, hhi e⟩, funext hin, le_rfl⟩
  | succ b ih =>
    let p := roundPassPlan x cost N
    have hL (e : Fin m) : 2 * ((2 : ℤ) ^ b * L e) ≤ vectorFn N e := by
      simpa [pow_succ', mul_assoc] using hlo e
    have hH (e : Fin m) : vectorFn N e ≤ 2 * ((2 : ℤ) ^ b * H e) := by
      simpa [pow_succ', mul_assoc] using hhi e
    have hEven (v : Fin n) : Even ((storedGraph x).inflow (vectorFn N) v) := by
      rw [hin v, pow_succ', mul_assoc]
      exact ⟨(2 : ℤ) ^ b * D v, by ring⟩
    obtain ⟨hb, hnet, hc⟩ := roundPassPlan_correct x cost N
      (fun e => (2 : ℤ) ^ b * L e) (fun e => (2 : ℤ) ^ b * H e) hL hH hEven
    have hnet' (v : Fin n) : (storedGraph x).inflow (vectorFn p.value) v = (2 : ℤ) ^ b * D v := by
      have hh := hnet v
      rw [hin v, pow_succ', mul_assoc] at hh
      change 2 * (storedGraph x).inflow (vectorFn p.value) v = _ at hh
      omega
    obtain ⟨hbo, hbal, hcost⟩ := ih p.value (fun e => (hb e).1)
      (fun e => (hb e).2) hnet'
    simp only [roundBitsPlan, Charged.thenDo_value, Charged.pay_value, pow_succ', mul_assoc]
    change (∀ e, L e ≤ vectorFn (roundBitsPlan x cost b p.value).value e ∧ _) ∧
      _ ∧ _
    refine ⟨hbo, hbal, ?_⟩
    exact (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℤ) ≤ 2)).trans hc

end BlockFlow.Gen.BinaryRounding
