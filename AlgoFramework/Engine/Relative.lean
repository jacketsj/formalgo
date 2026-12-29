import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp

/-! Relative comparisons can be proved by additive comparisons after
clearing positive scales. -/

namespace Engine.Relative

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {v t b d e y : R}

/-- Clear the positive denominators in a relative upper bound. -/
theorem upper_iff (hb : 0 < b) (hd : 0 < d) :
    v ≤ (1 + e / b) * (t * b / d) ↔ d * v ≤ t * (b + e) := by
  have h : (1 + e / b) * (t * b / d) = t * (b + e) / d := by
    field_simp
  rw [h, le_div_iff₀ hd, mul_comm v d]

/-- Clear the positive denominators in a relative lower bound. -/
theorem lower_iff (hb : 0 < b) (hd : 0 < d) :
    (1 - e / b) * (t * b / d) ≤ v ↔ t * (b - e) ≤ d * v := by
  have h : (1 - e / b) * (t * b / d) = t * (b - e) / d := by
    field_simp
  rw [h, div_le_iff₀ hd, mul_comm v d]

/-- An additive local upper comparison gives the corresponding relative bound. -/
theorem upper (hb : 0 < b) (hd : 0 < d) (ht : 0 ≤ t)
    (scaled : d * v ≤ t * y) (localBound : y ≤ b + e) :
    v ≤ (1 + e / b) * (t * b / d) :=
  (upper_iff hb hd).mpr (scaled.trans (mul_le_mul_of_nonneg_left localBound ht))

/-- An additive local lower comparison gives the corresponding relative bound. -/
theorem lower (hb : 0 < b) (hd : 0 < d) (ht : 0 ≤ t)
    (scaled : t * y ≤ d * v) (localBound : b - e ≤ y) :
    (1 - e / b) * (t * b / d) ≤ v :=
  (lower_iff hb hd).mpr ((mul_le_mul_of_nonneg_left localBound ht).trans scaled)

end Engine.Relative
