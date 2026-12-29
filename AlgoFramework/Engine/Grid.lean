import Mathlib.Data.Nat.Cast.Order.Ring

/-! Round a natural number upwards to a multiple of a supplied grid spacing.
The quotient is zero for spacing zero, as for natural division. -/

namespace Engine.Grid

/-- The rounded-up quotient. -/
def roundUp (a d : Nat) : Nat := (a + d - 1) / d

@[simp] theorem roundUp_zero_right (a : Nat) : roundUp a 0 = 0 := by
  simp [roundUp]

@[simp] theorem roundUp_zero_left (d : Nat) : roundUp 0 d = 0 := by
  by_cases hd : d = 0
  · simp [hd]
  · apply Nat.div_eq_of_lt
    simp only [Nat.zero_add]
    omega

/-- Multiplying the rounded quotient by the spacing covers the input. -/
theorem le_roundUp_mul (a d : Nat) (hd : 0 < d) : a ≤ roundUp a d * d := by
  unfold roundUp
  have he := Nat.mod_add_div (a + d - 1) d
  rw [Nat.mul_comm d] at he
  have hr := Nat.mod_lt (a + d - 1) hd
  omega

/-- The rounded multiple adds strictly less than one positive spacing. -/
theorem roundUp_mul_lt (a d : Nat) (hd : 0 < d) : roundUp a d * d < a + d := by
  unfold roundUp
  have h := Nat.div_mul_le_self (a + d - 1) d
  omega

/-- A weak bound on the rounded multiple, including spacing zero. -/
theorem roundUp_mul_le (a d : Nat) : roundUp a d * d ≤ a + d :=
  (Nat.div_mul_le_self (a + d - 1) d).trans (Nat.sub_le _ _)

/-- The rounded quotient is the least number of spacings covering the input. -/
theorem roundUp_le_iff {a d k : Nat} (hd : 0 < d) :
    roundUp a d ≤ k ↔ a ≤ k * d := by
  constructor
  · intro h
    exact (le_roundUp_mul a d hd).trans (Nat.mul_le_mul_right d h)
  · intro h
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.succ_mul]
    omega

/-- A zero quotient occurs precisely for a zero input or spacing. -/
theorem roundUp_eq_zero_iff {a d : Nat} : roundUp a d = 0 ↔ a = 0 ∨ d = 0 := by
  constructor
  · intro h
    by_cases hd : d = 0
    · exact Or.inr hd
    · have ha := le_roundUp_mul a d (Nat.pos_of_ne_zero hd)
      rw [h, Nat.zero_mul] at ha
      exact Or.inl (Nat.eq_zero_of_le_zero ha)
  · rintro (rfl | rfl) <;> simp

/-- The quotient increases monotonically with the input. -/
theorem roundUp_mono {a b d : Nat} (h : a ≤ b) : roundUp a d ≤ roundUp b d :=
  Nat.div_le_div_right (by omega)

/-- Increasing a positive spacing decreases the rounded quotient. -/
theorem roundUp_antitone {a d e : Nat} (hd : 0 < d) (h : d ≤ e) :
    roundUp a e ≤ roundUp a d :=
  (roundUp_le_iff (lt_of_lt_of_le hd h)).mpr
    ((le_roundUp_mul a d hd).trans (Nat.mul_le_mul_left _ h))

section Ordered
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- After rounding, a scaled upper comparison increases by at most one
unit of its scale. This also holds when the spacing is zero. -/
theorem cast_roundUp_mul_le {a d : Nat} {b c : R} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : (a : R) * c ≤ (d : R) * b) : (roundUp a d : R) * c ≤ b + c := by
  by_cases hd : d = 0
  · simp [hd, add_nonneg hb hc]
  have hpos : 0 < (d : R) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hr : (roundUp a d : R) * d ≤ (a : R) + d := by
    exact_mod_cast roundUp_mul_le a d
  apply le_of_mul_le_mul_left _ hpos
  calc
    (d : R) * ((roundUp a d : R) * c) =
        ((roundUp a d : R) * d) * c := by ac_rfl
    _ ≤ ((a : R) + d) * c := mul_le_mul_of_nonneg_right hr hc
    _ = (a : R) * c + (d : R) * c := add_mul _ _ _
    _ ≤ (d : R) * b + (d : R) * c := add_le_add_left h _
    _ = (d : R) * (b + c) := (mul_add _ _ _).symm

/-- Rounding preserves a scaled lower comparison for positive spacing. -/
theorem le_cast_roundUp_mul {a d : Nat} {b c : R} (hd : 0 < d) (hc : 0 ≤ c)
    (h : (d : R) * b ≤ (a : R) * c) : b ≤ (roundUp a d : R) * c := by
  have hr : (a : R) ≤ (roundUp a d : R) * d := by exact_mod_cast le_roundUp_mul a d hd
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : 0 < (d : R))
  calc
    (d : R) * b ≤ (a : R) * c := h
    _ ≤ ((roundUp a d : R) * d) * c := mul_le_mul_of_nonneg_right hr hc
    _ = (d : R) * ((roundUp a d : R) * c) := by ac_rfl

end Ordered
end Engine.Grid

