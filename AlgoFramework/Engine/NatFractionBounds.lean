import Engine.NatFractionPlan

/-! Word magnitude bounds for unreduced pairs, including malformed
raw words. Arithmetic validity is a separate condition. -/

namespace Engine.NatFraction

structure Fits (p : Parts) (w : Nat) : Prop where
  num : p.1 ≤ 2 ^ w
  den : p.2 ≤ 2 ^ w

theorem Fits.mono {p : Parts} {a b : Nat} (h : Fits p a) (hab : a ≤ b) : Fits p b :=
  ⟨h.num.trans (Nat.pow_le_pow_right (by decide) hab),
    h.den.trans (Nat.pow_le_pow_right (by decide) hab)⟩

theorem fits_ofNat {n w : Nat} (h : n ≤ 2 ^ w) : Fits (ofNat n) w :=
  ⟨h, Nat.one_le_pow _ _ (by decide)⟩

theorem Fits.mul {p q : Parts} {a b : Nat} (hp : Fits p a) (hq : Fits q b) :
    Fits (mul p q) (a + b) := by
  refine ⟨?_, ?_⟩ <;> rw [Nat.pow_add]
  · exact Nat.mul_le_mul hp.num hq.num
  · exact Nat.mul_le_mul hp.den hq.den

theorem Fits.add {p q : Parts} {a b : Nat} (hp : Fits p a) (hq : Fits q b) :
    Fits (add p q) (a + b + 1) := by
  have h₁ : p.1 * q.2 ≤ 2 ^ (a + b) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hp.num hq.den
  have h₂ : q.1 * p.2 ≤ 2 ^ (a + b) := by
    rw [Nat.add_comm a b, Nat.pow_add]
    exact Nat.mul_le_mul hq.num hp.den
  have h₃ := (hp.mul hq).den
  refine ⟨?_, ?_⟩
  · change p.1 * q.2 + q.1 * p.2 ≤ _
    rw [Nat.pow_succ]
    omega
  · change p.2 * q.2 ≤ _
    exact h₃.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Fits.div {p q : Parts} {a b : Nat} (hp : Fits p a) (hq : Fits q b) :
    Fits (div p q) (a + b) := by
  unfold NatFraction.div
  split
  · exact fits_ofNat (Nat.zero_le _)
  · refine ⟨?_, ?_⟩ <;> rw [Nat.pow_add]
    · exact Nat.mul_le_mul hp.num hq.den
    · exact Nat.mul_le_mul hp.den hq.num

end Engine.NatFraction
