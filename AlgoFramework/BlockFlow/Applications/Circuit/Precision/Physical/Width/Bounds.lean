import BlockFlow.Applications.Circuit.Precision.Physical.Width.Contract

namespace BlockFlow.Applications.Circuit.Precision.Physical.Width
open Engine Engine.FixedGrid FloatWords Gen.Curvature

-- Addition costs at most one extra exponent unit beyond the larger bound.
theorem aligned_exp_max (S : Nat) (a c : Words) (q : Nat) :
    magnitude (finish (aligned S a c q)).1 ≤ max (magnitude a.1) (magnitude c.1)+1 := by
  unfold finish aligned
  dsimp only
  split
  · exact (le_max_right _ _).trans (Nat.le_add_right _ _)
  · split
    · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
    · split
      · have h := exponent_add_bound a.1 (1,0)
        change magnitude (Engine.FixedGrid.add a.1 (1,0)) ≤ _
        have ho := le_max_left (magnitude a.1) (magnitude c.1)
        have he : magnitude (1,0) = 1 := rfl
        rw [he] at h
        omega
      · exact (le_max_left _ _).trans (Nat.le_add_right _ _)

theorem add_exp_max (x : Input) :
    magnitude (addWords x).1 ≤ max (magnitude x.2.1.1) (magnitude x.2.2.1)+1 := by
  unfold addWords addRequest
  dsimp only
  rcases (ordered_spec x.2.1 x.2.2).1 with h | h
  · rw [h.1,h.2]
    exact aligned_exp_max _ _ _ _
  · rw [h.1,h.2,max_comm]
    exact aligned_exp_max _ _ _ _

-- The exact natural cap has polynomial magnitude in the represented
-- numerical scales, and logarithmic size in the public parameters.
theorem cap_width (b W E n Q : Nat) : cap b W E n Q ≤ 2^(capBits b W E n Q) := by
  let H := Nat.clog 2 (E+n+Q+b+W+2)
  let T := max b (max W (2*H))
  have hp : E+n+Q+b+W+2 ≤ 2^H := Nat.le_pow_clog (by decide) _
  have he : E+n ≤ 2^H := by omega
  have hq : Q ≤ 2^H := by omega
  have hf : (E+n)*Q ≤ 2^(2*H) := by
    rw [Nat.mul_comm 2 H,Nat.pow_mul]
    exact (Nat.mul_le_mul he hq).trans_eq (pow_two _).symm
  have hk : b+W+E+2 ≤ 2^(2*H) := by
    apply (show b+W+E+2 ≤ 2^H by omega).trans
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 2^W ≤ 2^T := Nat.pow_le_pow_right (by decide) ((le_max_left W _).trans (le_max_right _ _))
  have h2 : scale b ≤ 2^T := Nat.pow_le_pow_right (by decide) (le_max_left b _)
  have h3 : 2^(2*H) ≤ 2^T := Nat.pow_le_pow_right (by decide) ((le_max_right W _).trans (le_max_right _ _))
  change 3*2^W + 2*scale b + (E+n)*Q + b+W+E+2 ≤ 2^(T+3)
  rw [Nat.pow_add]
  norm_num
  omega

-- Verify the representation inspection separately from the degree
-- induction. The product and quotient normalize any exponent
-- arithmetic. Addition copies a canonical input exponent or
-- normalizes its one-bit increment. The grid converter writes
-- exactly one nonzero exponent part.
theorem mul_exponent_canonical (x : Input) : canonical (mulWords x).1 := by
  unfold mulWords finish mulRequest
  dsimp only
  split
  · exact Or.inl rfl
  · split <;> exact normalize_canonical _

theorem div_exponent_canonical (x : Input) : canonical (divWords x).1 := by
  unfold divWords finish divRequest
  dsimp only
  split
  · exact Or.inl rfl
  · split <;> exact normalize_canonical _

theorem aligned_exponent_canonical (S : Nat) (a c : Words) (q : Nat)
    (ha : canonical a.1) (hc : canonical c.1) : canonical (finish (aligned S a c q)).1 := by
  unfold finish aligned
  dsimp only
  split
  · exact hc
  · split
    · exact ha
    · split
      · exact normalize_canonical _
      · exact ha

theorem add_exponent_canonical (x : Input) (ha : canonical x.2.1.1)
    (hc : canonical x.2.2.1) : canonical (addWords x).1 := by
  unfold addWords addRequest
  dsimp only
  rcases (ordered_spec x.2.1 x.2.2).1 with h | h
  · rw [h.1,h.2]
    exact aligned_exponent_canonical _ _ _ _ ha hc
  · rw [h.1,h.2]
    exact aligned_exponent_canonical _ _ _ _ hc ha

theorem grid_exponent_canonical (x : GridInput) : canonical (gridToFloat x).1 := by
  unfold gridToFloat gridRequest finish
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem grid_exp_bound (b W m : Nat) (hm : m ≤ 2^W) :
    magnitude (gridToFloat (b,scale b,m)).1 ≤ b+W := by
  have hl := Nat.log_mono_right (b := 2) hm
  rw [← Nat.log2_eq_log_two,← Nat.log2_eq_log_two,Nat.log2_two_pow] at hl
  unfold gridToFloat gridRequest finish
  dsimp only
  split
  · simp [zeroRequest,magnitude]
  · split <;> simp [magnitude] <;> omega

end BlockFlow.Applications.Circuit.Precision.Physical.Width
