import Mathlib.Tactic

/-! # Uniform arithmetic bounds for the two compiler passes

The arena has an affine space bound in the number of block steps.
These estimates keep that overhead linear in the source budget and
retain the polynomial bound on the maximum natural value.
-/
namespace MachineKit.Wide

-- Sketch: Charge the tape's input and output prefixes and the two
-- compiler passes using the affine estimates for steps and memory.
theorem extraction_charge (a b slope offset k kb kn ni no : ℕ)
    (hkb : kb ≤ a * k + 1) (hkn : kn ≤ b * kb + 100)
    (hi : ni ≤ k) (ho : no ≤ k) :
    kn + (slope * kb + offset) + (3 + 3 * ni + 3 * kb + 3 * k + 4) + no ≤
      ((b + slope + 3) * (a + 1) + offset + 114) * (k + 1) := by
  have hb : kb ≤ (a + 1) * (k + 1) := by
    rw [Nat.add_mul, Nat.mul_add a, Nat.one_mul, Nat.mul_one]
    omega
  calc
    _ ≤ (b + slope + 3) * kb + 7 * k + offset + 107 := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    _ ≤ (b + slope + 3) * ((a + 1) * (k + 1)) +
          7 * k + offset + 107 := by
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hb) _) _) _
    _ ≤ _ := by
      rw [← Nat.mul_assoc, show ((b + slope + 3) * (a + 1) + offset + 114) * (k + 1) =
        (b + slope + 3) * (a + 1) * (k + 1) + offset * k + offset + 114 * (k + 1) by ring]
      omega

-- Sketch: A single larger exponent also covers the input's maximum
-- encoded value and the affine space and literal overheads.
theorem extraction_value_bound (m w k cap K literals C d : ℕ)
    (hw : w + k ≤ C * (m + 2) ^ d)
    (hc : cap ≤ w + K * (k + 1) + literals + m + 1) :
    cap ≤ (C + K * (C + 1) + literals + 1) * (m + 2) ^ (d + 1) := by
  let N := (m + 2) ^ (d + 1)
  have hN : m + 1 ≤ N := by
    calc
      m + 1 ≤ m + 2 := by omega
      _ = (m + 2) ^ 1 := by simp
      _ ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : 1 ≤ N := by omega
  have hwk : w + k ≤ C * N := hw.trans (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (by omega) (by omega)))
  have hK : K * (k + 1) ≤ K * ((C + 1) * N) := by
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hl : literals ≤ literals * N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left literals hn
  change cap ≤ (C + K * (C + 1) + literals + 1) * N
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end MachineKit.Wide
