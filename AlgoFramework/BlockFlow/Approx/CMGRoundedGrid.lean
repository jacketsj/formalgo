import BlockFlow.Approx.CMGRoundedTail
import BlockFlow.Gen.CommonDenominator
import BlockFlow.Spec.RationalLink

/-!
# Public dyadic grid for rounded CMG projection

Use the actual public round count and the existing global envelope
for the active mass and failure probability. The rounded scalar
coordinates require only O(log T + (r+1)log(B+1)) bits after the
binary point. With this grid the additive error consumes at most
one quarter of the unchanged failure target.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen BlockFlow.Spec Engine

/-- Grid width depends only on the public count, size bound and
failure exponent. -/
def cmgGridBits (B r T : ℕ) : ℕ :=
  6 + 3 * Nat.clog 2 (T + 1) + (r + 5) * Nat.clog 2 (B + 1)

def cmgGrid (B r T : ℕ) : ℕ := 2 ^ cmgGridBits B r T

/-- Round down on the fixed rational grid, using integer floor. -/
def gridFloorRat (D : ℕ) (x : ℚ) : ℚ := (⌊x * D⌋ : ℤ) / (D : ℚ)

/-- Its exact real specification. -/
noncomputable def gridFloorReal (D : ℕ) (x : ℝ) : ℝ := (⌊x * D⌋ : ℤ) / (D : ℝ)

-- Sketch: Rational floor commutes with the real cast, and so does
-- scaling by the integer denominator.
theorem gridFloor_cast (D : ℕ) {a : ℚ} {x : ℝ} (h : ScalarRep a x) :
    ScalarRep (gridFloorRat D a) (gridFloorReal D x) := by
  unfold ScalarRep gridFloorRat gridFloorReal at *
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, ← Rat.floor_cast (α := ℝ), Rat.cast_mul, Rat.cast_natCast, h]

-- Sketch: An integer numerator divided by D has reduced
-- denominator dividing D.
theorem gridFloor_denom (D : ℕ) (a : ℚ) : Denom D (gridFloorRat D a) := Denom.frac _ _

-- Sketch: The floor bracket has length one; division by the
-- positive grid denominator bounds the absolute error by 1/D.
theorem gridFloor_near (D : ℕ) (hD : 0 < D) (x : ℝ) :
    |gridFloorReal D x - x| ≤ 1 / (D : ℝ) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hl := Int.floor_le (x * (D : ℝ))
  have hu := Int.lt_floor_add_one (x * (D : ℝ))
  unfold gridFloorReal
  apply abs_le.mpr
  constructor
  · have h : (x - (1 : ℝ) / D) ≤ (⌊x * (D : ℝ)⌋ : ℤ) / (D : ℝ) := by
      apply (le_div_iff₀ hd).mpr
      calc
        _ = x * D - 1 := by field_simp
        _ ≤ _ := by linarith
    linarith
  · have h := (div_le_iff₀ hd).mpr hl
    linarith [show 0 ≤ (1 : ℝ) / D by positivity]

-- Sketch: Ceiling logarithms bound B+1 and T+1 by their powers
-- of two. Expanding the public bit count yields the claimed grid.
theorem cmgGrid_ge (B r T : ℕ) :
    64 * (T + 1) ^ 3 * (B + 1) ^ (r + 5) ≤ cmgGrid B r T := by
  have hT := Nat.le_pow_clog (by decide : 1 < 2) (T + 1)
  have hB := Nat.le_pow_clog (by decide : 1 < 2) (B + 1)
  calc
    _ ≤ 64 * (2 ^ Nat.clog 2 (T + 1)) ^ 3 * (2 ^ Nat.clog 2 (B + 1)) ^ (r + 5) := by gcongr
    _ = _ := by
      unfold cmgGrid cmgGridBits
      rw [pow_add (2 : ℕ) (6 + 3 * Nat.clog 2 (T + 1)), pow_add (2 : ℕ) 6]
      rw [Nat.mul_comm 3, Nat.mul_comm (r + 5), pow_mul, pow_mul]
      rfl

end BlockFlow.Approx
