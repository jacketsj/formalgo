import BlockFlow.Impl.Fair.GridProvider
import BlockFlow.Gen.RatWidthOps

/-!
# Width of the common denominator returned by a fair pair

The accumulated bit cost is linear in the number of outer and
correction stages and in the bit lengths of their directed counts.
The bound holds for any successful callback, including early stops.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

variable {w : ℕ}

def outputBits (w m : ℕ) (a : FairCounts) :=
  w + (1 + w) * a.outer + (w + 5) +
    (1 + w) * Nat.clog 2 m + (4 * w + 26)

theorem factor_pos (k : ℕ) : 0 < factor k := by
  unfold factor rounds
  omega

theorem factor_bound {k : ℕ} (h : k ≤ 2 ^ w) : factor k ≤ 2 ^ (1 + w) := by
  rw [factor, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ (max_le (Nat.one_le_two_pow) h)

theorem shrink_width {ε : ℚ} (h : RatWidth w ε) : RatWidth (4 * w + 26) (shrink ε) := by
  have he : RatWidth 4 (8 : ℚ) := by unfold RatWidth; decide
  rw [shrink, one_div]
  exact (RatWidth.one.add (h.div he)).inv.mono (by omega)

theorem outputGrid_pos (m : ℕ) (a : FairCounts) (ε : ℚ) (hD : 0 < D) :
    0 < outputGrid D m a ε := by
  have hr := factor_pos a.residual
  have hc := factor_pos a.correction
  have he := ε.den_pos
  have hs := (shrink ε).den_pos
  unfold outputGrid finalGrid
  positivity

-- Sketch: Convert the powers of iteration factors into products
-- of bit counts. All edge denominators divide this one number.
theorem outputGrid_le (m : ℕ) (a : FairCounts) {ε : ℚ} (hD : D ≤ 2 ^ w)
    (he : RatWidth w ε) (hr : a.residual ≤ 2 ^ w) (hc : a.correction ≤ 2 ^ w) :
    outputGrid D m a ε ≤ 2 ^ outputBits w m a := by
  unfold outputGrid finalGrid outputBits
  rw [pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_add (2 : ℕ) w 5]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hD (Nat.pow_le_pow_left (factor_bound hr) _))
    (Nat.mul_le_mul he.2.le (by decide)))
    (Nat.pow_le_pow_left (factor_bound hc) _)) (shrink_width he).2.le

end BlockFlow.Impl.Fair.Grid
