import BlockFlow.Approx.Level.Provider
import BlockFlow.Approx.Level.Bounds

/-!
# L10: explicit per-game accuracy

LRW §5.1. Reserve four units of error per split for the game
analysis and its subroutines. For size envelope B ≥ 1, a per-unit
exponent 2a+40 suffices for total error (B+1)⁻ᵃ. Using a coarser
power bound here leaves the actual depth and level counts unchanged.
-/

namespace BlockFlow.Approx.Level

open scoped ENNReal

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Exponent of the inverse polynomial used inside each game. -/
def gameExponent (a : ℕ) : ℕ := 2 * a + 40

-- Sketch: The logarithmic count is at most B+1, and the factor
-- linear in a fits in 48·2^a. Keep the numerical constants explicit.
theorem error_units_bound (B a : ℕ) (hB : 1 ≤ B) :
    3 * logCount B * (depthBound B (gameExponent a) * B) * 4 ≤
      (B + 1) ^ (a + 40) := by
  have hlog : logCount B ≤ B + 1 := Nat.add_le_add_right
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self) 1
  have ha : gameExponent a + 8 ≤ 48 * (B + 1) ^ a := by
    have ha' : a + 1 ≤ (B + 1) ^ a :=
      Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) a)
    unfold gameExponent
    omega
  have hc : 3 * 36 * 829440 * 48 * 4 ≤ (B + 1) ^ 35 :=
    Nat.le_trans (by decide : 3 * 36 * 829440 * 48 * 4 ≤ 2 ^ 35)
      (Nat.pow_le_pow_left (by omega) _)
  unfold depthBound roundBound
  calc
    _ ≤ 3 * (B+1) * (36 * (829440 * (48 * (B+1)^a) * (B+1)^2) * (B+1) * (B+1)) * 4 := by
      gcongr
      omega
    _ = 3 * 36 * 829440 * 48 * 4 * (B+1)^a * (B+1)^5 := by ring
    _ ≤ (B+1)^35 * (B+1)^a * (B+1)^5 := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- Size and accuracy hypotheses used together in the cost and error bounds. -/
structure Tuned (p : Params G c) (B a : ℕ) : Prop where
  base : 1 ≤ B
  vertices : n ≤ B
  edges : m ≤ B
  capacity : p.W ≤ (B : ℝ) + 1
  accuracy : p.δ = 1 / ((B : ℝ) + 1) ^ gameExponent a

variable {p : Params G c} {B a : ℕ}

-- Sketch: The number of transitions is L−1. At each transition
-- the total number of game calls is at most D n.
theorem Tuned.units (h : Tuned p B a) :
    (p.levels - 1) * (p.depth * n) * 4 ≤ (B + 1) ^ (a + 40) := by
  have hl : p.levels - 1 ≤ 3 * logCount B := by
    have := p.levelBudget_le B h.vertices h.edges h.capacity
    unfold Params.levels
    omega
  have hd := p.depth_le_depthBound B (gameExponent a) h.vertices h.edges h.capacity h.accuracy
  exact (Nat.mul_le_mul_right 4 (Nat.mul_le_mul hl (Nat.mul_le_mul hd h.vertices))).trans
    (error_units_bound B a h.base)

-- Sketch: Spend at most four units per game and cancel B+1 to
-- the power a+40 against the per-game accuracy exponent.
theorem Tuned.risk (h : Tuned p B a) {ρ : ℝ≥0∞} (hr : ρ ≤ 4 * ENNReal.ofReal p.δ) :
    ↑(p.levels - 1) * (↑(p.depth * n) * ρ) ≤
      ENNReal.ofReal (1 / ((B : ℝ) + 1) ^ a) := by
  have hb : 0 < (B : ℝ) + 1 := by positivity
  have hu : (((p.levels - 1) * (p.depth * n) * 4 : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ (a + 40) := by
    exact_mod_cast h.units
  have hreal : (((p.levels - 1) * (p.depth * n) * 4 : ℕ) : ℝ) * p.δ ≤
      1 / ((B : ℝ) + 1) ^ a := by
    refine (mul_le_mul_of_nonneg_right hu p.δ_pos.le).trans ?_
    rw [h.accuracy, show gameExponent a = a + (a + 40) by unfold gameExponent; omega,
      pow_add _ a (a + 40)]
    exact le_of_eq (by field_simp)
  calc
    _ ≤ ↑(p.levels - 1) * (↑(p.depth * n) * (4 * ENNReal.ofReal p.δ)) := by gcongr
    _ ≤ _ := by
      have hnn := Nat.cast_nonneg (α := ℝ) ((p.levels - 1) * (p.depth * n) * 4)
      have h' := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul hnn, ENNReal.ofReal_natCast] at h'
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h'

end BlockFlow.Approx.Level
