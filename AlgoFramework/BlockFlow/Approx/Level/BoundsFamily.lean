import BlockFlow.Approx.Level.Bounds
import BlockFlow.Approx.Level.Family

/-!
# Explicit quality envelope of the finished cut family

LRW Thm 4.1 uses quality 16 L² α β. Combined with the level-count and
quality envelopes in the D19/D22 model, this gives an explicit degree-17
logarithmic bound, with the per-game error exponent as a polynomial
factor. The sparse provider below uses that envelope and the uniform
bound on cut overlap.
-/

namespace BlockFlow.Approx.Level

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Quantitative level-count envelope for graphs of size envelope B+1. -/
def levelCountBound (B : ℕ) : ℕ := 1 + 3 * logCount B

/-- Explicit quality envelope for the hierarchy's final cut family. -/
def qualityBound (B r : ℕ) : ℕ := 16 * levelCountBound B ^ 2 * alphaBound B r * betaBound B r

-- Sketch: Each of the level count, mixing, and routing factors is nonnegative
-- and at most its envelope. Multiply their inequalities.
theorem quality_le_bound {L B r : ℕ} {α β : ℝ}
    (hL : L ≤ levelCountBound B) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : α ≤ (alphaBound B r : ℝ)) (hβ : β ≤ (betaBound B r : ℝ)) :
    16 * (L : ℝ) ^ 2 * α * β ≤ (qualityBound B r : ℝ) := by
  have hL' : (L : ℝ) ≤ levelCountBound B := by exact_mod_cast hL
  unfold qualityBound
  push_cast
  have hL2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hL' 2
  have h16 := mul_le_mul_of_nonneg_left hL2 (by norm_num : (0 : ℝ) ≤ 16)
  have hα' := mul_le_mul h16 hα hα0 (mul_nonneg (by norm_num) (sq_nonneg _))
  exact mul_le_mul hα' hβ hβ0
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _))

-- Sketch: logCount≥1 gives 1+3 logCount≤4 logCount. Combine the squared level
-- bound with the tenth- and fifth-power quality factors. Their logarithmic
-- exponents sum to 17.
theorem qualityBound_polylog (B r : ℕ) :
    qualityBound B r ≤ (256 * 3234816 * 360 * 829440 ^ 6) *
      (r + 8) ^ 6 * logCount B ^ 17 := by
  have hL : 1 ≤ logCount B := logCount_pos B
  have hcount : levelCountBound B ≤ 4 * logCount B := by unfold levelCountBound; omega
  have hA := alphaBound_polylog B r
  have hB := betaBound_polylog B r
  unfold qualityBound
  calc
    _ ≤ 16 * (4 * logCount B) ^ 2 *
        (3234816 * 829440 ^ 4 * (r + 8) ^ 4 * logCount B ^ 10) *
        (360 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcount _)) hA) hB
    _ = _ := by ring

-- Sketch: The family has its exact quality by the no-crossing top theorem.
-- Increase the quality and overlap to the uniform explicit envelopes, using
-- nonnegative boundary capacities and the level-count bound.
theorem CutLayers.sparseGuarantee_bound {P : ℕ → Fin n → ℕ} {L B r : ℕ} {α β : ℝ}
    (layers : CutLayers P L) (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (htop : ∀ e, ¬ CrossP G (P (L - 1)) e) (hL : L ≤ levelCountBound B)
    (hα : α ≤ (alphaBound B r : ℝ)) (hβ : β ≤ (betaBound B r : ℝ)) :
    SparseGuarantee G c layers.cuts (qualityBound B r : ℝ) (levelCountBound B) := by
  have hbase := layers.sparseGuarantee hc h htop
  have hq := quality_le_bound hL (zero_le_one.trans h.one_le_α) (zero_le_one.trans h.one_le_β) hα hβ
  refine ⟨?_, hbase.cover, fun v => (hbase.overlap v).trans hL, hbase.nonempty⟩
  intro b hb hcut S
  refine (hbase.quality b hb hcut S).trans (mul_le_mul_of_nonneg_right hq ?_)
  unfold Digraph.boundary
  exact Finset.sum_nonneg (fun e _ => by
    split_ifs
    · exact (hc e).le
    · exact le_rfl)

end BlockFlow.Approx.Level
