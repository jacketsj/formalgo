import BlockFlow.Impl.Level.StructuralWork
import BlockFlow.Approx.Level.BoundsFamily

/-!
# Polynomial-logarithmic driver overhead

The global prefix has at most the level-count bound times n nonempty
rows. Its radix key width is therefore logarithmic in the public size.
The measured structural passes multiply that logarithm and overlap by
the already proved incidence mass and recursion-depth bound.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Gen BlockFlow.Gen.CutCoords BlockFlow.Approx.Level

variable {n m L : ℕ} {G : Digraph n m} {V : Type} {cuts : List (Finset (Fin n))}

-- Sketch: The row count is bounded by L n. Both the original size
-- and the logarithmic overlap bound have dyadic envelopes, so the
-- original cut-ID bit width is at most five copies of logCount.
theorem structuralUnit_le (B : ℕ) (hn : n ≤ B) (hL : L ≤ levelCountBound B)
    (ho : Overlap cuts L) (hne : ∀ C ∈ cuts, C.Nonempty) :
    structuralUnit L cuts.length ≤ 3224 * logCount B ^ 2 := by
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hLc : L ≤ 4 * J := by unfold levelCountBound at hL; change 1 + 3 * J ≥ L at hL; omega
  have hc := ho.length_le hne
  have hpowB : n ≤ 2 ^ J := calc
    _ ≤ B + 1 := by omega
    _ ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by decide) _
    _ ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) (by unfold J logCount; omega)
  have hrows : cuts.length ≤ 2 ^ (2 + J + J) := calc
    _ ≤ L * n := hc
    _ ≤ (4 * 2 ^ J) * 2 ^ J := Nat.mul_le_mul
      (hLc.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)) hpowB
    _ = _ := by simp [pow_add]
  have hclog := Nat.clog_le_of_le_pow hrows
  have hlog := Nat.log_le_clog 2 cuts.length
  rw [← Nat.log2_eq_log_two] at hlog
  have hb : cuts.length.log2 + 1 ≤ 5 * J := by omega
  have hLp : L + 1 ≤ 5 * J := by omega
  unfold structuralUnit
  calc
    _ ≤ 128 * (5 * J) * (5 * J) + 24 :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hLp) _
    _ = 3200 * J ^ 2 + 24 := by ring
    _ ≤ 3224 * J ^ 2 := by
      have hj : 1 ≤ J ^ 2 := Nat.one_le_pow _ _ hJ
      omega

/-- Driver-only structural coefficient for a represented hierarchy level. -/
def structuralPolynomial (B r : ℕ) : ℕ :=
    3224 * logCount B ^ 2 * (3 * depthBound B r + 2) + 12

-- Sketch: Substitute the radix/overlap coefficient and depth bounds,
-- and absorb the one global initialization/scatter term.
theorem measuredLevelM_poly (x : Input V G cuts L)
    {Q : Type} {R : Q → Type} (node : NodeCall R V n m)
    (B r depth : ℕ) (hn : n ≤ B) (hL : L ≤ levelCountBound B)
    (hd : depth ≤ depthBound B r) (hne : ∀ C ∈ cuts, C.Nonempty) :
    (measuredLevelM x node depth).Ensures (fun out =>
      out.2 ≤ structuralPolynomial B r * (1 + n + 2 * m)) := by
  let w := n + 2 * m
  let U := 3224 * logCount B ^ 2
  let D := depthBound B r
  have hU := structuralUnit_le B hn hL x.overlap hne
  refine (measuredLevelM_work x node depth).weaken fun out hout => hout.trans ?_
  change structuralUnit L cuts.length * (1 + (3 * depth + 1) * w) + 8 * n + 4 ≤ _
  rw [Nat.add_assoc (structuralUnit L cuts.length * (1 + (3 * depth + 1) * w))]
  unfold structuralPolynomial
  calc
    _ ≤ U * (1 + (3 * D + 1) * w) + (8 * n + 4) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul hU
        gcongr
      · omega
    _ ≤ U * ((3 * D + 2) * (1 + w)) + 12 * (1 + w) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        rw [show (3 * D + 2) * (1 + w) = (3 * D + 2) + (3 * D + 2) * w by ring]
        exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right w (by omega))
      · unfold w
        omega
    _ = _ := by change _ = (U * (3 * D + 2) + 12) * (1 + n + 2 * m); unfold w; ring

end BlockFlow.Impl.Level
