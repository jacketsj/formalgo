import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Floor
import BlockFlow.Impl.Hierarchy.RoundedGridPlan
import BlockFlow.Impl.Level.RationalWidthPolylog

/-!
# Uniform logarithmic comparison bracket

For every compact graph in the public hierarchy, dimensions are at
most B and capacities are bounded by B+1. The replay's coarse
per-matching growth is at most 8(B+1)^3. Its logarithm times the
public round budget, plus the public grid width, gives one uniform
comparison depth, polynomial in the hierarchy's size logarithm.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open Engine BlockFlow.Impl.Services

/-- Public bit allowance for the rounded projection comparison. -/
def bracketBits (B r : ℕ) := gridWidthPolynomial B r + roundBound B r*(3+3*logCount B)

-- Sketch: Bound local dimensions by B and the base by 8(B+1)^3.
-- Logarithmic and round-count bounds then give the bracket directly.
theorem bracketBits_fits (B r n m T : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hT : T ≤ roundBound B r) :
    (cmgGrid B r T:ℝ)*(2+2*((m+2*n:ℕ):ℝ)*(m*((B:ℝ)+1)))^T ≤ 2^bracketBits B r := by
  have hB : ((B:ℝ)+1) ≤ (2:ℝ)^logCount B := by
    unfold logCount
    exact_mod_cast ((Nat.le_pow_clog (by decide : 1 < 2) (B+1)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)))
  have hB1 : (1:ℝ) ≤ (B:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hbase : (2:ℝ)+2*((m+2*n:ℕ):ℝ)*(m*((B:ℝ)+1)) ≤ 8*((B:ℝ)+1)^3 := by
    push_cast
    have hm' : (m:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast (show m ≤ B+1 by omega)
    have hn' : (n:ℝ) ≤ (B:ℝ)+1 := by exact_mod_cast (show n ≤ B+1 by omega)
    calc
      _ ≤ 2 + 2*(3*((B:ℝ)+1))*(((B:ℝ)+1)*((B:ℝ)+1)) := by
        gcongr
        linarith
      _ = 2+6*((B:ℝ)+1)^3 := by ring
      _ ≤ _ := by linarith [one_le_pow₀ hB1 (n := 3)]
  have hbase' : (2:ℝ)+2*((m+2*n:ℕ):ℝ)*(m*((B:ℝ)+1)) ≤ (2:ℝ)^(3+3*logCount B) := by
    refine hbase.trans ?_
    rw [pow_add (2:ℝ) 3 (3*logCount B),Nat.mul_comm 3 (logCount B),pow_mul (2:ℝ) (logCount B) 3]
    norm_num
    gcongr
  have hg : (cmgGrid B r T:ℝ) ≤ 2^gridWidthPolynomial B r := by
    unfold cmgGrid
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (cmgGridBits_le B r T hT)
  calc
    _ ≤ (2:ℝ)^gridWidthPolynomial B r*((2:ℝ)^(3+3*logCount B))^T := by gcongr
    _ = (2:ℝ)^(gridWidthPolynomial B r+T*(3+3*logCount B)) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm (3+3*logCount B) T]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold bracketBits
      gcongr

-- Sketch: Both the grid width and the round count have public
-- polynomial-in-logarithm bounds. The growth logarithm is linear.
theorem bracketBits_polylog (r : ℕ) : Polylog (fun B => bracketBits B r) :=
  (gridWidthPolynomial_polylog r).add
    ((rounds_polylog r).mul ((PolynomialIn.const _ 3).add
      ((PolynomialIn.const _ 3).mul (PolynomialIn.identity _))))

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
