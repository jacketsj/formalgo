import BlockFlow.Ipm.Driver.SparseDataSize
import BlockFlow.Algo.SolvePlan

/-!
# L4/L5: existing solver work charged by actual sparse counts

Paper §5.2. Use the verified solveM_within bound for one trial,
its residual check, and retries. Representation proves row lengths,
column lengths and total scanned entries obey sparse support
bounds, with column search charged logarithmically by maxFee.
This module analyzes the existing solver and does not charge
the separate construction or reconstruction of its inputs/outputs.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd BlockFlow.Impl BlockFlow.Algo BlockFlow.Spec Engine

/-- The verified sparse solver budget, including initialization and
residual checking on every retry. -/
def sparseSolveCost (S : SaddleSystem) (plan : SolvePlan) (retries hCost rowMass : ℕ) : ℕ :=
  retries * ((50 * (S.N + S.p + S.q + 1) + 2 * S.N * rowMass +
    (3 * plan.K + 1) * maxFee S.p S.q hCost 8 rowMass S.N plan.nUp plan.nDown plan.nBis) +
    (S.N + S.p + S.N * rowMass + 1) * (2 * hCost + 8 + 20))

/-- The existing solveM fits the sparse budget when its represented
data have row support at most rowMass. -/
-- Sketch: Substitute represented_row_bound, represented_col_bound,
-- and represented_scan_bound into the existing solveM_within theorem.
theorem solveM_sparse_within (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) {rowMass : ℕ} (hs : S.RowSupport rowMass)
    (cf : FCoefs ℝ S.N) (h : ℝ) (plan : SolvePlan) (gs : List plan.Trial) (hCost : ℕ) :
    (solveM S d cf h plan.η plan.B' plan.Bcut plan.D plan.nUp plan.nDown plan.nBis plan.K gs).Within
      (opFee hCost) (sparseSolveCost S plan gs.length hCost rowMass) := by
  have hrow := represented_row_bound hd hs
  have hcol := represented_col_bound hd
  have hscan := represented_scan_bound hd hs
  refine (solveM_within S d cf h plan.η plan.B' plan.Bcut plan.D plan.nUp plan.nDown
    plan.nBis plan.K gs hCost rowMass S.N hrow hcol).mono ?_
  unfold sparseSolveCost
  have htotal : (∑ j, d.colLen j) + ∑ c, d.rowLen c ≤ 2 * S.N * rowMass := by
    rw [two_mul, Nat.add_mul]
    exact Nat.add_le_add hscan.2 hscan.1
  have hcheck : (S.N + S.p + ∑ c, d.rowLen c + 1) * (2 * hCost + 8 + 20) ≤
      (S.N + S.p + S.N * rowMass + 1) * (2 * hCost + 8 + 20) :=
    Nat.mul_le_mul_right _ (by have := hscan.1; omega)
  apply Nat.mul_le_mul_left
  omega

/-- The tape law contains exactly the prescribed number of trials. -/
-- Sketch: SolvePlan.tape is the framework finite-law tape PMF.
theorem solver_tape_length (plan : SolvePlan) (retries : ℕ) {gs : List plan.Trial}
    (h : gs ∈ (plan.tape retries).support) : gs.length = retries :=
  BlockFlow.Gen.tapePMF_length (Engine.Independent.Law.uniform plan.Trial) retries h

/-- Every supported complete tape fits the budget with the chosen retry
length, including tapes that fail the acceptance test. -/
-- Sketch: Substitute the actual tape length into solveM_sparse_within.
theorem solveM_tape_within (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (hd : d.Rep S) {rowMass : ℕ} (hs : S.RowSupport rowMass)
    (cf : FCoefs ℝ S.N) (h : ℝ) (plan : SolvePlan) (retries hCost : ℕ)
    {gs : List plan.Trial} (hgs : gs ∈ (plan.tape retries).support) :
    (solveM S d cf h plan.η plan.B' plan.Bcut plan.D plan.nUp plan.nDown plan.nBis plan.K gs).Within
      (opFee hCost) (sparseSolveCost S plan retries hCost rowMass) := by
  have hw := solveM_sparse_within S d hd hs cf h plan gs hCost
  rwa [solver_tape_length plan retries hgs] at hw

end BlockFlow.Ipm.Driver
