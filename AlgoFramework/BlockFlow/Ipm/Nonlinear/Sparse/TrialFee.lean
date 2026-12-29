import BlockFlow.Ipm.Nonlinear.Sparse.Step
import BlockFlow.Ipm.Nonlinear.Cache.Volume

/-! # Retry cost in terms of dimensions and the guarded trial budget -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw Cache Gen
open Rbcd BlockSolver BlockSolver.Arithmetic Engine.Independent

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
    {L : CostTable.Layout I.J I.K} (calls : CostTable.Calls L ℝ)
    (rows : CutRows j) (FCall : ∀ i, BlockCall (systemFor j) i ℝ)

local notation "S" => systemFor j
local notation "U" => config d a j.ok j.cuts
local notation "B" => (2*cutOverlap d.R+1)

open SaddleSystem

-- Sketch: Local dimensions sum to the primal dimension.
theorem check_exact (sys : SaddleSystem) (L hCost T : ℕ) :
    checkFee sys L hCost (fun i => Oracle.blockFee (sys.blockDim i) T) =
      1+sys.p*(5+hCost)+(sys.q*3+11*sys.N+sys.q*T)+(2*sys.q+sys.N)*(2*L+6+hCost) := by
  rw [checkFee_eq]
  simp only [Oracle.blockFee, Finset.sum_add_distrib, ← Finset.mul_sum, blockDim_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

def trialFee (N p q k L b hCost T ticks paid : ℕ) :=
  (6+8*q+16*p+2*(N*L)) +
  (ticks*(1+selectionFee p q q+priceFee p q hCost)+paid*rawBlockFee p q k L b hCost T) +
  (1+p*(5+hCost)+(q*3+11*N+q*T)+(2*q+N)*(2*L+6+hCost))

noncomputable def oneTrial (hCost T : ℕ) :=
  trialFee (S).N (S).p (S).q (width I) B (Work.bitBudget d a) hCost T (U).b.K (blocks d a j)

-- Sketch: Seed setup uses the row volume bound. The block counter
-- limits the expensive updates separately from the total tick count.
theorem trials_within {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hCost T : ℕ)
    (hH : hCost ≤ Work.bitBudget d a)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Oracle.blockFee ((S).blockDim i) T))
    (gs : TrialList j) :
    ((jobProgram j data cols FCall).retryM (blocks d a j) gs).Within (opFee hCost)
      (gs.length * oneTrial j hCost T) := by
  apply (jobRetry_within j hd hc hCost T hH hF gs).mono
  apply Nat.mul_le_mul_left
  unfold Program.Bills.attemptFee oneTrial trialFee
  exact Nat.add_le_add (Nat.add_le_add (seedFee_le hd (jobRowSupport j)) le_rfl)
    (check_exact S B hCost T).le

end BlockFlow.Ipm.Nonlinear.Sparse
