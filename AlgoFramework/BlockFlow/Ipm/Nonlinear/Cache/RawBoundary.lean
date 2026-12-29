import BlockFlow.Ipm.Nonlinear.Cache.Volume

/-!
# Explicit trial-boundary price

Seed work is linear in the sparse column volume. One complete
check makes exactly one cost-gradient callback per original block,
with a linear contribution for its member coordinates. This price
is paid once per attempt, in addition to the capped tick work.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Oracle OracleWork Driver Raw Finset

-- Sketch: The block map's fixed and per-member work sums using
-- the exact partition cardinality.
theorem blockFee_sum (S : SaddleSystem) (T : ℕ) :
    ∑ i, Oracle.blockFee (S.blockDim i) T = S.q*(3+T)+11*S.N := by
  calc
    _ = ∑ i : Fin S.q, ((3+T)+11*S.blockDim i) := by
      apply sum_congr rfl
      intro i _
      unfold Oracle.blockFee
      omega
    _ = _ := by rw [sum_add_distrib,← mul_sum,blockDim_sum]; simp

/-- Allowance for both full scans of one attempt, outside its ticks. -/
def boundaryFee (N p q L hCost T : ℕ) : ℕ :=
  (6+8*q+16*p+2*(N*L))+
  (1+p*(5+hCost)+q*(3+T)+11*N+(2*q+N)*(2*L+6+hCost))

-- Sketch: Substitute the linear seed and exact check bounds.
theorem boundaryFee_le {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    (hd : d.Rep S) {L : ℕ} (hrow : S.RowSupport L) (hCost T : ℕ) :
    seedFee d+checkFee S L hCost (fun i => Oracle.blockFee (S.blockDim i) T) ≤
      boundaryFee S.N S.p S.q L hCost T := by
  unfold boundaryFee
  rw [checkFee_eq,blockFee_sum]
  have h := seedFee_le hd hrow
  omega

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
local notation "S" => saddle d a j.ok j.cuts
local notation "rowBound" => (2*cutOverlap d.R+1)

/-- Common fee of a guarded job's individual attempt, expressed in
terms of the actual number of ticks and separately capped blocks. -/
noncomputable def rawAttemptFee (hCost T : ℕ) :=
  boundaryFee (S).N (S).p (S).q rowBound hCost T+
  steps d a j*(1+selectionFee (S).p (S).q (S).q+priceFee (S).p (S).q hCost)+
  blocks d a j*rawBlockFee (S).p (S).q (width I) rowBound (Work.bitBudget d a) hCost T

-- Sketch: Use the generic scalar retry bill, then replace seed and
-- check with their sparse volume price. All numeric block calls
-- are paid by the count limit, regardless of tape or scalar replies.
theorem jobRetry_within_explicit {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hCost T : ℕ)
    (hH : hCost ≤ Work.bitBudget d a)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Oracle.blockFee ((S).blockDim i) T))
    (gs : List (Refine.Trial (config d a j.ok j.cuts).b.D (config d a j.ok j.cuts).b.K)) :
    ((jobProgram j data cols FCall).retryM (blocks d a j) gs).Within (opFee hCost)
      (gs.length*rawAttemptFee j hCost T) := by
  refine (jobRetry_within j hd hc hCost T hH hF gs).mono (Nat.mul_le_mul_left _ ?_)
  have hb := boundaryFee_le hd (jobRowSupport j) hCost T
  unfold Program.Bills.attemptFee Program.Bills.runFee Program.Bills.base rawAttemptFee
  change seedFee data+(steps d a j*(1+selectionFee (S).p (S).q (S).q+priceFee (S).p (S).q hCost)+
      blocks d a j*rawBlockFee (S).p (S).q (width I) rowBound (Work.bitBudget d a) hCost T)+
      checkFee S rowBound hCost (fun i => Oracle.blockFee ((S).blockDim i) T) ≤ _
  omega

end BlockFlow.Ipm.Nonlinear.Cache
