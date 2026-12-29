import BlockFlow.Ipm.Nonlinear.Cache.Raw
import BlockFlow.Ipm.Nonlinear.OracleWork.Bounds

/-!
# Uniform response and per-tick allowance for guarded jobs

The actual local response fee is paid only when its block is
selected. The surrounding sparse preparation and patch have
size at most the block width times row support with logarithmic
tree writes. All bounds use the raw job's checked precision.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic Oracle OracleWork Driver Raw

-- Sketch: Strict order injects the compact index into all blocks.
theorem ColumnTree.Rep.length_le {S : SaddleSystem} {j : Fin S.p} {a : ColumnTree ℝ S.q}
    (h : a.Rep S j) : a.len ≤ S.q := by
  simpa using Fintype.card_le_of_injective a.keys.get h.ordered.injective

-- Sketch: Each field of the context bill is monotone in the local
-- padded dimension and deduplicated neighbor count.
theorem contextFee_le {n C k L hCost : ℕ} (hn : n ≤ k+2) (hc : C ≤ k*L) :
    contextFee n C L hCost ≤ contextFee (k+2) (k*L) L hCost := by
  unfold contextFee
  gcongr

/-- Uniform allowance of the sparse block operation for a job. -/
def rawBlockFee (p q k L b hCost T : ℕ) :=
  contextFee (k+2) (k*L) L hCost+responseFee k b T+blockFeeBound p q k L hCost

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)

local notation "S" => saddle d a j.ok j.cuts
local notation "U" => config d a j.ok j.cuts
local notation "rowBound" => (2*cutOverlap d.R+1)

-- Sketch: The raw overlap guard bounds each actual sparse row.
theorem jobRowSupport : (S).RowSupport rowBound :=
  Saddle.system_rowSupport_with j.fits.sparse

-- Sketch: The original block partition determines the saddle block width.
theorem jobBlockDim (i : Fin (S).q) : (S).blockDim i ≤ width I :=
  Refine.system_blockDim_with (eC := Ipm.Saddle.coordNum I) (eP := Ipm.Saddle.cutNum I j.cuts.length)
      (eB := Ipm.Saddle.blockNum I) j.state.y j.state.st (safe d j.ok (qualityCert d a) j.cuts)
    j.ok.scale (Block.width I) i

-- Sketch: The sparse context and patch each satisfy their local
-- support bound. The actual response service uses the guarded bit
-- schedule and the separately priced cost-gradient call.
theorem jobBlockFee_le {data : Data ℝ (S).N (S).p (S).q}
    (hd : data.Rep S) (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) (i : Fin (S).q) :
    solveBlockFee data (axisIndex S i) ((U).precision (width I) S i)
      ((U).precision (width I) S i+(U).precision (width I) S i) rowBound hCost
      (Oracle.blockFee ((S).blockDim i) T) ≤
        rawBlockFee (S).p (S).q (width I) rowBound (Work.bitBudget d a) hCost T := by
  have hdim := jobBlockDim j i
  have hn : dim S i ≤ width I+2 := by rw [dim_eq]; omega
  have hctx := contextFee_le (hCost := hCost) hn (hd.neighborLength_le (jobRowSupport j) (jobBlockDim j) i)
  have hservice := serviceFee_le (dim S i) ((S).blockDim i) (width I)
    ((U).precision (width I) S i) (Work.bitBudget d a) hCost T
    (le_max_left _ _) hn hdim (Work.bitBudget_pos d a) (j.fits.precision i) hH
  have hpatch := blockStepFee_le hd (jobRowSupport j) (jobBlockDim j) i hCost
  unfold solveBlockFee rawBlockFee
  omega

/-- The all-reply trial bills of a guarded job. The F-call pricing
hypothesis is exactly the independently implemented block map fee. -/
noncomputable def jobBills {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hCost T : ℕ)
    (hH : hCost ≤ Work.bitBudget d a)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Oracle.blockFee ((S).blockDim i) T)) :
    (jobProgram j data cols FCall).Bills where
  L := rowBound
  hCost := hCost
  C := (S).q
  block := rawBlockFee (S).p (S).q (width I) rowBound (Work.bitBudget d a) hCost T
  Ffee := fun i => Oracle.blockFee ((S).blockDim i) T
  row := hd.rowLength_le (jobRowSupport j)
  col := fun i => (hc i).length_le
  Ffits := hF
  blockFits := jobBlockFee_le j hd hCost T hH

-- Sketch: Apply the generic retry budget to the actual raw program.
-- No block-service cost is paid on price-only ticks.
theorem jobRetry_within {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hCost T : ℕ)
    (hH : hCost ≤ Work.bitBudget d a)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Oracle.blockFee ((S).blockDim i) T))
    (gs : List (Refine.Trial (U).b.D (U).b.K)) :
    ((jobProgram j data cols FCall).retryM (blocks d a j) gs).Within (opFee hCost)
      (gs.length*(jobBills j hd hc hCost T hH hF).attemptFee (U).b.K (blocks d a j)) :=
  (jobProgram j data cols FCall).retryM_within (jobBills j hd hc hCost T hH hF) _ gs

end BlockFlow.Ipm.Nonlinear.Cache
