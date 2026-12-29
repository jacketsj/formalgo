import BlockFlow.Ipm.Nonlinear.Cache.AxisLayout
import BlockFlow.Ipm.Nonlinear.Cache.Tape

/-!
# Raw job and tape replay with supplied axis layouts

The static data builder's chosen local coordinate order can be
used directly by the scalar trial. The public raw tape semantics
and all-reply scalar fee are exactly those already established.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open Engine BlockFlow.Spec BlockFlow.Rbcd BlockSolver BlockSolver.Arithmetic
open Driver Loop Raw BlockFlow.Gen BinaryReplay

/-- Transfer uniform bills to a different layout. All scalar
operation bounds depend only on the axis count and sparse data. -/
def Program.Bills.withAxis_bills {S : SaddleSystem} {V : Type} [Inhabited V]
    {p : Program S V} (w : p.Bills) (axis : ∀ i, Layout S i) : (p.withAxis axis).Bills where
  L := w.L
  hCost := w.hCost
  C := w.C
  block := w.block
  Ffee := w.Ffee
  row := w.row
  col := w.col
  Ffits := w.Ffits
  blockFits := w.blockFits

-- Sketch: Both layouts share the same mathematical stopped and
-- capped process, so the retry simulation gives the same output.
theorem Program.retryM_layout_eq {S : SaddleSystem} {p : Program S ℝ} {resp : Refine.Response S}
    (hp : p.Rep resp) (axis : ∀ i, Layout S i) {D K : ℕ} [NeZero D] (a : ℝ)
    (gs : List (Refine.Trial D K)) :
    evalExact ((p.withAxis axis).retryM (Cap.limit K a) gs) =
      evalExact (p.retryM (Cap.limit K a) gs) := by
  rw [(p.withAxis axis).retryM_spec (p.withAxis_rep hp axis) a gs, p.retryM_spec hp a gs]
  rfl

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
local notation "S" => saddle d a j.ok j.cuts
local notation "U" => config d a j.ok j.cuts

-- Sketch: Replacing the axis layout preserves every interpreted
-- retry result, and both tape decoders have the same cursor.
theorem jobTapeResult_layout_funded {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hF : ∀ i, FSpec S i (FCall i))
    (axis : ∀ i, Layout S i) (hf : Tape.Funded d a j.ok j.cuts) (xs : List ℕ) (i : ℕ) :
    jobTapeResult j ((jobProgram j data cols FCall).withAxis axis) xs i =
      run xs (Tape.fundedTrialM d a j.ok j.cuts) i := by
  rw [← jobTapeResult_funded j hd hc hF hf xs i]
  unfold jobTapeResult jobResult
  have he := Program.retryM_layout_eq (jobProgram_rep j hd hc hF) axis (D := (U).b.D) (K := (U).b.K)
    (2 / (width I : ℝ)) (Tape.trialsAt xs i (U).b.bits (U).b.K (2*chosenRetries d.R a))
  change evalExact (((jobProgram j data cols FCall).withAxis axis).retryM (blocks d a j) _) = _ at he
  rw [he]
  rfl

-- Sketch: Transfer the existing all-reply retry allowance through
-- the represented layout, preserving its explicit fee fields.
theorem jobRetry_layout_within {data : Data ℝ (S).N (S).p (S).q}
    {cols : Fin (S).p → ColumnTree ℝ (S).q} {FCall : ∀ i, BlockCall S i ℝ}
    (hd : data.Rep S) (hc : ∀ i, (cols i).Rep S i) (hCost T : ℕ)
    (hH : hCost ≤ Work.bitBudget d a)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Oracle.blockFee ((S).blockDim i) T))
    (axis : ∀ i, Layout S i) (gs : List (Refine.Trial (U).b.D (U).b.K)) :
    (((jobProgram j data cols FCall).withAxis axis).retryM (blocks d a j) gs).Within (opFee hCost)
      (gs.length*(jobBills j hd hc hCost T hH hF).attemptFee (U).b.K (blocks d a j)) := by
  exact ((jobProgram j data cols FCall).withAxis axis).retryM_within
    ((jobBills j hd hc hCost T hH hF).withAxis_bills axis) _ gs

end BlockFlow.Ipm.Nonlinear.Cache
