import BlockFlow.Ipm.Nonlinear.CostTable.Provider.Map
import BlockFlow.Ipm.Nonlinear.Cache.AxisJob

/-!
# Whole local F service at a raw nonlinear job

The original cost-table services are reused for the selected
load blocks; the flow and slack fibers use the same scalar map
without a cost call. The raw job needs no cut quality premise to
supply this exact local F contract or its all-reply fee.
-/
namespace BlockFlow.Ipm.Nonlinear.CostTable.Provider
open Engine BlockFlow.Spec Saddle Rbcd BlockSolver Raw Gen.Curvature

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
local notation "sys" => saddle d a j.ok j.cuts
local notation "hyp" => safe d j.ok (qualityCert d a) j.cuts

variable {L : Layout I.J I.K} (hl : Valid L I.block) (ranks : Vector Nat I.J) (hr : RankRep L ranks)

/-- Native per-block provider prepared from the original cost table. -/
noncomputable def jobLocals (calls : Calls L ℝ) : ∀ i, Local sys i ℝ :=
  localAt (y:=j.state.y) hyp j.ok.scale hl ranks hr calls

/-- Full selected-fiber F interface, ready for Cache.jobProgram. -/
noncomputable def jobFCall (calls : Calls L ℝ) : ∀ i, Arithmetic.BlockCall sys i ℝ :=
  sourceFCall (y:=j.state.y) hyp j.ok.scale hl ranks hr calls

/-- Corresponding physical layout, with the same cost-table index. -/
noncomputable def jobAxes (calls : Calls L ℝ) : ∀ i, Arithmetic.Layout sys i :=
  axes (jobLocals j hl ranks hr calls)

-- Sketch: The job's actual cost gradient is the total-cost gradient.
-- The full provider theorem transfers the local cost specification.
theorem jobFCall_spec (calls : Calls L ℝ) (hc : LocalSpec I hl ranks hr calls) :
    ∀ i, Arithmetic.FSpec sys i (jobFCall j hl ranks hr calls i) :=
  sourceFCall_spec (y:=j.state.y) hyp j.ok.scale hl ranks hr calls d.curvature rfl hc

-- Sketch: Every selected F request pays at most the corresponding
-- block-map fee with the uniform local cost allowance.
theorem jobFCall_within (calls : Calls L ℝ) (hCost T : ℕ)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun out t => out.cost+t ≤ T)) :
    ∀ i r, (jobFCall j hl ranks hr calls i r).Within (opFee hCost)
      (Oracle.blockFee ((sys).blockDim i) T) :=
  sourceFCall_within (y:=j.state.y) hyp j.ok.scale hl ranks hr calls hCost T hc

/-- Cache-compatible instance of the complete local provider. -/
noncomputable def cachedJob (calls : Calls L ℝ) (data : Cache.Data ℝ (sys).N (sys).p (sys).q)
    (cols : Fin (sys).p → Cache.ColumnTree ℝ (sys).q) : Cache.Program sys ℝ :=
  (Cache.jobProgram j data cols (jobFCall j hl ranks hr calls)).withAxis (jobAxes j hl ranks hr calls)

-- Sketch: Exact provider correctness and layout invariance yield
-- the cached controller's representation contract on this raw job.
theorem cachedJob_rep (calls : Calls L ℝ) (hc : LocalSpec I hl ranks hr calls)
    {data : Cache.Data ℝ (sys).N (sys).p (sys).q} {cols : Fin (sys).p → Cache.ColumnTree ℝ (sys).q}
    (hd : data.Rep sys) (hcols : ∀ i, (cols i).Rep sys i) :
    (cachedJob j hl ranks hr calls data cols).Rep
      (Raw.response d j.ok (qualityCert d a) j.cuts (Driver.cutOverlap d.R) (Raw.width I)) :=
  Cache.Program.withAxis_rep (Cache.jobProgram_rep j hd hcols (jobFCall_spec j hl ranks hr calls hc)) _

-- Sketch: The capped cached retry uses the same proof-carrying
-- tape law, now with the original cost-table provider and layout.
theorem cachedJob_tape (calls : Calls L ℝ) (hc : LocalSpec I hl ranks hr calls)
    {data : Cache.Data ℝ (sys).N (sys).p (sys).q} {cols : Fin (sys).p → Cache.ColumnTree ℝ (sys).q}
    (hd : data.Rep sys) (hcols : ∀ i, (cols i).Rep sys i) (hf : Tape.Funded d a j.ok j.cuts)
    (xs : List ℕ) (i : ℕ) :
    Cache.jobTapeResult j (cachedJob j hl ranks hr calls data cols) xs i =
      BlockFlow.Gen.BinaryReplay.run xs (Tape.fundedTrialM d a j.ok j.cuts) i :=
  Cache.jobTapeResult_layout_funded j hd hcols (jobFCall_spec j hl ranks hr calls hc) _ hf xs i

end BlockFlow.Ipm.Nonlinear.CostTable.Provider
