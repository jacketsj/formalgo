import BlockFlow.Ipm.Nonlinear.Sparse.SetupFee

/-! # Composed scalar allowance of a full guarded refinement -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw Cache Gen
open Rbcd BlockSolver BlockSolver.Arithmetic Engine.Independent

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Job d a)
    {L : CostTable.Layout I.J I.K} (calls : CostTable.Calls L ℝ)
    (rows : CutRows j) (FCall : ∀ i, BlockCall (systemFor j) i ℝ)

local notation "S" => systemFor j
local notation "U" => config d a j.ok j.cuts
local notation "B" => (2*cutOverlap d.R+1)

noncomputable def stepFee (hCost T n : ℕ) :=
  CostTable.fullFee I.J I.K T + (buildFee I (cutOverlap d.R) +
    (4*((S).N*B)+4*(S).p + (n * oneTrial j hCost T + finishFee (d := d))))

variable {calls rows FCall} {hl : CostTable.Valid L I.block} {ranks : Vector ℕ I.J}
    {hh : CostTable.RankRep L ranks} (hc : CostTable.LocalSpec I hl ranks hh calls)
    (hr : Layout.Rows j.cuts rows)

include hc hr

-- Sketch: Linking with the exact service supplies the representation
-- facts for intermediate arrays. Retries are priced for all answers,
-- and the frame already available at entry is reused at exit.
theorem step_within (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a)
    (hcall : ∀ b z, (calls b z).Accounts (opFee hCost) (fun r t => r.cost + t ≤ T))
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Oracle.blockFee ((S).blockDim i) T))
    (gs : TrialList j) :
    ((stepM j calls rows FCall gs).link exact).Within (opFee hCost)
      (stepFee j hCost T gs.length) := by
  have hx := source_rep j hc hr
  have hd := data_rep j hc hr
  rw [dataM, evalExact_bind] at hd
  unfold stepM stepFee
  rw [Method.link_bind]
  refine (link_exact_within (source_within j calls rows hCost T hl hcall)).bind_ensures
    (link_exact_eval _) ?_
  intro x he
  subst x
  rw [Method.link_bind]
  refine (build_within_with (safe d j.ok (qualityCert d a) j.cuts) j.ok.scale hx
    j.fits.sparse hCost).bind_ensures (link_exact_eval _) ?_
  intro data he
  subst data
  rw [Method.link_bind]
  refine (link_exact_within ((columnsM_within _ hCost).mono
    (columnsFee_le hd.1 (jobRowSupport j)))).bind_ensures (link_exact_eval _) ?_
  intro cols he
  subst cols
  rw [Method.link_bind]
  refine (link_exact_within (trials_within j FCall hd.1 (columnsM_spec hd.1 hd.2)
    hCost T hH hF gs)).bind ?_
  intro z
  obtain ⟨w,hw⟩ := source_frame j calls rows
  rw [hw]
  exact link_exact_within (finish_within j rows hCost hr w z)

end BlockFlow.Ipm.Nonlinear.Sparse
