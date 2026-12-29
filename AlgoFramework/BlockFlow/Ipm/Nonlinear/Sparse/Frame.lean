import BlockFlow.Ipm.Nonlinear.Sparse.Fee
import BlockFlow.Ipm.Nonlinear.Raw.Record
import BlockFlow.Ipm.Nonlinear.CostTable.Service

/-! # Preparing the actual guarded refinement

Any enumeration of the cut rows can be used. The scalar frame reads
the gradient obtained by evaluating the original cost blocks once at
the trimmed point. This includes all samples that pass the guards.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Impl Driver Loop Spec Gen.Curvature Raw

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

abbrev CutRows := Vector (List (Fin (I.n + I.m))) j.cuts.length
noncomputable abbrev systemFor := saddle d a j.ok j.cuts
noncomputable abbrev parameter := params d j.state (cutQuality d.R a) j.cuts
noncomputable abbrev atPoint := point d j.state

noncomputable def frame (rows : CutRows j) (w : Fin I.J → ℝ) :=
  Layout.frame (I := singles I) Function.bijective_id (atPoint j).X j.state.y
    (stage j.state.st) w rows (parameter j).alpha (parameter j).h (parameter j).mu

theorem frame_rep {rows : CutRows j} (hr : Layout.Rows j.cuts rows) (w : Fin I.J → ℝ) :
    (frame j rows w).Rep (singles I) (atPoint j).X j.state.y
      (stage j.state.st) w j.cuts (parameter j).alpha (parameter j).h (parameter j).mu :=
  Layout.frame_rep (I := singles I) Function.bijective_id _ _ _ w hr _ _ _

variable {L : CostTable.Layout I.J I.K} (calls : CostTable.Calls L ℝ)

noncomputable def sourceM (rows : CutRows j) :
    Method (OpRet ℝ) (IpmIn ℝ I.n I.m I.J j.cuts.length I.J) := do
  let value ← CostTable.fullM L calls (I.loadOf (atPoint j).X)
  pure (frame j rows value.2)

noncomputable def dataM (rows : CutRows j) := do
  let x ← sourceM j calls rows
  buildM x (coordNumberWith (Ipm.Saddle.coordNum I))
    (priceNumberWith (Ipm.Saddle.cutNum I j.cuts.length)) (systemFor j).blk

variable {calls} {hl : CostTable.Valid L I.block} {ranks : Vector ℕ I.J}
    {hh : CostTable.RankRep L ranks} (hc : CostTable.LocalSpec I hl ranks hh calls)

include hc

theorem source_rep {rows : CutRows j} (hr : Layout.Rows j.cuts rows) :
    (evalExact (sourceM j calls rows)).Rep (singles I) (atPoint j).X j.state.y
      (stage j.state.st) (costGrad I.totalCost (I.loadOf (atPoint j).X)) j.cuts
        (parameter j).alpha (parameter j).h (parameter j).mu := by
  have hp : ∀ t, 0 < I.loadOf (atPoint j).X t :=
    fun t => j.ok.range.pos (.inr (.inr t))
  rw [sourceM, evalExact_bind, CostTable.fullM_curvature I hl ranks hh calls hc d.curvature _ hp,
    evalExact_pure]
  exact frame_rep j hr _

-- Sketch: The guards prove the saddle hypotheses even on a poor
-- sample. Apply the nonlinear build theorem to the prepared frame.
theorem data_rep {rows : CutRows j} (hr : Layout.Rows j.cuts rows) :
    let u := evalExact (dataM j calls rows)
    u.Rep (systemFor j) ∧
      ∀ i, StrictMono fun k : Fin (u.columns i).length => ((u.columns i).get k).1 := by
  unfold dataM
  rw [evalExact_bind]
  exact build_rep_with (safe d j.ok (qualityCert d a) j.cuts) j.ok.scale (source_rep j hc hr)

end BlockFlow.Ipm.Nonlinear.Sparse
