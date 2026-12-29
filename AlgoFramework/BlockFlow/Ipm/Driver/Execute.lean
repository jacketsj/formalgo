import BlockFlow.Impl.Layout.Represented
import BlockFlow.Ipm.Driver.IndexedCall
import BlockFlow.Ipm.Driver.BudgetSize

/-!
# Executing a refinement from the cut rows

Given a sparse enumeration of each cut, build the input using the
actual incidence and grouping transposes. The exact service then
reconstructs the same point as the mathematical plan, on every tape.
-/

namespace BlockFlow.Ipm.Driver.LinearCallInput

open Engine BlockFlow.Spec BlockFlow.Impl BlockFlow.Algo BlockFlow.Ipm.Saddle
  BlockFlow.Ipm.Loop BlockFlow.Rbcd

variable {I : BlockInstance} {s : IpmState I} {w : Fin I.J → ℝ}
  {L ε : ℝ} {hτ : 0 ≤ s.st.tau} (c : LinearCallInput s w L ε hτ)
  (hb : Function.Bijective I.block)
  (rows : Vector (List (Fin (I.n + I.m))) c.cuts.length)

/-- The represented call frame in the scalar model. -/
noncomputable def input := Layout.frame hb (trimState s c.lam).X s.y s.st w rows
  c.params.alpha c.params.h c.params.mu

-- Sketch: The static tables depend only on the instance. Only cut
-- rows need a representation hypothesis from the producer.
theorem input_rep (hc : Layout.Rows c.cuts rows) :
    (c.input hb rows).Rep I (trimState s c.lam).X s.y s.st w c.cuts
      c.params.alpha c.params.h c.params.mu :=
  Layout.frame_rep hb _ _ _ _ hc _ _ _

-- Sketch: The refinement budget is at least one. The total rate
-- multiplier is positive at every nonnegative row bound.
theorem rate_positive (hm : 1 ≤ (I.m : ℝ)) : 0 < c.plan.B' := by
  have hell : 0 ≤ c.params.ell := by linarith [c.params_valid.ell_lo]
  have hu := refinementU_ge_one I hm c.cuts.length hell
    (show 0 ≤ (2 * c.overlap + 1 : ℝ) by positivity)
  change 0 < Budget.rate (refinementU I c.cuts.length c.params (2 * c.overlap + 1))
    ((2 * c.overlap + 1 : ℕ) : ℝ)
  unfold Budget.rate
  have hu' := lt_of_lt_of_le zero_lt_one hu
  positivity

/-- Actual indexed service before specialising its replies. -/
noncomputable def execute (gs : List c.plan.Trial) :=
  sparseRefine c.saddle rfl rfl rfl (c.input hb rows) c.plan.η c.plan.B' c.plan.Bcut
    c.plan.D c.plan.nUp c.plan.nDown c.plan.nBis c.plan.K gs

/-- The point projection of the accepted iterate or failure. -/
noncomputable def nextPoint (gs : List c.plan.Trial) : Option (IpmPoint ℝ I.n I.m I.J) :=
  (c.plan.result c.saddle c.data gs).map fun z =>
    let t := linearResult s c.lam c.cuts c.params z.1 z.2
    Layout.point I t.X t.y

-- Sketch: Substitute the full method simulation. The original refinement
-- specification works for any represented system, in particular the one
-- used by the model call regardless of the enumeration of cut rows.
theorem execute_eq (hc : Layout.Rows c.cuts rows) (hm : 1 ≤ (I.m : ℝ))
    (gs : List c.plan.Trial) :
    evalExact (c.execute hb rows gs) = c.nextPoint gs := by
  rw [execute, sparseRefine_eq]
  exact evalExact_of_link (refineStepM_spec I _ _ _ _ _ c.hyp hτ _ (c.input_rep hb rows hc)
    c.plan.η (c.rate_positive hm) c.plan.Bcut c.plan.D c.plan.nUp c.plan.nDown
    c.plan.nBis c.plan.K gs c.data c.data_rep)

-- Sketch: Use the accepted input representation in the indexed fee theorem.
theorem execute_within (hc : Layout.Rows c.cuts rows) (retries hCost : ℕ)
    {gs : List c.plan.Trial} (hgs : gs ∈ (c.plan.tape retries).support) :
    ((c.execute hb rows gs).link exact).Within (opFee hCost) (c.refineCost retries hCost) :=
  c.indexed_within _ (c.input_rep hb rows hc) retries hCost hgs

end BlockFlow.Ipm.Driver.LinearCallInput
