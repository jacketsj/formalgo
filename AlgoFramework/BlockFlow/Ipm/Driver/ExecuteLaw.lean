import BlockFlow.Ipm.Driver.Execute

/-!
# The indexed call and the driver have the same visible law

The tuple returned by the actual service contains the primal point and
the three price arrays. Project those fields from a certified model reply.
The equality holds separately at every tape, before averaging.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep
open BlockFlow.Gen.Curvature BlockFlow.Algo BlockFlow.Impl BlockFlow.Rbcd Engine
open BlockFlow.Spec

variable {I : BlockInstance} {s : IpmState I} {L ε : ℝ}

/-- Remove the refinement proof and expose the six numerical arrays. -/
def visible (o : RefinementReply (costGrad I.totalCost) ε s) :
    Option (IpmPoint ℝ I.n I.m I.J) := o.map fun t => Layout.point I t.val.X t.val.y

variable {a : Schedule I} {X0 : I.Coord → ℝ} {δ ξ : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hG : I.G.Connected) (hm : 1 ≤ (I.m : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : Fin I.J → ℝ)
    (hlin : ∀ z, costGrad I.totalCost z = w)
    (facts : StageFacts a (costGrad I.totalCost) X0 ε δ ξ)
    {phase : Phase} {n : ℕ}
    (hs : ActiveInv a (costGrad I.totalCost) ε phase n s)
    (c : LinearCallInput s w L ε hs.ipm.1.tau_pos.le)
    (hb : Function.Bijective I.block)
    (rows : Vector (List (Fin (I.n + I.m))) c.cuts.length)
    (hc : Layout.Rows c.cuts rows)

include hc

-- Sketch: Both success and failure follow the same solveVal output.
theorem execute_visible (gs : List c.plan.Trial) :
    evalExact (c.execute hb rows gs) =
      visible (decodeLinearCall hcurv hG hm hε0 hε1 w hlin facts hs c gs) := by
  rw [c.execute_eq hb rows hc hm]
  unfold decodeLinearCall LinearCallInput.nextPoint
  split <;> rename_i hr <;> conv_lhs => rw [hr]
  all_goals rfl

-- Sketch: Map the pointwise identity over the common tape distribution.
theorem execute_law (t : ℕ) :
    (c.plan.tape t).map (fun gs => evalExact (c.execute hb rows gs)) =
      (linearCallLaw hcurv hG hm hε0 hε1 w hlin facts hs c t).map visible := by
  rw [linearCallLaw, PMF.map_comp]
  exact congrArg (PMF.map · (c.plan.tape t))
    (funext (execute_visible hcurv hG hm hε0 hε1 w hlin facts hs c hb rows hc))

include hcurv hG hm hε0 hε1 hlin facts in
-- Sketch: On the certified nonfailure event, exhibit the actual
-- progressed state behind the output arrays.
theorem execute_almost (t : ℕ) :
    Almost ((c.plan.tape t).map (fun gs => evalExact (c.execute hb rows gs)))
      (fun o => ∃ u, RefineOK (costGrad I.totalCost) ε s u ∧
        o = some (Layout.point I u.X u.y))
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ t)) := by
  rw [execute_law hcurv hG hm hε0 hε1 w hlin facts hs c hb rows hc]
  apply Almost.map
  refine (linearCallLaw_almost hcurv hG hm hε0 hε1 w hlin facts hs c t).monoOn ?_
  rintro (_ | ⟨u, hu⟩) _ h
  · exact False.elim (h rfl)
  · exact ⟨u, hu, rfl⟩

end BlockFlow.Ipm.Driver
