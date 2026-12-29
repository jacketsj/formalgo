import BlockFlow.Ipm.Driver.Controller

/-!
# Reconstructing a mathematical point for the conditional law

The represented cursor determines all quantities needed at an
active state. The phase and countdown uniquely fix the stage and
the error budget. The six arrays determine the primal point and prices.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

/-- Reassemble the disjoint coordinate and row types for the analysis. -/
noncomputable def restore (c : Cursor ℝ I.n I.m I.J) : IpmState I :=
  let (x,y,z,u,v,w) := c.frame.point
  ⟨I.mkCoord x y z, Sum.elim u (Sum.elim v w), d.schedule.stage c.phase,
    d.schedule.gamma c.left⟩

-- Sketch: All active fields are determined by their projections,
-- including the two fields fixed by the schedule.
theorem restore_view {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) :
    d.restore ⟨p, r, view s⟩ = s := by
  have hx : I.mkCoord (I.flowOf s.X) (I.slackOf s.X) (I.loadOf s.X) = s.X := by
    funext i
    rcases i with _ | _ | _ <;> rfl
  have hy : Sum.elim (fun i => s.y (.inl i))
      (Sum.elim (fun i => s.y (.inr (.inl i))) (fun i => s.y (.inr (.inr i)))) = s.y := by
    funext i
    rcases i with _ | _ | _ <;> rfl
  simp only [restore, view, Layout.point, hx, hy, ← hs.stage_eq, ← hs.gamma_eq]

end BlockFlow.Ipm.Driver.LinearProblem
