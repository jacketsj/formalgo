import BlockFlow.Impl.Stage.Change
import BlockFlow.Algo.Ipm

/-!
# Stage changes preserve the schedule representation

The numerical frame omits proofs and the mathematical accuracy
budget. Its penalty arrays, scale, point and prices suffice for
all three deterministic changes.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop

variable {I : BlockInstance} {a : Schedule I} {s : IpmState I}

/-- Observe all mutable numerical fields of an active state. -/
def view (s : IpmState I) : Frame ℝ I.n I.m I.J :=
  ⟨Layout.stage I s.st, Layout.point I s.X s.y⟩

-- Sketch: Multiplying each penalty by one half advances its exponent.
private theorem half_eq (x : ℝ) (k : ℕ) :
    ((↑(1 / 2 : ℚ) : ℝ) * (x / 2 ^ k)) = x / 2 ^ (k + 1) := by
  push_cast
  rw [pow_succ]
  ring

-- Sketch: Split the coordinate type into the stored penalty arrays.
theorem halve_eq {k : ℕ} (hs : s.st = a.stage (.penalty k)) :
    evalExact (halve (view s)) =
      view (enterStage a (.penalty (k + 1)) s.X s.y) := by
  simp only [halve, view, hs, enterStage, Layout.stage, Schedule.stage, evalExact_bind,
    evalExact_pure, evalExact_ask, evalOp, scale_eval]
  simp only [half_eq]

-- Sketch: At the switch both phases have the same scale.
theorem drop_eq {k : ℕ} (hs : s.st = a.stage (.penalty k)) :
    evalExact (dropPenalty (view s)) =
      view (enterStage a (.objective 0) s.X s.y) := by
  simp only [evalExact_bind, evalExact_pure, evalExact_ask,
    dropPenalty, view, hs, enterStage, Layout.stage, Schedule.stage, evalOp]
  norm_num

-- Sketch: Scale and prices double together, and objective penalties stay zero.
theorem double_eq {k : ℕ} (hs : s.st = a.stage (.objective k)) :
    evalExact (double (view s)) =
      view (enterStage a (.objective (k + 1)) s.X (fun i => 2 * s.y i)) := by
  have he : 2 * (2 ^ k * a.initial.tau) = 2 ^ (k + 1) * a.initial.tau := by ring
  simp only [evalExact_bind, evalExact_pure, evalExact_ask,
    double, view, hs, enterStage, Layout.stage, Layout.point, Schedule.stage,
    evalOp, scale_eval]
  norm_num [he]

end BlockFlow.Impl.Stage
