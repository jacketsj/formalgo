import BlockFlow.Spec.EvalGather
import BlockFlow.Impl.Layout.Frame

/-!
# Stage changes on represented primal and dual arrays

Halving touches the penalty coordinates only. Dropping them installs
a common zero. A retry after an objective test doubles the scale and
all three price arrays, retaining the same primal point.
-/

namespace BlockFlow.Impl.Stage

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m J : ℕ}

/-- Persistent fields changed by refinements or stage boundaries. -/
structure Frame (V : Type) (n m J : ℕ) where
  params : Layout.Stage V m J
  point : IpmPoint V n m J

/-- One multiplication per stored coordinate. -/
def scale (a : V) (x : Fin n → V) : Method (OpRet V) (Fin n → V) :=
  Method.gather (fun i => Method.ask (R := OpRet V) (.mul a (x i)))

/-- Halve the three penalty components, leaving the iterate untouched. -/
def halve (f : Frame V n m J) : Method (OpRet V) (Frame V n m J) := do
  let a ← Method.ask (R := OpRet V) (.const (1 / 2))
  let x ← scale a f.params.flow
  let y ← scale a f.params.slack
  let z ← scale a f.params.load
  pure ⟨⟨x, y, z, f.params.tau⟩, f.point⟩

/-- Switch to the objective with zero penalties. -/
def dropPenalty (f : Frame V n m J) : Method (OpRet V) (Frame V n m J) := do
  let a ← Method.ask (R := OpRet V) (.const 0)
  pure ⟨⟨fun _ => a, fun _ => a, fun _ => a, f.params.tau⟩, f.point⟩

/-- Advance the objective stage after a retry. -/
def double (f : Frame V n m J) : Method (OpRet V) (Frame V n m J) := do
  let a ← Method.ask (R := OpRet V) (.const 2)
  let tau ← Method.ask (R := OpRet V) (.mul a f.params.tau)
  let (x, y, z, u, v, w) := f.point
  let u' ← scale a u
  let v' ← scale a v
  let w' ← scale a w
  pure ⟨{f.params with tau := tau}, x, y, z, u', v', w'⟩

-- Sketch: Gather visits each input position once.
theorem scale_within (a : V) (x : Fin n → V) (hCost : ℕ) :
    (scale a x).Within (opFee hCost) n := by
  unfold scale
  refine Method.Within.mono (n := n * 1) ?_ (by omega)
  exact gather_within (fun _ => Method.within_ask _ _)

-- Sketch: One constant followed by three independent traversals.
theorem halve_within (f : Frame V n m J) (hCost : ℕ) :
    (halve f).Within (opFee hCost) (1 + (m + (m + J))) := by
  unfold halve
  refine (Method.within_ask _ _).bind ?_
  intro a
  refine (scale_within _ _ _).bind fun x => ?_
  refine (scale_within _ _ _).bind fun y => ?_
  exact (scale_within _ _ _).bind (m := 0) fun _ => Method.within_pure _ _

omit [Inhabited V] in
-- Sketch: The same zero supplies every now inactive penalty.
theorem drop_within (f : Frame V n m J) (hCost : ℕ) :
    (dropPenalty f).Within (opFee hCost) 1 := by
  exact (Method.within_ask _ _).bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: One constant, one scalar multiplication and three price scans.
theorem double_within (f : Frame V n m J) (hCost : ℕ) :
    (double f).Within (opFee hCost) (1 + (1 + (n + (m + J)))) := by
  unfold double
  refine (Method.within_ask _ _).bind ?_
  intro a
  refine (Method.within_ask _ _).bind ?_
  intro tau
  refine (scale_within _ _ _).bind fun u => ?_
  refine (scale_within _ _ _).bind fun v => ?_
  exact (scale_within _ _ _).bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Each output index reads its corresponding input.
theorem scale_eval (a : ℝ) (x : Fin n → ℝ) :
    evalExact (scale a x) = fun i => a * x i := by
  rw [scale, eval_gather]
  rfl

end BlockFlow.Impl.Stage
