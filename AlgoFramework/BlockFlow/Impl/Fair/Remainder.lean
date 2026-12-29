import BlockFlow.Impl.CMGPrep.Incidence
import BlockFlow.Approx.Fair.Fixed

/-!
# D12: exact remainder of a represented routing

One incidence traversal computes all vertex inflows, then
one indexed gather subtracts these from the requested demand.
This shared operation is used by residual correction.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Impl.CMGPrep BlockFlow.Approx.Fair

variable {n m : ℕ} (G : Digraph n m)

/-- Compute the remaining demand by an incidence scan and indexed
vertex subtraction. -/
def remainderM {V : Type} [Inhabited V] (b : Fin n → V) (f : Fin m → V) :
    Method (OpRet V) (Fin n → V) := do
  let inflow ← inflowM G f
  Method.gather fun v => Method.ask (R := OpRet V) (.sub (b v) (inflow v))

/-- One scalar subtraction per vertex after the inflow scan. -/
-- Sketch: Compose the existing incidence and uniform gather allowances.
theorem remainderM_within {V : Type} [Inhabited V] (b : Fin n → V) (f : Fin m → V)
    (hCost : ℕ) :
    (remainderM G b f).Within (opFee hCost) (1 + 2 * m + n) := by
  unfold remainderM
  refine (inflowM_within G f hCost).bind (m := n) ?_
  intro inflow
  simpa using (gather_within (hCost := hCost) (b := 1)
    (fun v : Fin n => Method.within_ask (R := OpRet V) (.sub (b v) (inflow v)) (opFee hCost)))

/-- Its exact evaluation is the mathematical residual demand. -/
-- Sketch: Substitute the incidence evaluation and the gathered subtractions.
theorem remainderM_eval (b : Fin n → ℝ) (f : Fin m → ℝ) :
    evalExact (remainderM G b f) = remainder G b f := by
  simp only [remainderM, evalExact_bind, eval_gather]
  change (fun v => b v - evalExact (inflowM G f) v) = _
  rw [inflowM_eval]
  rfl

end BlockFlow.Impl.Fair
