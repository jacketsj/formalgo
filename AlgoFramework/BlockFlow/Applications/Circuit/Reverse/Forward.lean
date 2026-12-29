import BlockFlow.Applications.Circuit.Basic
import BlockFlow.Spec.Eval

/-! # Shared forward circuit evaluation

The supplied literal representation maps circuit constants to
already represented scalar inputs. All arithmetic on the opaque
scalar type uses the scalar service. One table entry is appended
per vertex, regardless of how often subsequent gates read it.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec

variable {J n : ℕ} {V : Type}

def evalGateM (g : Gate J n) (literal : ℝ → V) (x : Fin J → V)
    (v : Vector V n) : Method (OpRet V) V :=
  match g with
  | .input j => pure (x j)
  | .constant a _ => pure (literal a)
  | .add i j => Method.ask (R := OpRet V) (.add v[i.val] v[j.val])
  | .mul i j => Method.ask (R := OpRet V) (.mul v[i.val] v[j.val])
  | .div i j => Method.ask (R := OpRet V) (.div v[i.val] v[j.val])

def forwardM (literal : ℝ → V) (x : Fin J → V) : {n : ℕ} → DAG J n →
    Method (OpRet V) (Vector V n)
  | _, .empty => pure #v[]
  | _, .snoc earlier g => do
    let v ← forwardM literal x earlier
    let a ← evalGateM g literal x v
    pure (v.push a)

theorem evalGateM_exact (g : Gate J n) (x : Fin J → ℝ) (v : Vector ℝ n) :
    evalExact (evalGateM g id x v) = g.eval x v := by
  cases g <;> rfl

-- Sketch: Exact evaluation of the new gate extends the shared
-- table by exactly the same entry as mathematical DAG evaluation.
theorem forwardM_exact (d : DAG J n) (x : Fin J → ℝ) :
    evalExact (forwardM id x d) = d.values x := by
  induction d with
  | empty => rfl
  | snoc earlier gate ih =>
    simp only [forwardM,evalExact_bind,evalExact_pure,evalGateM_exact,ih,DAG.values]

theorem evalGateM_work (g : Gate J n) (literal : ℝ → V) (x : Fin J → V)
    (v : Vector V n) (hCost : ℕ) :
    (evalGateM g literal x v).Within (opFee hCost) 1 := by
  cases g <;> simp only [evalGateM] <;>
    first | exact Method.within_pure _ _ | exact Method.within_ask _ _

theorem forwardM_work (d : DAG J n) (literal : ℝ → V) (x : Fin J → V) (hCost : ℕ) :
    (forwardM literal x d).Within (opFee hCost) n := by
  induction d with
  | empty => exact Method.within_pure _ _
  | snoc earlier gate ih =>
    simp only [forwardM]
    exact ih.bind fun v =>
      (evalGateM_work gate literal x v hCost).bind (m := 0) fun _ => Method.within_pure _ _

end BlockFlow.Applications.Circuit.Reverse
