import BlockFlow.Ipm.Nonlinear.Cache.Check
import BlockFlow.Impl.CMGPrep.Incidence
import BlockFlow.Core.Problem

/-!
# Actual strict feasibility guard

Before evaluating local cost gradients, check both open edge
bounds and all vertex balance equations. The guard uses one
incidence scan and explicit comparisons on the resulting inflows.
It is valid even on arbitrary numerical inputs.
-/
namespace BlockFlow.Ipm.Nonlinear.Stage
open Engine BlockFlow.Spec BlockFlow.Impl.CMGPrep
open BlockFlow.Ipm.Nonlinear.Cache

/-- The edge must be strictly between both given bounds. -/
def edgeOkM {V : Type} (lower upper f : V) : Method (OpRet V) Bool := do
  let lo : Bool ← Method.ask (R := OpRet V) (.le f lower)
  let hi : Bool ← Method.ask (R := OpRet V) (.le upper f)
  pure (!lo && !hi)

-- Sketch: Negate the two weak reverse inequalities.
theorem edgeOkM_eval (lower upper f : ℝ) :
    evalExact (edgeOkM lower upper f) = true ↔ lower < f ∧ f < upper := by
  simp [edgeOkM,evalOp]

-- Sketch: Precisely two comparison requests.
theorem edgeOkM_within {V : Type} (lower upper f : V) (hCost : ℕ) :
    (edgeOkM lower upper f).Within (opFee hCost) 2 := by
  unfold edgeOkM
  refine (Method.within_ask (R := OpRet V) (.le f lower) (opFee hCost)).bind (m := 1) ?_
  intro lo
  exact (Method.within_ask (R := OpRet V) (.le upper f) (opFee hCost)).bind (m := 0)
    (fun _ => Method.within_pure _ _)

/-- Equality is checked by two opposite ordinary comparisons. -/
def equalM {V : Type} (x y : V) : Method (OpRet V) Bool := do
  let le : Bool ← Method.ask (R := OpRet V) (.le x y)
  let ge : Bool ← Method.ask (R := OpRet V) (.le y x)
  pure (le && ge)

-- Sketch: Mutual comparison is equivalent to equality.
theorem equalM_eval (x y : ℝ) : evalExact (equalM x y) = true ↔ x = y := by
  simp [equalM,evalOp]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le,h.ge⟩⟩

-- Sketch: Two comparisons and pure conjunction.
theorem equalM_within {V : Type} (x y : V) (hCost : ℕ) :
    (equalM x y).Within (opFee hCost) 2 := by
  unfold equalM
  refine (Method.within_ask (R := OpRet V) (.le x y) (opFee hCost)).bind (m := 1) ?_
  intro le
  exact (Method.within_ask (R := OpRet V) (.le y x) (opFee hCost)).bind (m := 0)
    (fun _ => Method.within_pure _ _)

/-- The complete strict-feasibility guard with supplied scalar arrays. -/
def strictM {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)
    (lower upper f : Fin m → V) (demand : Fin n → V) : Method (OpRet V) Bool := do
  let ok ← allM (fun e => edgeOkM (lower e) (upper e) (f e)) (List.finRange m)
  let inflow ← inflowM G f
  let balanced ← allM (fun v => equalM (inflow v) (demand v)) (List.finRange n)
  pure (ok && balanced)

-- Sketch: The edge scan checks strict bounds, while the incidence
-- scan and vertex comparisons check exact balance.
theorem strictM_spec (I : BlockInstance) (f : Fin I.m → ℝ) :
    evalExact (strictM I.G I.lower I.upper f I.demand) = true ↔ I.StrictlyFeasible f := by
  simp only [strictM,evalExact_bind,evalExact_pure,inflowM_eval,Bool.and_eq_true,allM_eval,
    List.mem_finRange,true_implies,edgeOkM_eval,equalM_eval,BlockInstance.StrictlyFeasible]

/-- Scalar fee of the complete strict guard. -/
def strictFee (n m : ℕ) := 1+4*m+2*n

-- Sketch: Two comparisons per edge, one incidence scan, and
-- two comparisons per vertex give the fee on every reply.
theorem strictM_within {V : Type} [Inhabited V] {n m : ℕ} (G : Digraph n m)
    (lower upper f : Fin m → V) (demand : Fin n → V) (hCost : ℕ) :
    (strictM G lower upper f demand).Within (opFee hCost) (strictFee n m) := by
  unfold strictM strictFee
  have he := (allM_within (fun e => edgeOkM (lower e) (upper e) (f e)) (List.finRange m)
    hCost (fun _ => 2) (fun e => edgeOkM_within (lower e) (upper e) (f e) hCost)).mono
      (show _ ≤ 2*m by simp [Nat.mul_comm])
  refine (he.bind (m := 1+2*m+n*2) ?_).mono (by omega)
  intro ok
  refine (inflowM_within G f hCost).bind (m := n*2) ?_
  intro inflow
  have hv := (allM_within (fun v => equalM (inflow v) (demand v)) (List.finRange n)
    hCost (fun _ => 2) (fun v => equalM_within (inflow v) (demand v) hCost)).mono
      (show _ ≤ n*2 by simp)
  exact hv.bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Stage
