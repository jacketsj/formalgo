import BlockFlow.Gen.ForestRoute.PostorderInvariant
import BlockFlow.Spec.Eval

/-!
# D12: opaque scalar routing through a represented postorder

The fixed parent arcs route a child residual to its parent,
using only scalar additions and subtractions. Initial residual
and correction tables are materialized with charged indexed
storage. Each visit has a constant local storage allowance
and at most two opaque scalar requests.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute

variable {n m : ℕ}

/-- Represented residual and correction tables. -/
structure ScalarRouteState (V : Type) (n m : ℕ) where
  residual : Vector V n
  correction : Vector V m

/-- One postorder visit. A root leaves its tables unchanged;
a nonroot writes its parent's updated residual, clears its
own residual, and records the signed correction. -/
def scalarRouteStepM {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (zero : V) (v : Fin n) (s : ScalarRouteState V n m) :
    Method (OpRet V) (Charged (ScalarRouteState V n m)) :=
  match p.parent v with
  | none => pure (Charged.pay 2 s)
  | some a => do
    let u := x.graph.head a
    let q := vectorFn s.residual v
    let r ← Method.ask (R := OpRet V) (.add (vectorFn s.residual u) q)
    let z ← if a.2 then Method.ask (R := OpRet V) (.sub zero q) else pure q
    pure (Charged.pay 12
      ⟨(s.residual.set u.val r).set v.val zero, s.correction.set a.1.val z⟩)

/-- Actual charged traversal of the represented postorder. -/
def scalarRouteFoldM {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (zero : V) : List (Fin n) → ScalarRouteState V n m →
      Method (OpRet V) (Charged (ScalarRouteState V n m))
  | [], s => pure (Charged.free s)
  | v :: vs, s => do
    let u ← scalarRouteStepM x p zero v s
    let z ← scalarRouteFoldM x p zero vs u.value
    pure (u.thenDo fun _ => z)

/-- Allocate and fill the initial residual table, allocate the
zero correction table, and route once in the represented postorder. -/
def scalarRouteM {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (b : Fin n → V) : Method (OpRet V) (Charged (Vector V m)) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let d := vectorPlan (fun v => Charged.pay 1 (b v)) zero
  let corr := Charged.pay m (Vector.replicate m zero)
  let out ← scalarRouteFoldM x p zero p.vertices ⟨d.value, corr.value⟩
  pure (d.thenDo fun _ => corr.thenDo fun _ => out.map ScalarRouteState.correction)

/-- The scalar work of a postorder visit is at most two requests. -/
-- Sketch: Inspect the root branch and the sign of the parent arc.
theorem scalarRouteStepM_within {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (zero : V) (v : Fin n) (s : ScalarRouteState V n m) (hCost : ℕ) :
    (scalarRouteStepM x p zero v s).Within (opFee hCost) 2 := by
  unfold scalarRouteStepM
  split
  · exact Method.within_pure _ _
  · refine (Method.within_ask (R := OpRet V) _ (opFee hCost)).bind (m := 1) ?_
    intro r
    split
    · exact (Method.within_ask (R := OpRet V) _ (opFee hCost)).bind (m := 0)
        (fun _ => Method.within_pure _ _)
    · exact Method.within_pure _ _

/-- One postorder visit records its fixed indexed storage work. -/
-- Sketch: Every parent/sign branch uses at most the stated fee.
theorem scalarRouteStepM_work {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (zero : V) (v : Fin n) (s : ScalarRouteState V n m) :
    (scalarRouteStepM x p zero v s).Ensures (fun z => z.cost ≤ 12) := by
  unfold scalarRouteStepM
  split
  · exact (by decide : 2 ≤ 12)
  · simp only [Method.ensures_bind, Method.ensures_ask]
    intro r
    split
    · intro z
      exact le_rfl
    · exact le_rfl

/-- The total scalar allowance of any postorder list. -/
-- Sketch: Each visit has uniform fee at most two.
theorem scalarRouteFoldM_within {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (zero : V) (vs : List (Fin n)) (s : ScalarRouteState V n m) (hCost : ℕ) :
    (scalarRouteFoldM x p zero vs s).Within (opFee hCost) (2 * vs.length) := by
  induction vs generalizing s with
  | nil => exact Method.within_pure _ _
  | cons v vs ih =>
    simp only [scalarRouteFoldM, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (scalarRouteStepM_within x p zero v s hCost).bind (m := 2 * vs.length) fun u =>
      (ih u.value).bind (m := 0) (fun _ => Method.within_pure _ _)

/-- Scalar requests of the full route consist of one zero constant
and at most two operations per postorder entry. -/
-- Sketch: Charge the constant and postorder traversal separately.
theorem scalarRouteM_within {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (b : Fin n → V) (hCost : ℕ) :
    (scalarRouteM x p b).Within (opFee hCost) (1 + 2 * p.vertices.length) := by
  unfold scalarRouteM
  refine (Method.within_ask (R := OpRet V) _ (opFee hCost)).bind ?_
  intro zero
  exact (scalarRouteFoldM_within x p zero p.vertices _ hCost).bind (m := 0)
    (fun _ => Method.within_pure _ _)

/-- The full traversal records the fixed work of each indexed visit. -/
-- Sketch: Compose the per-step recorded charges recursively.
theorem scalarRouteFoldM_work {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (zero : V) (vs : List (Fin n)) (s : ScalarRouteState V n m) :
    (scalarRouteFoldM x p zero vs s).Ensures (fun z => z.cost ≤ 12 * vs.length) := by
  induction vs generalizing s with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [scalarRouteFoldM, Method.ensures_bind, Method.ensures_pure]
    refine (scalarRouteStepM_work x p zero v s).weaken ?_
    intro u hu
    exact (ih u.value).weaken (fun _ hz => by
      simp only [Charged.thenDo_cost, List.length_cons, Nat.mul_succ]
      omega)

/-- The full route includes allocation, indexed input reads and
all postorder work in its recorded storage allowance. -/
-- Sketch: Initial vector construction costs at most 4n,
-- correction allocation m, and each visit at most twelve.
theorem scalarRouteM_work {V : Type} (x : Euler.Input n m) (p : Postorder n m)
    (b : Fin n → V) :
    (scalarRouteM x p b).Ensures (fun z => z.cost ≤ 4 * n + m + 12 * p.vertices.length) := by
  unfold scalarRouteM
  simp only [Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  intro zero
  refine (scalarRouteFoldM_work x p zero p.vertices _).weaken ?_
  intro z hz
  have hv := vectorPlan_cost_le (fun v => Charged.pay 1 (b v)) zero (fee := 1)
    (fun _ => le_rfl)
  simp only [Charged.thenDo_cost, Charged.pay_cost, Charged.map_cost]
  omega

end BlockFlow.Impl.Fair
