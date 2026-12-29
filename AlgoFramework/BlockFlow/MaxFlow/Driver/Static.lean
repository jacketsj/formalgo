import BlockFlow.MaxFlow.Driver.Threshold
import BlockFlow.Impl.Layout.Frame
import BlockFlow.Spec.EvalGather

/-!
# Reduced threshold static scalar layout

The retained exact integer threshold setup contains the graph,
zero lower bounds, integral capacities, demands on the common
grid, and integral 0/1 costs. Build the static L5 layout through
the opaque scalar service, using two indexed gathers over edges
and one over vertices. Groups and blocks are singleton indices.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Spec BlockFlow.Impl
open BlockFlow.Gen.BinaryRounding

variable (P : Input)

/-- Prepare the reduced singleton static layout from the retained
represented threshold data. The exact integer grid demand is
converted to a scalar using its common denominator. -/
def staticM {V : Type} (a : P.Setup) :
    Method (OpRet V) (Layout.Base V P.n P.redEdges P.redEdges P.redEdges) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let den ← Method.ask (R := OpRet V) (.const a.data.denom)
  let _ : Inhabited V := ⟨one⟩
  let cap ← Method.gather fun e : Fin P.redEdges =>
    Method.ask (R := OpRet V) (.const ((vectorFn a.data.upper e : ℤ) : ℚ))
  let w ← Method.gather fun e : Fin P.redEdges =>
    Method.ask (R := OpRet V) (.const ((vectorFn a.data.cost e : ℤ) : ℚ))
  let demand ← Method.gather fun v : Fin P.n => do
    let num ← Method.ask (R := OpRet V) (.const ((vectorFn a.data.demand v : ℤ) : ℚ))
    Method.ask (R := OpRet V) (.div num den)
  pure ⟨vectorFn a.data.graph.source, vectorFn a.data.graph.target, id, id,
    fun _ => one, w, demand, cap⟩

/-- The static layout needs only two shared constants, two
edge-indexed constant requests, and two requests per vertex. -/
def staticAskBudget : ℕ := 2 + 2 * P.redEdges + 2 * P.n

/-- Every possible scalar reply path has the same uniform bound
on its scalar asks, with all gathers traversing the index range. -/
-- Sketch: Apply the gather bound to the two constant requests and
-- the vertex demand reconstruction, then compose their allowances.
theorem staticM_within {V : Type} (a : P.Setup) (hCost : ℕ) :
    (P.staticM (V := V) a).Within (opFee hCost) P.staticAskBudget := by
  unfold staticM staticAskBudget
  refine ((Method.within_ask (R := OpRet V) (.const 1) (opFee hCost)).bind
    (m := 1 + (P.redEdges + (P.redEdges + P.n * 2))) ?_).mono (by simp [opFee]; omega)
  intro one
  letI : Inhabited V := ⟨one⟩
  refine (Method.within_ask (R := OpRet V) (.const a.data.denom) (opFee hCost)).bind
    (m := P.redEdges + (P.redEdges + P.n * 2)) ?_
  intro den
  have hcap : (Method.gather fun e : Fin P.redEdges =>
      Method.ask (R := OpRet V) (.const ((vectorFn a.data.upper e : ℤ) : ℚ))).Within
      (opFee hCost) P.redEdges := by
    simpa using (gather_within (hCost := hCost) (b := 1)
      (fun e : Fin P.redEdges => Method.within_ask
        (R := OpRet V) (.const ((vectorFn a.data.upper e : ℤ) : ℚ)) (opFee hCost)))
  refine hcap.bind (m := P.redEdges + P.n * 2) ?_
  intro cap
  have hw : (Method.gather fun e : Fin P.redEdges =>
      Method.ask (R := OpRet V) (.const ((vectorFn a.data.cost e : ℤ) : ℚ))).Within
      (opFee hCost) P.redEdges := by
    simpa using (gather_within (hCost := hCost) (b := 1)
      (fun e : Fin P.redEdges => Method.within_ask
        (R := OpRet V) (.const ((vectorFn a.data.cost e : ℤ) : ℚ)) (opFee hCost)))
  refine hw.bind (m := P.n * 2) ?_
  intro w
  have hdem := gather_within (hCost := hCost) (b := 2) (fun v : Fin P.n =>
    (Method.within_ask (R := OpRet V) (.const ((vectorFn a.data.demand v : ℤ) : ℚ))
      (opFee hCost)).bind (m := 1) (fun num => Method.within_ask
        (R := OpRet V) (.div num den) (opFee hCost)))
  exact hdem.bind (m := 0) (fun demand =>
    Method.within_pure (⟨vectorFn a.data.graph.source, vectorFn a.data.graph.target,
      id, id, fun _ => one, w, demand, cap⟩ :
      Layout.Base V P.n P.redEdges P.redEdges P.redEdges) (opFee hCost))

/-- On exact scalar replies the represented static layout equals
the reduced block instance's mathematical static data. -/
-- Sketch: Evaluate the indexed gathers, use Setup.Rep for every
-- integer field, clear the positive grid denominator and unfold
-- the reduced instance's singleton coefficient, group and block.
theorem staticM_eq (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (a : P.Setup)
    (ha : Setup.Rep P F a) :
    evalExact (P.staticM (V := ℝ) a) = Layout.base (P.reduced F hcap) P.decisionWeight := by
  have htail : vectorFn a.data.graph.source = (P.reduced F hcap).G.tail :=
    congrArg Digraph.tail ha.grid.graph
  have hhead : vectorFn a.data.graph.target = (P.reduced F hcap).G.head :=
    congrArg Digraph.head ha.grid.graph
  have hcap' : (fun e => ((vectorFn a.data.upper e : ℤ) : ℝ)) =
      (P.reduced F hcap).cap := by
    rw [ha.grid.upper]
    funext e
    rw [← P.reduced_upper_int F hcap]
    change _ = _ - 0
    rw [sub_zero]
  have hw : (fun e => ((vectorFn a.data.cost e : ℤ) : ℝ)) = P.decisionWeight := by
    rw [ha.grid.cost]
    funext e
    exact (P.decisionWeight_int e).symm
  have hμ : (0 : ℝ) < (2 : ℝ) ^ (100 * a.ell) := pow_pos (by norm_num) _
  have hd : (fun v => ((vectorFn a.data.demand v : ℤ) : ℝ) / (a.data.denom : ℝ)) =
      (P.reduced F hcap).shiftedDemand := by
    rw [ha.grid.demand, ha.grid.denom]
    funext v
    push_cast
    rw [mul_div_cancel_left₀ _ hμ.ne']
    change (P.demandInt F v : ℝ) =
      (P.reduced F hcap).demand v - P.redGraph.inflow (fun _ => 0) v
    rw [P.reduced_demand_int F hcap]
    simp [Digraph.inflow]
  simp only [staticM, evalExact_bind, evalExact_ask, evalOp, evalExact_pure, eval_gather,
    Rat.cast_one, Layout.base]
  change (⟨vectorFn a.data.graph.source, vectorFn a.data.graph.target, id, id, fun _ => 1,
    fun e => (((vectorFn a.data.cost e : ℤ) : ℚ) : ℝ),
    fun v => (((vectorFn a.data.demand v : ℤ) : ℚ) : ℝ) / ((a.data.denom : ℚ) : ℝ),
    fun e => (((vectorFn a.data.upper e : ℤ) : ℚ) : ℝ)⟩ :
      Layout.Base ℝ P.n P.redEdges P.redEdges P.redEdges) = _
  simp only [Rat.cast_intCast, Rat.cast_natCast]
  rw [htail, hhead, hw, hd, hcap']
  rfl

end BlockFlow.MaxFlow.Input
