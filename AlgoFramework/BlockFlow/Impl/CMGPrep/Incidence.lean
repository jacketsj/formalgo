import BlockFlow.Spec.EvalGather
import BlockFlow.Gen.IncidenceScan

/-!
# D12 net-inflow accumulation on indexed vertex vectors

Accumulate signed edge flow by subtracting at its tail and adding at
its head. Each edge uses exactly two opaque scalar requests. The
second update reads the previously updated vector, including on loops.
After exact linking, this single incidence traversal returns the
mathematical net inflow at every vertex.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen

variable {A : Type} {n m : ℕ} (G : Digraph n m)

/-- One signed edge updates its two endpoint cells. -/
def inflowStep (f : Fin m → A) (acc : Vector A n) (e : Fin m) :
    Method (OpRet A) (Vector A n) := do
  let x ← Method.ask (R := OpRet A) (.sub acc[(G.tail e).val] (f e))
  let next := acc.set (G.tail e).val x
  let y ← Method.ask (R := OpRet A) (.add next[(G.head e).val] (f e))
  pure (next.set (G.head e).val y)

/-- Start with a zero vector and traverse all indexed edges once. -/
def inflowM (f : Fin m → A) : Method (OpRet A) (Fin n → A) := do
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let out ← (List.finRange m).foldlM (inflowStep G f) (Vector.replicate n zero)
  pure (Method.readVector out)

-- Sketch: Exact subtraction and addition realize the mathematical
-- endpoint scan with a negative tail contribution and positive head
-- contribution.
theorem inflowStep_eval (f : Fin m → ℝ) (acc : Vector ℝ n) (e : Fin m) :
    Method.readVector (evalExact (inflowStep G f acc e)) =
      endpointStep G (fun e => -f e) f (Method.readVector acc) e := by
  have read (v : Vector ℝ n) (i : Fin n) : v[i.val] = Method.readVector v i := rfl
  simp only [inflowStep, evalExact_bind, evalExact_ask, evalOp, evalExact_pure, read,
    Method.readVector_set, endpointStep, sub_eq_add_neg]

-- Sketch: The exact table starts at zero, and each transition simulates
-- the endpoint accumulator. Apply the scan identity for signed inflow.
theorem inflowM_eval (f : Fin m → ℝ) : evalExact (inflowM G f) = G.inflow f := by
  rw [← inflowScan_eq]
  simp only [inflowM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, evalExact_pure]
  rw [eval_fold_sim (inflowStep G f) _ _ _ (inflowStep_eval G f)]
  rw [show (List.finRange m).map (fun a => a) = List.finRange m from List.map_id _]
  change (List.finRange m).foldl (endpointStep G (fun e => -f e) f)
    (Method.readVector (Vector.replicate n 0)) = inflowScan G f
  have h : Method.readVector (Vector.replicate n (0 : ℝ)) = fun _ => 0 := by
    funext i
    exact Vector.getElem_replicate _
  rw [h]
  rfl

-- Sketch: One subtraction and one addition are requested for each edge.
theorem inflowStep_within (f : Fin m → A) (acc : Vector A n) (e : Fin m) (hCost : ℕ) :
    (inflowStep G f acc e).Within (opFee hCost) 2 :=
  fun _ _ => Nat.le_refl _

-- Sketch: A single zero constant initializes the vector. The scan costs
-- exactly two scalar operations per graph edge.
theorem inflowM_within (f : Fin m → A) (hCost : ℕ) :
    (inflowM G f).Within (opFee hCost) (1 + 2 * m) := by
  unfold inflowM
  refine ((Method.within_ask _ _).bind (m := 2 * m) ?_).mono (by rfl)
  intro zero
  have h := Method.Within.foldlM (fun _ => 2) (fun a e => inflowStep_within G f a e hCost)
    (Vector.replicate n zero) (List.finRange m)
  have he : ((List.finRange m).map fun _ => 2).sum = 2 * m := by simp [List.sum_replicate, mul_comm]
  rw [he] at h
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Impl.CMGPrep
