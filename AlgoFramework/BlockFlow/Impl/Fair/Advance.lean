import BlockFlow.Impl.Fair.Box
import BlockFlow.Approx.Fair.Uncross

/-!
# Opaque residual capacity, uncrossing and flow advance

Directed residual capacity is a single edge scan over a represented
cut. Uncrossing constructs intersection and union masks, compares their
old-box residuals and keeps the cheaper one. A flow reply gathers the
new signed flow array and adds the requested terminal amount once.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair Finset

variable {V : Type} {n m : ℕ} (G : Digraph n m)

/-- Outward contribution of an edge; loops and noncrossing edges are zero. -/
def residualVal (u : BoxData V m) (S : Vector Bool n) (zero : V) (e : Fin m) : V :=
  if S[(G.tail e).val] && !S[(G.head e).val] then u.fwd e
  else if S[(G.head e).val] && !S[(G.tail e).val] then u.back e
  else zero

/-- Directed capacity of a represented cut by one edge scan. -/
def residualM (u : BoxData V m) (S : Vector Bool n) : Method (OpRet V) V := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  (List.finRange m).foldlM (fun a e => Method.ask (R := OpRet V) (.add a (residualVal G u S zero e))) zero

-- Sketch: One zero seed and one addition per edge.
theorem residualM_within (u : BoxData V m) (S : Vector Bool n) (hCost : ℕ) :
    (residualM G u S).Within (opFee hCost) (1 + m) := by
  unfold residualM
  refine (Method.within_ask _ _).bind ?_
  intro zero
  have hstep (a : V) (e : Fin m) :
      (Method.ask (R := OpRet V) (.add a (residualVal G u S zero e))).Within (opFee hCost) 1 :=
    fun _ => Nat.le_refl _
  have h := Method.Within.foldlM (fun _ => 1) hstep zero (List.finRange m)
  simpa using h

-- Sketch: Evaluate the scalar sum, then compare each edge contribution
-- with the two mutually exclusive directions of the mathematical sum.
theorem residualM_eval (u : BoxData ℝ m) (S : Vector Bool n) :
    evalExact (residualM G u S) = residual G u.model (cutSet S) := by
  rw [residualM, evalExact_bind, CMGPrep.sumFold_eval]
  simp only [evalExact_ask, evalOp, Rat.cast_zero]
  rw [zero_add, ← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange]
  unfold Approx.Fair.residual
  apply sum_congr rfl
  intro e _
  cases ht : S[(G.tail e).val] <;> cases hh : S[(G.head e).val] <;>
    simp [residualVal, BoxData.model, cutSet, ht, hh]

/-- Materialized intersection of represented cuts. -/
def intersect (S X : Vector Bool n) : Vector Bool n :=
  Vector.ofFn (fun v => S[v.val] && X[v.val])

/-- Materialized union of represented cuts. -/
def unite (S X : Vector Bool n) : Vector Bool n :=
  Vector.ofFn (fun v => S[v.val] || X[v.val])

-- Sketch: The intersection bit is exactly conjunction of memberships.
theorem cutSet_intersect (S X : Vector Bool n) : cutSet (intersect S X) = cutSet S ∩ cutSet X := by
  ext v
  simp [cutSet, intersect]

-- Sketch: The union bit is exactly disjunction of memberships.
theorem cutSet_unite (S X : Vector Bool n) : cutSet (unite S X) = cutSet S ∪ cutSet X := by
  ext v
  simp [cutSet, unite]

/-- Select the cheaper cut from the two uncrossing candidates. -/
def uncrossM (u : BoxData V m) (S X : Vector Bool n) : Method (OpRet V) (Vector Bool n) := do
  let I := intersect S X
  let U := unite S X
  let a ← residualM G u I
  let b ← residualM G u U
  let less : Bool ← Method.ask (R := OpRet V) (.le a b)
  pure (if less then I else U)

-- Sketch: Two residual scans and a comparison.
theorem uncrossM_within (u : BoxData V m) (S X : Vector Bool n) (hCost : ℕ) :
    (uncrossM G u S X).Within (opFee hCost) (2 * m + 3) := by
  unfold uncrossM
  refine ((residualM_within G u (intersect S X) hCost).bind (m := (1 + m) + 1) ?_).mono (by omega)
  intro a
  exact (residualM_within G u (unite S X) hCost).bind (fun b => fun _ => Nat.le_refl _)

-- Sketch: Compare the exact directed capacities of the intersection
-- and union in the same box.
theorem uncrossM_eval (u : BoxData ℝ m) (S X : Vector Bool n) :
    cutSet (evalExact (uncrossM G u S X)) = uncross G u.model (cutSet S) (cutSet X) := by
  unfold uncrossM uncross
  rw [evalExact_bind, residualM_eval, evalExact_bind, residualM_eval,
    cutSet_intersect, cutSet_unite, evalExact_bind, evalExact_ask]
  change cutSet (evalExact (pure (if decide (residual G u.model (cutSet S ∩ cutSet X) ≤
    residual G u.model (cutSet S ∪ cutSet X)) then intersect S X else unite S X))) = _
  by_cases h : residual G u.model (cutSet S ∩ cutSet X) ≤ residual G u.model (cutSet S ∪ cutSet X) <;>
    simp [h, evalExact_pure, cutSet_intersect, cutSet_unite]

/-- The terminal inflow target, with its two signed scalar values. -/
def targetM (s t : Fin n) (τ : V) : Method (OpRet V) (Fin n → V) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let neg ← Method.ask (R := OpRet V) (.sub zero τ)
  pure (fun v => if v = s then if v = t then zero else neg else if v = t then τ else zero)

-- Sketch: One zero constant and one negation suffice for both terminals.
theorem targetM_within (s t : Fin n) (τ : V) (hCost : ℕ) :
    (targetM s t τ).Within (opFee hCost) 2 := fun _ _ => Nat.le_refl _

-- Sketch: Terminal membership gives exactly the reference signed target.
theorem targetM_eval (s t : Fin n) (τ : ℝ) :
    evalExact (targetM s t τ) = target s t τ := by
  simp only [targetM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, evalExact_pure]
  funext v
  by_cases hs : v = s <;> by_cases ht : v = t <;> simp [target, hs, ht] <;> split_ifs <;> ring

/-- Commit a certified directed reply to the represented iteration.
The caller supplies the same half-residual target used in the call. -/
def advanceM [Inhabited V] (a : IterationData V n m) (u : BoxData V m) (τ : V) :
    Sum (Vector Bool n) (Fin m → V) → Method (OpRet V) (IterationData V n m)
  | .inl X => do
    let cut ← uncrossM G u a.cut X
    pure {a with cut := cut, count := a.count + 1}
  | .inr h => do
    let f ← Method.gather (fun e => Method.ask (R := OpRet V) (.add (a.flow e) (h e)))
    let value ← Method.ask (R := OpRet V) (.add a.value τ)
    pure {a with flow := f, value := value, count := a.count + 1}

-- Sketch: A cut advance uses two scans, and a flow advance at most
-- one edgewise addition scan and one terminal-value addition.
theorem advanceM_within [Inhabited V] (a : IterationData V n m) (u : BoxData V m) (τ : V)
    (r : Sum (Vector Bool n) (Fin m → V)) (hCost : ℕ) :
    (advanceM G a u τ r).Within (opFee hCost) (2 * m + 3) := by
  cases r with
  | inl X =>
    unfold advanceM
    exact (uncrossM_within G u a.cut X hCost).bind (m := 0) (fun _ => Method.within_pure _ _)
  | inr h =>
    unfold advanceM
    have hstep : ∀ e, (Method.ask (R := OpRet V) (.add (a.flow e) (h e))).Within (opFee hCost) 1 :=
      fun _ _ => Nat.le_refl _
    refine ((gather_within hstep).bind (m := 1) ?_).mono (by omega)
    intro f
    exact (Method.within_ask _ _).bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: A cut advance retains flow/value and chooses uncross. A
-- flow advance adds the requested terminal amount and edgewise flow.
theorem advanceM_eval (c : Fin m → ℝ) (θ : ℝ) (a : IterationData ℝ n m)
    (u : BoxData ℝ m) (τ : ℝ) (hu : u.model = a.model.box G c θ)
    (ht : τ = a.model.remaining G c θ / 2) (r : Sum (Vector Bool n) (Fin m → ℝ)) :
    (evalExact (advanceM G a u τ r)).model = a.model.advance G c θ (replyModel r) := by
  cases r with
  | inl X =>
    simp only [advanceM, evalExact_bind, evalExact_pure, IterationData.model, replyModel,
      Sum.map_inl, IterationState.advance]
    rw [uncrossM_eval, hu]
    rfl
  | inr h =>
    simp only [advanceM, evalExact_bind, eval_gather, evalExact_ask, evalOp, evalExact_pure, ht,
      IterationData.model, replyModel, Sum.map_inr, id_eq, IterationState.advance]
    rfl

end BlockFlow.Impl.Fair
