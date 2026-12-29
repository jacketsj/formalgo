import BlockFlow.Impl.Fair.Interface
import BlockFlow.Approx.Fair.ResidualBox
import BlockFlow.Impl.CMGPrep.Weights

/-!
# Opaque residual capacity boxes

For each edge test only its stored endpoint membership bits and the
corresponding saturation inequality. Frozen edges get zero bounds;
mutable ones get the two ordinary residual capacities. The two
arrays are gathered in one edge traversal by opaque scalar requests.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair Finset

variable {V : Type} {n m : ℕ} (G : Digraph n m)

/-- Test threshold saturation in the outward orientation, if present. -/
def frozenM (c f zero keep : V) (tail head : Bool) : Method (OpRet V) Bool :=
  if tail && !head then do
    let limit ← Method.ask (R := OpRet V) (.mul keep c)
    Method.ask (R := OpRet V) (.le limit f)
  else if head && !tail then do
    let limit ← Method.ask (R := OpRet V) (.mul keep c)
    let neg ← Method.ask (R := OpRet V) (.sub zero f)
    Method.ask (R := OpRet V) (.le limit neg)
  else pure false

/-- Compute both residual bounds after the saturation test. -/
def boxEdge (c f zero keep : V) (tail head : Bool) : Method (OpRet V) (V × V) := do
  let frozen ← frozenM c f zero keep tail head
  if frozen then pure (zero, zero)
  else
    let fwd ← Method.ask (R := OpRet V) (.sub c f)
    let back ← Method.ask (R := OpRet V) (.add c f)
    pure (fwd, back)

/-- Cache all residual bounds, with one shared threshold coefficient. -/
def boxM [Inhabited V] (c f : Fin m → V) (S : Vector Bool n) (θ : V) :
    Method (OpRet V) (BoxData V m) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let one ← Method.ask (R := OpRet V) (.const 1)
  let keep ← Method.ask (R := OpRet V) (.sub one θ)
  let data ← Method.gather (fun e =>
    boxEdge (c e) (f e) zero keep S[(G.tail e).val] S[(G.head e).val])
  pure ⟨fun e => (data e).1, fun e => (data e).2⟩

-- Sketch: Testing the reverse direction has the largest charge,
-- one product, one subtraction, one comparison.
theorem frozenM_within (c f zero keep : V) (tail head : Bool) (hCost : ℕ) :
    (frozenM c f zero keep tail head).Within (opFee hCost) 3 := by
  unfold frozenM
  split
  · exact fun _ _ => Nat.le_succ _
  · split
    · exact fun _ _ _ => Nat.le_refl _
    · exact Method.within_pure _ _

-- Sketch: Add two residual arithmetic requests on the mutable branch.
theorem boxEdge_within (c f zero keep : V) (tail head : Bool) (hCost : ℕ) :
    (boxEdge c f zero keep tail head).Within (opFee hCost) 5 := by
  unfold boxEdge
  exact (frozenM_within c f zero keep tail head hCost).bind (m := 2) (fun b => by
    cases b
    · exact fun _ _ => Nat.le_refl _
    · exact Method.within_pure _ _)

-- Sketch: Three shared scalar requests and at most five per edge.
theorem boxM_within [Inhabited V] (c f : Fin m → V) (S : Vector Bool n) (θ : V) (hCost : ℕ) :
    (boxM G c f S θ).Within (opFee hCost) (3 + 5 * m) := by
  unfold boxM
  refine Method.Within.mono (n := 1 + (1 + (1 + m * 5))) ?_ (by omega)
  refine (Method.within_ask _ _).bind (fun zero => ?_)
  refine (Method.within_ask _ _).bind (fun one => ?_)
  refine (Method.within_ask _ _).bind (fun keep => ?_)
  exact (gather_within (fun e =>
    boxEdge_within (c e) (f e) zero keep S[(G.tail e).val] S[(G.head e).val] hCost)).bind
      (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: The exact threshold test evaluates precisely the directional
-- saturation predicate, with both nonsaturated cases false.
theorem frozenM_eval (c f keep : ℝ) (tail head : Bool) :
    evalExact (frozenM c f 0 keep tail head) =
      decide ((tail = true ∧ head = false ∧ keep * c ≤ f) ∨
        (head = true ∧ tail = false ∧ keep * c ≤ -f)) := by
  cases tail <;> cases head <;> simp [frozenM, evalExact_ask, evalOp]
  all_goals first | rfl | (change decide (keep * c ≤ 0 - f) = decide (keep * c ≤ -f); rw [zero_sub])

-- Sketch: Frozen edges have both bounds zero, all others the
-- ordinary signed residual interval endpoints.
theorem boxEdge_eval (c f keep : ℝ) (tail head : Bool) :
    evalExact (boxEdge c f 0 keep tail head) =
      if (tail = true ∧ head = false ∧ keep * c ≤ f) ∨
        (head = true ∧ tail = false ∧ keep * c ≤ -f)
      then (0, 0) else (c - f, c + f) := by
  rw [boxEdge, evalExact_bind, frozenM_eval]
  by_cases h : (tail = true ∧ head = false ∧ keep * c ≤ f) ∨
      (head = true ∧ tail = false ∧ keep * c ≤ -f) <;> simp [h, evalExact_pure] <;> rfl

-- Sketch: The real gathered edge entries agree pointwise with
-- the reference residualBox, using cutSet membership for its bits.
theorem boxM_eval (c f : Fin m → ℝ) (S : Vector Bool n) (θ : ℝ) :
    (evalExact (boxM G c f S θ)).model = residualBox G c f (cutSet S) θ := by
  simp only [boxM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, Rat.cast_one,
    eval_gather, evalExact_pure, boxEdge_eval, BoxData.model, residualBox]
  congr 1 <;> funext e <;>
    cases ht : S[(G.tail e).val] <;> cases hh : S[(G.head e).val] <;>
    simp [frozen, cutSet, ht, hh] <;> split_ifs <;> rfl

end BlockFlow.Impl.Fair
