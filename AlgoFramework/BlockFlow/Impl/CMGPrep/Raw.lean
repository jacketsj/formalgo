import BlockFlow.Impl.CMGPrep.Incidence
import BlockFlow.Approx.CMGSparseRaw

/-!
# D12 restricted fair-flow and terminal imbalance preparation

Read the prepared Boolean cut mask at each original edge's two
endpoints. A single scalar scale multiplies the retained fair flow.
Accumulate that raw vector's net inflow by one incidence scan and
split the vertex imbalances into nonnegative supplies and absorptions.
All arithmetic and comparisons are opaque scalar requests; the exact
result is the raw matching input proved sufficient by the LRW round
contract.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Approx

variable {A : Type} [Inhabited A] {n m : ℕ} (G : Digraph n m)

/-- Restrict and scale one original edge from the fair answer. -/
def rawEdge (f : Fin (m + (n + (n + n))) → A) (blocked : Fin n → Bool)
    (scale zero : A) (e : Fin m) : Method (OpRet A) A :=
  if blocked (G.tail e) || blocked (G.head e) then pure zero
  else Method.ask (R := OpRet A) (.mul scale (f (x4e_oEdge n m e)))

/-- Prepare the complete signed original flow, using one common scale. -/
def rawFlowM (φ : A) (f : Fin (m + (n + (n + n))) → A) (blocked : Fin n → Bool) :
    Method (OpRet A) (Fin m → A) := do
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let one ← Method.ask (R := OpRet A) (.const 1)
  let twelve ← Method.ask (R := OpRet A) (.const 12)
  let den ← Method.ask (R := OpRet A) (.mul twelve φ)
  let scale ← Method.ask (R := OpRet A) (.div one den)
  Method.gather (rawEdge G f blocked scale zero)

/-- Split one signed imbalance into source and sink weights. -/
def imbalanceParts (zero a : A) : Method (OpRet A) (A × A) := do
  let nonneg : Bool ← Method.ask (R := OpRet A) (.le zero a)
  if nonneg then pure (zero, a)
  else
    let neg ← Method.ask (R := OpRet A) (.sub zero a)
    pure (neg, zero)

/-- Prepare source and sink weights after one net-inflow accumulation. -/
def supplyM (f : Fin m → A) : Method (OpRet A) ((Fin n → A) × (Fin n → A)) := do
  let imb ← inflowM G f
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let both ← Method.gather (fun v => imbalanceParts zero (imb v))
  pure ((fun v => (both v).1), (fun v => (both v).2))

/-- Prepared signed flow and its balanced source/sink input vectors. -/
structure RawReply (A : Type) (n m : ℕ) where
  flow : Fin m → A
  source : Fin n → A
  sink : Fin n → A

/-- Prepare the sparse matcher's input from a fair answer and cut mask. -/
def rawM (φ : A) (f : Fin (m + (n + (n + n))) → A) (blocked : Fin n → Bool) :
    Method (OpRet A) (RawReply A n m) := do
  let raw ← rawFlowM G φ f blocked
  let (s, t) ← supplyM G raw
  pure ⟨raw, s, t⟩

-- Sketch: An edge blocked by the mask returns zero, otherwise asks for
-- one multiplication of its retained flow.
omit [Inhabited A] in
theorem rawEdge_within (f : Fin (m + (n + (n + n))) → A) (blocked : Fin n → Bool)
    (scale zero : A) (e : Fin m) (hCost : ℕ) :
    (rawEdge G f blocked scale zero e).Within (opFee hCost) 1 := by
  unfold rawEdge
  split
  · exact Method.within_pure _ _
  · exact Method.within_ask _ _

-- Sketch: Five requests prepare constants and scale, then at most one
-- scalar multiplication is used per input edge.
theorem rawFlowM_within (φ : A) (f : Fin (m + (n + (n + n))) → A) (blocked : Fin n → Bool)
    (hCost : ℕ) : (rawFlowM G φ f blocked).Within (opFee hCost) (5 + m) := by
  unfold rawFlowM
  refine Method.Within.mono (n := 1 + (1 + (1 + (1 + (1 + m * 1))))) ?_ (by omega)
  refine (Method.within_ask _ _).bind ?_
  intro zero
  refine (Method.within_ask _ _).bind ?_
  intro one
  refine (Method.within_ask _ _).bind ?_
  intro twelve
  refine (Method.within_ask _ _).bind ?_
  intro den
  refine (Method.within_ask _ _).bind ?_
  intro scale
  exact gather_within (fun e => rawEdge_within G f blocked scale zero e hCost)

-- Sketch: One comparison and at most one subtraction.
omit [Inhabited A] in
theorem imbalanceParts_within (zero a : A) (hCost : ℕ) :
    (imbalanceParts zero a).Within (opFee hCost) 2 := by
  intro sign
  cases sign
  · exact fun _ => Nat.le_refl _
  · exact Nat.le_succ _

-- Sketch: One incidence traversal, one zero constant and at most two
-- scalar operations for each vertex's positive/negative decomposition.
theorem supplyM_within (f : Fin m → A) (hCost : ℕ) :
    (supplyM G f).Within (opFee hCost) (2 * m + 2 * n + 2) := by
  unfold supplyM
  refine ((inflowM_within G f hCost).bind (m := 1 + n * 2) ?_).mono (by omega)
  intro imb
  refine (Method.within_ask _ _).bind ?_
  intro zero
  exact (gather_within (A := A × A) (fun v => imbalanceParts_within zero (imb v) hCost)).bind (m := 0)
    (fun _ => Method.within_pure _ _)

-- Sketch: Combine the raw-vector and imbalance scalar allowances.
theorem rawM_within (φ : A) (f : Fin (m + (n + (n + n))) → A) (blocked : Fin n → Bool)
    (hCost : ℕ) : (rawM G φ f blocked).Within (opFee hCost) (3 * m + 2 * n + 7) := by
  unfold rawM
  refine ((rawFlowM_within G φ f blocked hCost).bind
    (m := 2 * m + 2 * n + 2) ?_).mono (by omega)
  intro raw
  exact (supplyM_within G raw hCost).bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: The exact blocked-set mask matches the original restriction test.
-- The common exact scalar scale is 1/(12φ) at every surviving edge.
theorem rawFlowM_eval (A : Finset (Fin n)) (φ : ℝ) (S : Finset (Fin (n + 3)))
    (f : Fin (m + (n + (n + n))) → ℝ) (blocked : Fin n → Bool)
    (hb : ∀ v, blocked v = decide (v ∈ trimB A S)) :
    evalExact (rawFlowM G φ f blocked) = roundRawFlow G A φ S f := by
  simp only [rawFlowM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, eval_gather]
  funext e
  unfold rawEdge roundRawFlow Repair.restrictOrig
  rw [hb, hb]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp
  · rfl

-- Sketch: For positive imbalance assign it to the sink; for negative
-- imbalance assign its negation to the source.
theorem imbalanceParts_eval (a : ℝ) :
    evalExact (imbalanceParts 0 a) = (max (-a) 0, max a 0) := by
  by_cases h : 0 ≤ a
  · simp [imbalanceParts, evalOp, h]
  · have hn : a ≤ 0 := le_of_lt (lt_of_not_ge h)
    simp only [imbalanceParts, evalExact_bind, evalExact_ask, evalOp, h, decide_false,
      Bool.false_eq_true, if_false, max_eq_left (neg_nonneg.mpr hn), max_eq_right hn]
    change (0 - a, 0) = _
    simp

-- Sketch: The incidence scan supplies each exact net inflow; splitting it
-- pointwise gives the mathematical source and sink functions.
theorem supplyM_eval (f : Fin m → ℝ) :
    evalExact (supplyM G f) = (roundRawSource G f, roundRawSink G f) := by
  simp only [supplyM, evalExact_bind, inflowM_eval, evalExact_ask, evalOp, Rat.cast_zero,
    eval_gather, imbalanceParts_eval, evalExact_pure]
  rfl

-- Sketch: Substitute the exact raw edge vector and exact supply/sink
-- tables into the method's result.
theorem rawM_eval (A : Finset (Fin n)) (φ : ℝ) (S : Finset (Fin (n + 3)))
    (f : Fin (m + (n + (n + n))) → ℝ) (blocked : Fin n → Bool)
    (hb : ∀ v, blocked v = decide (v ∈ trimB A S)) :
    evalExact (rawM G φ f blocked) =
      let raw := roundRawFlow G A φ S f
      RawReply.mk raw (roundRawSource G raw) (roundRawSink G raw) := by
  simp only [rawM, evalExact_bind, rawFlowM_eval G A φ S f blocked hb, supplyM_eval, evalExact_pure]

end BlockFlow.Impl.CMGPrep
