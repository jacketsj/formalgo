import BlockFlow.Impl.Projection.Correct
import BlockFlow.Approx.CMGRoundedProjection

/-!
# Represented normalized replay with grid rounding

Evaluate endpoint differences directly on the old normalized grid
coordinates. Accumulate unnormalized changes in a separate vector
initialized with d times the old coordinate. Divide only its
completed entries by their degree and round once per vertex.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut BlockFlow.Approx

variable {V : Type} {n : ℕ}

/-- Apply one record to the normalized coordinate accumulator. -/
def normalizedStep (p : Fin n → V) (acc : Vector V n) (e : Edge V n) :
    Method (OpRet V) (Vector V n) := do
  let two ← Method.ask (R := OpRet V) (.const 2)
  let w ← Method.ask (R := OpRet V) (.div e.amount two)
  let dif ← Method.ask (R := OpRet V) (.sub (p e.head) (p e.tail))
  let δ ← Method.ask (R := OpRet V) (.mul w dif)
  let y ← Method.ask (R := OpRet V) (.add acc[e.tail.val] δ)
  let next := acc.set e.tail.val y
  let x ← Method.ask (R := OpRet V) (.sub next[e.head.val] δ)
  pure (next.set e.head.val x)

/-- One normalized matching update, with one grid rounding per vertex. -/
def normalizedUpdateM [Inhabited V] (round : V → Method (OpRet V) V)
    (d p : Fin n → V) (es : List (Edge V n)) : Method (OpRet V) (Fin n → V) := do
  let base ← Method.gather (fun u => Method.ask (R := OpRet V) (.mul (d u) (p u)))
  let acc ← es.foldlM (normalizedStep p) (Vector.ofFn base)
  Method.gather (fun u => do
    let x ← Method.ask (R := OpRet V) (.div (acc[u.val]) (d u))
    round x)

/-- Replay from exact signs, with grid rounding at each matching. -/
def normalizedReplayM [Inhabited V] (round : V → Method (OpRet V) V)
    (d : Fin n → V) (history : List (List (Edge V n))) (σ : Fin n → Bool) :
    Method (OpRet V) (Fin n → V) := do
  let init ← Method.gather (fun u => Method.ask (R := OpRet V) (.const (if σ u then 1 else -1)))
  history.foldlM (normalizedUpdateM round d) init

-- Sketch: The two vector writes implement the record transition
-- with denominator one, since the old input is normalized.
theorem normalizedStep_eval (p : Fin n → ℝ) (acc : Vector ℝ n) (e : Edge ℝ n) :
    Method.readVector (evalExact (normalizedStep p acc e)) =
      projectionRecordStep (fun _ => 1) p (Method.readVector acc) e.arc := by
  simp only [normalizedStep, evalExact_bind, evalExact_pure, evalExact_ask, evalOp, Rat.cast_ofNat]
  have read (v : Vector ℝ n) (i : Fin n) : v[i.val] = Method.readVector v i := rfl
  simp only [read, Method.readVector_set, projectionRecordStep, projectionDelta, div_one, Edge.arc]

-- Sketch: The initial accumulator is d·p. The sum of signed
-- contributions is the common unnormalized numerator.
theorem normalizedUpdateM_eval (round : ℝ → Method (OpRet ℝ) ℝ) (d p : Fin n → ℝ)
    (es : List (Edge ℝ n)) :
    evalExact (normalizedUpdateM round d p es) =
      roundedProjectionUpdate (fun x => evalExact (round x)) d p (es.map Edge.arc) := by
  unfold normalizedUpdateM
  simp only [evalExact_bind, eval_gather, evalExact_ask, evalOp]
  have h := eval_fold_sim (normalizedStep p) (projectionRecordStep (fun _ => 1) p)
    Method.readVector Edge.arc (normalizedStep_eval p) es (Vector.ofFn fun u => d u * p u)
  have hbase : Method.readVector (Vector.ofFn fun u => d u * p u) = fun u => d u * p u := by
    funext u; simp [Method.readVector]
  rw [hbase] at h
  funext u
  change evalExact (round ((Method.readVector (evalExact (es.foldlM (normalizedStep p)
    (Vector.ofFn fun u => d u * p u))) u) / d u)) = _
  rw [h, projectionScan_eq, projectionContributions_eq]
  simp only [roundedProjectionUpdate, div_one]

-- Sketch: Sign initialization is exact, and the per-matching
-- simulation extends to the full history fold.
theorem normalizedReplayM_eval (round : ℝ → Method (OpRet ℝ) ℝ) (d : Fin n → ℝ)
    (history : List (List (Edge ℝ n))) (σ : Fin n → Bool) :
    evalExact (normalizedReplayM round d history σ) =
      roundedProjectionReplay (fun x => evalExact (round x)) d (history.map (List.map Edge.arc))
        (fun u => sgn (σ u)) := by
  unfold normalizedReplayM
  simp only [evalExact_bind, eval_gather]
  change evalExact (history.foldlM (normalizedUpdateM round d) (fun u => ((if σ u then 1 else -1 : ℚ) : ℝ))) = _
  have hsign : (fun u => ((if σ u then 1 else -1 : ℚ) : ℝ)) = fun u => sgn (σ u) := by
    funext u; cases σ u <;> simp [sgn]
  rw [hsign]
  simpa only [id_eq, roundedProjectionReplay] using eval_fold_sim (normalizedUpdateM round d)
    (roundedProjectionUpdate (fun x => evalExact (round x)) d) id (List.map Edge.arc)
    (normalizedUpdateM_eval round d) history (fun u => sgn (σ u))

-- Sketch: Each endpoint record has six scalar requests.
theorem normalizedStep_within (p : Fin n → V) (acc : Vector V n) (e : Edge V n) (hCost : ℕ) :
    (normalizedStep p acc e).Within (opFee hCost) 6 := fun _ _ _ _ _ _ => le_rfl

-- Sketch: Charge two vertex passes and six queries per record,
-- with the supplied rounding allowance for each vertex.
theorem normalizedUpdateM_within [Inhabited V] (round : V → Method (OpRet V) V)
    (d p : Fin n → V) (es : List (Edge V n)) (hCost roundFee : ℕ)
    (hr : ∀ x, (round x).Within (opFee hCost) roundFee) :
    (normalizedUpdateM round d p es).Within (opFee hCost) (n * (roundFee + 2) + es.length * 6) := by
  unfold normalizedUpdateM
  have hbase : (Method.gather (fun u => Method.ask (R := OpRet V) (.mul (d u) (p u)))).Within
      (opFee hCost) (n * 1) := gather_within (b := 1) fun _ => Method.within_ask _ _
  refine (hbase.bind (m := es.length * 6 + n * (1 + roundFee)) ?_).mono (by rw [Nat.mul_add, Nat.mul_add]; omega)
  intro base
  have h := Method.Within.foldlM (fun _ => 6) (fun acc e => normalizedStep_within p acc e hCost)
    (Vector.ofFn base) es
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h
  exact h.bind (fun acc => gather_within (b := 1 + roundFee)
    (fun u => (Method.within_ask (OpQ.div (acc[u.val]) (d u)) (opFee hCost)).bind hr))

-- Sketch: Charge initial signs and each visited matching.
theorem normalizedReplayM_within [Inhabited V] (round : V → Method (OpRet V) V)
    (d : Fin n → V) (history : List (List (Edge V n))) (σ : Fin n → Bool) (hCost roundFee : ℕ)
    (hr : ∀ x, (round x).Within (opFee hCost) roundFee) :
    (normalizedReplayM round d history σ).Within (opFee hCost)
      (n + (history.map fun es => n * (roundFee + 2) + es.length * 6).sum) := by
  unfold normalizedReplayM
  have h : (Method.gather (fun u => Method.ask (R := OpRet V) (.const (if σ u then 1 else -1)))).Within
      (opFee hCost) (n * 1) := gather_within (b := 1) fun _ => Method.within_ask _ _
  refine (h.bind (fun seed => Method.Within.foldlM _
    (fun p es => normalizedUpdateM_within round d p es hCost roundFee hr) seed history)).mono (by omega)

end BlockFlow.Impl.Projection
