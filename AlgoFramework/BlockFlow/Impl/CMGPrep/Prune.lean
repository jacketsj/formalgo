import BlockFlow.Impl.Shortcut.Decompose
import BlockFlow.Approx.CMGSparseMatching

/-!
# D12 proportional source pruning

Each sparse endpoint record is processed once. If its source is outside
the surviving active left set, or has zero supply, its amount becomes
zero. Otherwise three arithmetic requests compute its desired source
fraction and multiply the amount. A supply comparison guards division
by zero. Exact replies realize the proved source-pruning operation.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut BlockFlow.Approx
open BlockFlow.Impl.Shortcut

variable {A : Type} {n : ℕ}

/-- Prune one weighted record using the source's prepared tables. -/
def pruneRecord (d supply : Fin n → A) (left : Fin n → Bool) (zero twentyfour : A)
    (a : Record A (Fin n)) : Method (OpRet A) (Record A (Fin n)) :=
  if left a.tail then do
    let empty : Bool ← Method.ask (R := OpRet A) (.le (supply a.tail) zero)
    if empty then pure {a with amount := zero}
    else
      let target ← Method.ask (R := OpRet A) (.div (d a.tail) twentyfour)
      let fraction ← Method.ask (R := OpRet A) (.div target (supply a.tail))
      let amount ← Method.ask (R := OpRet A) (.mul fraction a.amount)
      pure {a with amount := amount}
  else pure {a with amount := zero}

/-- Traverse each endpoint record once, preserving its position in the list. -/
def pruneList (d supply : Fin n → A) (left : Fin n → Bool) (zero twentyfour : A) :
    List (Record A (Fin n)) → Method (OpRet A) (List (Record A (Fin n)))
  | [] => pure []
  | a :: es => do
    let b ← pruneRecord d supply left zero twentyfour a
    let tail ← pruneList d supply left zero twentyfour es
    pure (b :: tail)

/-- Prepare shared constants and prune the explicit sparse record list. -/
def pruneM (d supply : Fin n → A) (left : Fin n → Bool) (es : List (Record A (Fin n))) :
    Method (OpRet A) (List (Record A (Fin n))) := do
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let twentyfour ← Method.ask (R := OpRet A) (.const 24)
  pruneList d supply left zero twentyfour es

-- Sketch: At most one supply comparison, two divisions and one multiplication.
theorem pruneRecord_within (d supply : Fin n → A) (left : Fin n → Bool) (zero twentyfour : A)
    (a : Record A (Fin n)) (hCost : ℕ) :
    (pruneRecord d supply left zero twentyfour a).Within (opFee hCost) 4 := by
  unfold pruneRecord
  split
  · intro empty
    cases empty
    · exact fun _ _ _ => Nat.le_refl _
    · exact (by decide : 1 ≤ 4)
  · exact Method.within_pure _ _

-- Sketch: Sum four scalar requests per actual input occurrence.
theorem pruneList_within (d supply : Fin n → A) (left : Fin n → Bool) (zero twentyfour : A)
    (es : List (Record A (Fin n))) (hCost : ℕ) :
    (pruneList d supply left zero twentyfour es).Within (opFee hCost) (es.length * 4) := by
  induction es with
  | nil => exact Method.within_pure _ _
  | cons a es ih =>
    simp only [pruneList, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact ((pruneRecord_within d supply left zero twentyfour a hCost).bind
      (m := es.length * 4) (fun _ => ih.bind (m := 0) fun _ => Method.within_pure _ _)).mono (by omega)

-- Sketch: Both constants are shared by the entire record scan.
theorem pruneM_within (d supply : Fin n → A) (left : Fin n → Bool) (es : List (Record A (Fin n)))
    (hCost : ℕ) : (pruneM d supply left es).Within (opFee hCost) (2 + es.length * 4) := by
  unfold pruneM
  refine Method.Within.mono (n := 1 + (1 + es.length * 4)) ?_ (by omega)
  exact (Method.within_ask _ _).bind (fun zero =>
    (Method.within_ask _ _).bind (fun twentyfour => pruneList_within d supply left zero twentyfour es hCost))

-- Sketch: On nonnegative supply, the nonpositive test means supply is
-- zero. Lean's total division then gives the same zero fraction; otherwise
-- the exact three arithmetic operations compute the desired fraction.
theorem pruneRecord_eval (d supply : Fin n → ℝ) (left : Fin n → Bool)
    (hs : ∀ v, 0 ≤ supply v) (a : Record ℝ (Fin n)) :
    (evalExact (pruneRecord d supply left 0 24 a)).arc =
      {a.arc with amount := sourceFraction (fun v => if left v then d v / 24 else 0) supply a.tail * a.amount} := by
  unfold pruneRecord sourceFraction
  by_cases hl : left a.tail = true
  · simp only [hl, if_true, evalExact_bind, evalExact_ask, evalOp]
    by_cases hz : supply a.tail ≤ 0
    · have hzero := le_antisymm hz (hs a.tail)
      simp [hz, hzero, Record.arc]
    · simp only [hz, decide_false, Bool.false_eq_true, if_false]
      rfl
  · simp [hl, Record.arc]

-- Sketch: Interpret each record's exact pruning and concatenate in the
-- same list order, giving the mathematical scaleRecords operation.
theorem pruneList_eval (d supply : Fin n → ℝ) (left : Fin n → Bool)
    (hs : ∀ v, 0 ≤ supply v) (es : List (Record ℝ (Fin n))) :
    (evalExact (pruneList d supply left 0 24 es)).map Record.arc =
      pruneRecords (fun v => if left v then d v / 24 else 0) supply (es.map Record.arc) := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [pruneList, evalExact_bind, evalExact_pure, List.map_cons, ih,
      pruneRecord_eval d supply left hs, pruneRecords, scaleRecords]
    rfl

-- Sketch: The exact constants are zero and twenty-four, so substitute
-- the already verified scan.
theorem pruneM_eval (d supply : Fin n → ℝ) (left : Fin n → Bool)
    (hs : ∀ v, 0 ≤ supply v) (es : List (Record ℝ (Fin n))) :
    (evalExact (pruneM d supply left es)).map Record.arc =
      pruneRecords (fun v => if left v then d v / 24 else 0) supply (es.map Record.arc) := by
  simp only [pruneM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, Rat.cast_ofNat]
  exact pruneList_eval d supply left hs es

end BlockFlow.Impl.CMGPrep
