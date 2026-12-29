import BlockFlow.Impl.CMGPrep.Matching
import BlockFlow.Approx.CMGGreedyProvider

/-!
# Represented greedy matching prune

Keep one remaining desired amount per source. A record is retained
up to that amount, followed by a subtraction from the source cell.
The scan makes one comparison and one subtraction per record and
never divides by the source's raw supply.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut BlockFlow.Approx
open BlockFlow.Impl.Shortcut

variable {V : Type} {n : ℕ}

/-- One record step, reading and updating its source residual. -/
def greedyRecordM (remaining : Vector V n) (a : Record V (Fin n)) :
    Method (OpRet V) (Vector V n × Record V (Fin n)) := do
  let r := remaining[a.tail.val]
  let small : Bool ← Method.ask (R := OpRet V) (.le r a.amount)
  let z := if small then r else a.amount
  let r' ← Method.ask (R := OpRet V) (.sub r z)
  pure (remaining.set a.tail.val r', {a with amount := z})

/-- Traverse the list in order and thread the current residual table. -/
def greedyListM (remaining : Vector V n) : List (Record V (Fin n)) →
    Method (OpRet V) (List (Record V (Fin n)))
  | [] => pure []
  | a :: es => do
    let (r, b) ← greedyRecordM remaining a
    let tail ← greedyListM r es
    pure (b :: tail)

/-- Materialize the requested source masses once, then prune. -/
def greedyPruneM [Inhabited V] (d : Fin n → V) (left : Fin n → Bool)
    (es : List (Record V (Fin n))) : Method (OpRet V) (List (Record V (Fin n))) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let twentyfour ← Method.ask (R := OpRet V) (.const 24)
  let wanted ← Method.gather (fun v => if left v then Method.ask (R := OpRet V) (.div (d v) twentyfour) else pure zero)
  greedyListM (Vector.ofFn wanted) es

-- Sketch: The exact comparison selects the minimum. Reading the
-- new vector agrees with the single mathematical source write.
theorem greedyRecordM_eval (remaining : Vector ℝ n) (a : Record ℝ (Fin n)) :
    let out := evalExact (greedyRecordM remaining a)
    Method.readVector out.1 = greedyRemaining (Method.readVector remaining) a.arc ∧
      out.2.arc = greedyRecord (Method.readVector remaining) a.arc := by
  unfold greedyRecordM
  simp only [evalExact_bind, evalExact_ask, evalOp, evalExact_pure, Method.readVector_set]
  have h : (if decide (remaining[a.tail.val] ≤ a.amount) then remaining[a.tail.val] else a.amount) =
      min (remaining[a.tail.val]) a.amount := by simp [min_def]
  change Function.update (Method.readVector remaining) a.tail
      (remaining[a.tail.val] - (if decide (remaining[a.tail.val] ≤ a.amount) then remaining[a.tail.val] else a.amount)) = _ ∧
    ({a with amount := if decide (remaining[a.tail.val] ≤ a.amount) then remaining[a.tail.val] else a.amount}).arc = _
  rw [h]
  exact ⟨rfl, rfl⟩

-- Sketch: Each exact record step matches the mathematical scan's
-- record and new target table. Apply induction to the remainder.
theorem greedyListM_eval (remaining : Vector ℝ n) (es : List (Record ℝ (Fin n))) :
    (evalExact (greedyListM remaining es)).map Record.arc =
      greedyPrune (Method.readVector remaining) (es.map Record.arc) := by
  induction es generalizing remaining with
  | nil => rfl
  | cons a es ih =>
    have hr := greedyRecordM_eval remaining a
    simp only [greedyListM, evalExact_bind, evalExact_pure, List.map_cons, greedyPrune, ih]
    rw [hr.1, hr.2]

-- Sketch: The target gather computes d/24 on exactly the requested
-- source mask. Substitute it in the list simulation.
theorem greedyPruneM_eval (d : Fin n → ℝ) (left : Fin n → Bool)
    (es : List (Record ℝ (Fin n))) :
    (evalExact (greedyPruneM d left es)).map Record.arc =
      greedyPrune (fun v => if left v then d v / 24 else 0) (es.map Record.arc) := by
  unfold greedyPruneM
  simp only [evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero, Rat.cast_ofNat, eval_gather, greedyListM_eval]
  congr 1
  funext v
  simp only [Method.readVector, Vector.getElem_ofFn]
  change evalExact (if left v then (Method.ask (OpQ.div (d v) 24) : Method (OpRet ℝ) ℝ) else pure (0 : ℝ)) = _
  cases left v <;> rfl

-- Sketch: The comparison and subtraction cost exactly two scalar queries.
theorem greedyRecordM_within (remaining : Vector V n) (a : Record V (Fin n)) (hCost : ℕ) :
    (greedyRecordM remaining a).Within (opFee hCost) 2 := fun _ _ => le_rfl

-- Sketch: Count each record occurrence in the input list.
theorem greedyListM_within (remaining : Vector V n) (es : List (Record V (Fin n))) (hCost : ℕ) :
    (greedyListM remaining es).Within (opFee hCost) (es.length * 2) := by
  induction es generalizing remaining with
  | nil => exact Method.within_pure _ _
  | cons a es ih =>
    simp only [greedyListM, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact ((greedyRecordM_within remaining a hCost).bind (m := es.length * 2)
      (fun r => (ih r.1).bind (m := 0) fun _ => Method.within_pure _ _)).mono (by omega)

-- Sketch: Two shared constants and at most one division per source
-- establish its target. The list scan then costs two per record.
theorem greedyPruneM_within [Inhabited V] (d : Fin n → V) (left : Fin n → Bool)
    (es : List (Record V (Fin n))) (hCost : ℕ) :
    (greedyPruneM d left es).Within (opFee hCost) (2 + n + es.length * 2) := by
  unfold greedyPruneM
  refine ((Method.within_ask _ _).bind (m := 1 + n + es.length * 2) ?_).mono (by simp only [opFee]; omega)
  intro zero
  refine ((Method.within_ask _ _).bind (m := n + es.length * 2) ?_).mono (by simp only [opFee]; omega)
  intro twentyfour
  refine (gather_within (b := 1) (hCost := hCost) ?_).bind (m := es.length * 2) ?_ |>.mono (by omega)
  · intro v
    split
    · exact Method.within_ask _ _
    · exact Method.within_pure _ _
  · intro wanted
    exact greedyListM_within (Vector.ofFn wanted) es hCost

end BlockFlow.Impl.CMGPrep
