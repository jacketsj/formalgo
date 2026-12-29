import BlockFlow.Spec.Eval
import Engine.AllowancePost

/-!
# One optional emission per input occurrence

Several sparse input scans emit at most one record for each edge or
terminal vertex. This opaque scalar traversal preserves emission
order and charges the actual input list. The output-size postcondition
holds even on arbitrary service replies, so later budget initialization
can use the actual number of allocated records.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec

variable {A B X : Type}

/-- Traverse inputs, retaining the optional emitted records in order. -/
def collectM (emit : X → Method (OpRet A) (Option B)) :
    List X → Method (OpRet A) (List B)
  | [] => pure []
  | x :: xs => do
    let r ← emit x
    let rest ← collectM emit xs
    pure (r.toList ++ rest)

-- Sketch: Every input pays at most the supplied scalar allowance.
theorem collectM_within (emit : X → Method (OpRet A) (Option B)) (xs : List X)
    (unit hCost : ℕ) (h : ∀ x, (emit x).Within (opFee hCost) unit) :
    (collectM emit xs).Within (opFee hCost) (xs.length * unit) := by
  induction xs with
  | nil => exact Method.within_pure _ _
  | cons x xs ih =>
    simp only [collectM, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact ((h x).bind (m := xs.length * unit) fun r =>
      ih.bind (m := 0) fun rest => Method.within_pure _ _).mono (by omega)

-- Sketch: Each emitted option contributes at most one element. Induction
-- over the list bounds the actual output length for every possible reply.
theorem collectM_size (emit : X → Method (OpRet A) (Option B)) (xs : List X) :
    (collectM emit xs).Ensures (fun out => out.length ≤ xs.length) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [collectM, Method.ensures_bind]
    apply Method.any_reply
    intro r
    refine ih.weaken ?_
    intro rest hs
    change (r.toList ++ rest).length ≤ (x :: xs).length
    cases r <;> simp <;> omega

-- Sketch: Exact replies give one optional record at each input. Induct
-- on the traversal to recover the ordinary filter-map list.
theorem collectM_eval (emit : X → Method (OpRet ℝ) (Option B)) (xs : List X) :
    evalExact (collectM emit xs) = xs.filterMap (fun x => evalExact (emit x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectM, evalExact_bind, ih, evalExact_pure, List.filterMap_cons]
    cases h : evalExact (emit x) <;> rfl

end BlockFlow.Impl.Shortcut
