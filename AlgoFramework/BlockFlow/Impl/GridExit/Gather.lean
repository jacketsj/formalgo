import BlockFlow.Impl.GridExit.FloorWork
import BlockFlow.Gen.BinaryRounding.IntegerPlan

/-!
# D12: charged vector construction from scalar methods

Each requested entry is computed by the supplied opaque-scalar
method, then written once into an allocated output vector.
The method retains both its scalar-service allowance and the
recorded exact integer/storage work of the per-entry methods,
indexed writes and initial allocation.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding

variable {n : ℕ}

/-- Fill the supplied integer vector by the listed finite indices,
retaining the exact local work of each entry computation and write. -/
def gatherFoldM {V : Type} (f : Fin n → Method (OpRet V) (Charged ℤ)) :
    List (Fin n) → Vector ℤ n → Method (OpRet V) (Charged (Vector ℤ n))
  | [], v => pure (Charged.free v)
  | e :: es, v => do
    let z ← f e
    let w := Charged.pay 2 (v.set e.val z.value)
    let rest ← gatherFoldM f es w.value
    pure (z.thenDo fun _ => w.thenDo fun _ => rest)

/-- Allocate an integer output table and fill every finite index. -/
def gatherPlanM {V : Type} (f : Fin n → Method (OpRet V) (Charged ℤ)) :
    Method (OpRet V) (Charged (Vector ℤ n)) := do
  let init := Charged.pay n (Vector.replicate n (0 : ℤ))
  let out ← gatherFoldM f (List.finRange n) init.value
  pure (init.thenDo fun _ => out)

/-- The exact evaluation of the metered scalar gather is the
charged integer vector fill with exact per-entry evaluations. -/
-- Sketch: Each scalar entry is evaluated once and its indexed
-- write agrees with the corresponding charged vectorFill step.
theorem gatherFoldM_eval (f : Fin n → Method (OpRet ℝ) (Charged ℤ))
    (es : List (Fin n)) (v : Vector ℤ n) :
    evalExact (gatherFoldM f es v) = vectorFill (fun e => evalExact (f e)) es v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    simp only [gatherFoldM, evalExact_bind, evalExact_pure, Charged.pay_value, ih, vectorFill]
    rfl

/-- The actual gather yields precisely the vector of computed
integer values on exact scalar replies. -/
-- Sketch: Substitute the charged fill evaluation and
-- vectorPlan_value, which covers all finite indices.
theorem gatherPlanM_eval (f : Fin n → Method (OpRet ℝ) (Charged ℤ)) :
    (evalExact (gatherPlanM f)).value = Vector.ofFn (fun e => (evalExact (f e)).value) := by
  have he : evalExact (gatherPlanM f) = vectorPlan (fun e => evalExact (f e)) 0 := by
    simp only [gatherPlanM, evalExact_bind, evalExact_pure, Charged.pay_value, gatherFoldM_eval,
      vectorPlan]
    rfl
  rw [he, vectorPlan_value]

/-- Each reply path through the gather uses the sum of its
per-entry opaque scalar allowances. -/
-- Sketch: Apply the uniform allowance through the independent
-- entry computation and the recursive tail.
theorem gatherFoldM_within {V : Type} (f : Fin n → Method (OpRet V) (Charged ℤ))
    (hCost fee : ℕ) (hf : ∀ e, (f e).Within (opFee hCost) fee)
    (es : List (Fin n)) (v : Vector ℤ n) :
    (gatherFoldM f es v).Within (opFee hCost) (fee * es.length) := by
  induction es generalizing v with
  | nil => exact Method.within_pure _ _
  | cons e es ih =>
    unfold gatherFoldM
    dsimp only
    refine ((hf e).bind (m := fee * es.length) ?_).mono ?_
    · intro z
      exact (ih (v.set e.val z.value)).bind (m := 0) (fun _ => Method.within_pure _ _)
    · simp [Nat.mul_succ, Nat.add_comm]

/-- The full gathered vector uses the uniform per-entry scalar
allowance once per finite index. -/
-- Sketch: Substitute the finite enumeration length.
theorem gatherPlanM_within {V : Type} (f : Fin n → Method (OpRet V) (Charged ℤ))
    (hCost fee : ℕ) (hf : ∀ e, (f e).Within (opFee hCost) fee) :
    (gatherPlanM f).Within (opFee hCost) (fee * n) := by
  have h := gatherFoldM_within f hCost fee hf (List.finRange n) (Vector.replicate n 0)
  simp only [List.length_finRange] at h
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

/-- Each possible reply path records the per-entry integer work
plus the indexed visit/write events. -/
-- Sketch: Accumulate the per-entry recorded costs and the two
-- fixed indexed write events recursively.
theorem gatherFoldM_work {V : Type} (f : Fin n → Method (OpRet V) (Charged ℤ))
    (fee : ℕ) (hf : ∀ e, (f e).Ensures (fun z => z.cost ≤ fee))
    (es : List (Fin n)) (v : Vector ℤ n) :
    (gatherFoldM f es v).Ensures (fun z => z.cost ≤ (fee + 2) * es.length) := by
  induction es generalizing v with
  | nil => simp [gatherFoldM]
  | cons e es ih =>
    simp only [gatherFoldM, Method.ensures_bind, Method.ensures_pure, Charged.pay_value]
    refine (hf e).weaken ?_
    intro z hz
    refine (ih (v.set e.val z.value)).weaken ?_
    intro rest hr
    simp only [Charged.thenDo_cost, Charged.pay_cost, List.length_cons, Nat.mul_succ]
    omega

/-- Every gathered integer vector records its allocation, all
entry computations and indexed writes. -/
-- Sketch: Apply the fold bound and include the n-entry allocation.
theorem gatherPlanM_work {V : Type} (f : Fin n → Method (OpRet V) (Charged ℤ))
    (fee : ℕ) (hf : ∀ e, (f e).Ensures (fun z => z.cost ≤ fee)) :
    (gatherPlanM f).Ensures (fun z => z.cost ≤ n + (fee + 2) * n) := by
  simp only [gatherPlanM, Method.ensures_bind, Method.ensures_pure, Charged.pay_value]
  refine (gatherFoldM_work f fee hf (List.finRange n) (Vector.replicate n 0)).weaken ?_
  intro rest hr
  simpa using Nat.add_le_add_left hr n

end BlockFlow.Impl.GridExit
