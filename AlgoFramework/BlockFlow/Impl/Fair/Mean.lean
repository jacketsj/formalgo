import BlockFlow.Impl.Fair.MWUCorrect
import BlockFlow.Approx.Fair.Average

/-!
# Opaque average of the directed actions

Each directed action is represented by indexed edge values. Compute
the arithmetic average using one traversal of the action list per
edge, with a shared count scalar. The successful list length is
certified by the actual multiplicative-weights procedure.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords BlockFlow.Gen Finset

variable {V : Type} [Inhabited V] {n m L : ℕ}

/-- Arithmetic average of all completed actions. -/
def meanM (zero : V) (xs : List (Fin m → V)) : Method (OpRet V) (Fin m → V) :=
  if xs.isEmpty then pure (fun _ => zero)
  else do
    let count ← Method.ask (R := OpRet V) (.const xs.length)
    Method.gather (fun e => do
      let total ← sumListM zero (fun f => f e) xs
      Method.ask (R := OpRet V) (.div total count))

-- Sketch: One shared count and one sum-and-division traversal per edge.
theorem meanM_within (zero : V) (xs : List (Fin m → V)) (hCost : ℕ) :
    (meanM zero xs).Within (opFee hCost) (1 + m * (xs.length + 1)) := by
  unfold meanM
  split
  · exact Method.within_pure _ _
  · refine (Method.within_ask _ _).bind ?_
    intro count
    exact gather_within (fun e =>
      (sumListM_within zero (fun f => f e) xs hCost).bind (m := 1) (fun _ => Method.within_ask _ _))

-- Sketch: Exact list sum and division are the coordinatewise
-- mathematical mean, including the harmless empty-list zero.
theorem meanM_eval (xs : List (Fin m → ℝ)) :
    evalExact (meanM 0 xs) = meanFlow xs := by
  unfold meanM
  by_cases h : xs = []
  · subst xs; funext e; simp [meanFlow, evalExact_pure]
  · have hn : xs.isEmpty = false := by
      cases xs <;> simp_all
    simp only [hn, Bool.false_eq_true, if_false, evalExact_bind, evalExact_ask, evalOp,
      eval_gather, sumListM_eval, Rat.cast_natCast]
    funext e
    change evalExact (sumListM 0 (fun f => f e) xs) / ((xs.length : ℚ) : ℝ) = meanFlow xs e
    rw [sumListM_eval]
    have he : (xs.map (fun f => f e)).sum = xs.sum e := by
      clear h hn
      induction xs with
      | nil => simp
      | cons a l ih => simp [ih]
    rw [he]
    simp [meanFlow, div_eq_mul_inv, mul_comm]

variable (G : Digraph n m) (d : RowData n m L) (members : Vector (List (Fin L)) n)
variable (u : BoxData V m) (b : Fin n → V) (zero one ρ : V) (inv : Fin L → V)

/-- Complete the response loop, returning a cut or the averaged flow. -/
def solveWeightsM (K : ℕ) : Method (OpRet V) (Sum (Vector Bool n) (Fin m → V)) := do
  let out ← runWeightsM G d members u b zero one ρ inv K (fun _ => (one, one))
  match out with
  | .inl S => pure (.inl S)
  | .inr xs =>
    let f ← meanM zero xs
    pure (.inr f)

/-- Scalar price including the final averaging traversal. -/
def solveWeightsFee (n m L memberships rowSize K : ℕ) : ℕ :=
  K * weightStepFee n m L memberships rowSize + (1 + m * (K + 1))

-- Sketch: An actual noncertificate output has exactly K actions
-- even on arbitrary service replies, so the mean fits its allowance.
theorem solveWeightsM_within (K : ℕ) (hCost : ℕ) :
    (solveWeightsM G d members u b zero one ρ inv K).Within (opFee hCost)
      (solveWeightsFee n m L (Buckets.size members) d.vertexSize K) := by
  unfold solveWeightsM solveWeightsFee
  refine (runWeightsM_within G d members u b zero one ρ inv K _ hCost).bind_ensures
    (runWeightsM_length G d members u b zero one ρ inv K _) ?_
  intro out h
  cases out with
  | inl S => exact Method.within_pure _ _
  | inr xs =>
    change xs.length = K at h
    rw [← h]
    exact (meanM_within zero xs hCost).bind (m := 0) (fun _ => Method.within_pure _ _)

end BlockFlow.Impl.Fair
