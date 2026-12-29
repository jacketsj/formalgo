import BlockFlow.Impl.GridExit.Floor
import Engine.Charged

/-!
# Scalar requests and exact-integer work of grid bisection

The charged floor method makes exactly the same requests as
floorBracketM. It also carries explicit local charges for
computing the integer midpoint, forming the rational constant,
updating the bracket and controlling the loop. This work is
accounted on every admissible reply path, independent of the
scalar comparison's actual answer.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec

/-- Metered integer bracket search over the opaque scalar service.
The integer and rational arithmetic has a fixed local operation
count per halving; the two scalar requests are tracked separately
by Method.Within. -/
def floorPlanM {V : Type} (μ : ℕ) (x : V) :
    ℕ → ℤ → ℤ → Method (OpRet V) (Charged ℤ)
  | 0, lo, _ => pure (Charged.pay 1 lo)
  | k + 1, lo, hi => do
    let mid := Charged.pay 3 ((lo + hi) / 2)
    let q := Charged.pay 3 ((mid.value : ℚ) / (μ : ℚ))
    let z ← Method.ask (R := OpRet V) (.const q.value)
    let below : Bool ← Method.ask (R := OpRet V) (.le z x)
    let next ← if below then floorPlanM μ x k mid.value hi
      else floorPlanM μ x k lo mid.value
    pure (mid.thenDo fun _ => q.thenDo fun _ =>
      (Charged.pay 2 ()).thenDo fun _ => next)

/-- The metered search makes the same adaptive scalar requests
and returns the same value as the ordinary bracket method. -/
-- Sketch: Induct on the step count and inspect the two possible
-- comparison replies. The recorded local charges have no effect
-- on the returned bracket endpoint.
theorem floorPlanM_erase {V : Type} (μ : ℕ) (x : V) (k : ℕ) (lo hi : ℤ) :
    (do let z ← floorPlanM μ x k lo hi; pure z.value) = floorBracketM μ x k lo hi := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    simp only [floorPlanM, floorBracketM, bind_assoc, Charged.pay_value]
    congr 1
    funext z
    congr 1
    funext below
    cases below
    · simp only [Bool.false_eq_true, if_false, bind_assoc, pure_bind, Charged.thenDo_value,
        Charged.pay_value]
      exact ih lo ((lo + hi) / 2)
    · simp only [eq_self_iff_true, if_true, bind_assoc, pure_bind, Charged.thenDo_value,
        Charged.pay_value]
      exact ih ((lo + hi) / 2) hi

/-- All reply paths use the same two scalar asks per halving. -/
-- Sketch: Charge the opaque constant and comparison requests
-- and then the recursive continuation in either branch.
theorem floorPlanM_within {V : Type} (μ : ℕ) (x : V) (k : ℕ) (lo hi : ℤ)
    (hCost : ℕ) :
    (floorPlanM μ x k lo hi).Within (opFee hCost) (2 * k) := by
  induction k generalizing lo hi with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    unfold floorPlanM
    dsimp only
    refine ((Method.within_ask (R := OpRet V) _ (opFee hCost)).bind (m := 1 + 2 * k) ?_).mono ?_
    · intro z
      refine (Method.within_ask (R := OpRet V) (.le z x) (opFee hCost)).bind ?_
      intro below
      cases below
      · simp only [Bool.false_eq_true, if_false]
        exact (ih lo ((lo + hi) / 2)).bind (m := 0) (fun _ => Method.within_pure _ _)
      · simp only [eq_self_iff_true, if_true]
        exact (ih ((lo + hi) / 2) hi).bind (m := 0) (fun _ => Method.within_pure _ _)
    · simp only [opFee, Nat.mul_succ]
      omega

/-- Every possible reply path pays the stated exact local work
of the metered bracket search. -/
-- Sketch: The two comparison branches both recurse on k fewer
-- steps and add the same eight local operation events.
theorem floorPlanM_work {V : Type} (μ : ℕ) (x : V) (k : ℕ) (lo hi : ℤ) :
    (floorPlanM μ x k lo hi).Ensures (fun z => z.cost = 8 * k + 1) := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    simp only [floorPlanM, Method.ensures_bind, Method.ensures_ask, Charged.pay_value]
    intro z below
    cases below
    · simp only [Bool.false_eq_true, if_false, Method.ensures_bind, Method.ensures_pure]
      exact (ih lo ((lo + hi) / 2)).weaken (fun w hw => by
        simp only [Charged.thenDo_cost, Charged.pay_cost, hw, Nat.mul_succ]
        omega)
    · simp only [eq_self_iff_true, if_true, Method.ensures_bind, Method.ensures_pure]
      exact (ih ((lo + hi) / 2) hi).weaken (fun w hw => by
        simp only [Charged.thenDo_cost, Charged.pay_cost, hw, Nat.mul_succ]
        omega)

/-- Exact evaluation of the metered plan returns the mathematical
floor with its recorded integer-work count. -/
-- Sketch: Erase the meter and apply bracket correctness; the
-- work bound holds on every reply path including the exact one.
theorem floorPlanM_eval (μ : ℕ) (x : ℝ) (k : ℕ) (lo hi : ℤ)
    (hμ : 0 < μ) (hlo : (lo : ℝ) ≤ (μ : ℝ) * x)
    (hhi : (μ : ℝ) * x < (hi : ℝ)) (hw : hi - lo = (2 : ℤ) ^ k) :
    (evalExact (floorPlanM μ x k lo hi)).value = ⌊(μ : ℝ) * x⌋ := by
  have he := congrArg evalExact (floorPlanM_erase μ x k lo hi)
  simp only [evalExact_bind, evalExact_pure] at he
  exact he.trans (floorBracketM_eval μ x k lo hi hμ hlo hhi hw)

end BlockFlow.Impl.GridExit
