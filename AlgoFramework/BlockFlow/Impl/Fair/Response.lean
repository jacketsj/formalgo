import BlockFlow.Impl.Fair.Weights
import BlockFlow.Impl.Fair.Sweep
import BlockFlow.Impl.Fair.Remainder

/-!
# Opaque weighted response for the residual box

Gather the normalized vertex potential, optimize each directed
interval by comparison, and evaluate its residual inflow error.
A sorted threshold sweep either returns a violated cut or certifies
that this fitted action has nonpositive weighted payoff. All
operations are sparse row scans, edge/vertex scans, and opaque sort.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {V : Type} [Inhabited V] {n m L : ℕ} (G : Digraph n m)

/-- Optimize one interval using the relative endpoint potentials. -/
def optimizerM (u : BoxData V m) (zero : V) (p : Fin n → V) :
    Method (OpRet V) (Fin m → V) :=
  Method.gather (fun e => do
    let reverse : Bool ← Method.ask (R := OpRet V) (.le (p (G.head e)) (p (G.tail e)))
    if reverse then Method.ask (R := OpRet V) (.sub zero (u.back e)) else pure (u.fwd e))

-- Sketch: At most one comparison and one negation per edge.
theorem optimizerM_within (u : BoxData V m) (zero : V) (p : Fin n → V) (hCost : ℕ) :
    (optimizerM G u zero p).Within (opFee hCost) (2 * m) := by
  unfold optimizerM
  refine (gather_within (b := 2) (hCost := hCost) ?_).mono (by omega)
  intro e
  refine (Method.within_ask _ _).bind (m := 1) ?_
  intro reverse
  cases reverse
  · exact Method.within_pure _ _
  · exact Method.within_ask _ _

-- Sketch: The sign of the gradient is the strict comparison of
-- endpoint potentials. The reverse branch chooses the negative
-- backward bound, including zero gradient.
theorem optimizerM_eval (u : BoxData ℝ m) (p : Fin n → ℝ) :
    evalExact (optimizerM G u 0 p) = boxOptimizer G u.model p := by
  rw [optimizerM, eval_gather]
  funext e
  simp only [evalExact_bind, evalExact_ask, evalOp, boxOptimizer, Digraph.grad, BoxData.model]
  by_cases h : p (G.head e) ≤ p (G.tail e)
  · simp only [h, decide_true, if_true, sub_pos, not_lt.mpr h, if_false]
    change 0 - u.back e = -u.back e
    simp
  · simp only [h, decide_false, Bool.false_eq_true, if_false, evalExact_pure, sub_pos, lt_of_not_ge h, if_true]

/-- A feasible flow action with its already evaluated vertex error. -/
structure Action (V : Type) (n m : ℕ) where
  flow : Fin m → V
  error : Fin n → V

/-- The result of one weighted response. -/
def responseM (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (u : BoxData V m) (b : Fin n → V) (zero : V) (inv : Fin L → V) (w : Fin L → V × V) :
    Method (OpRet V) (Sum (Vector Bool n) (Action V n m)) := do
  let p ← potentialM d members zero inv w
  let f ← optimizerM G u zero p
  let err ← remainderM G b f
  let cut ← sweepM p err zero
  match cut with
  | some S => pure (.inl S)
  | none => pure (.inr ⟨f, err⟩)

/-- Scalar price of a weighted response. -/
def responseFee (n m L memberships : ℕ) : ℕ :=
  (2 * L + memberships) + (2 * m + ((1 + 2 * m + n) + (n * Nat.clog 2 n + 3 * n)))

-- Sketch: Add sparse potential formation, optimizer, remainder scan
-- and the verified opaque sweep allowance.
theorem responseM_within (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (u : BoxData V m) (b : Fin n → V) (zero : V) (inv : Fin L → V) (w : Fin L → V × V) (hCost : ℕ) :
    (responseM G d members u b zero inv w).Within (opFee hCost)
      (responseFee n m L (Buckets.size members)) := by
  unfold responseM responseFee
  refine (potentialM_within d members zero inv w hCost).bind (fun p => ?_)
  refine (optimizerM_within G u zero p hCost).bind (fun f => ?_)
  refine (remainderM_within G b f hCost).bind (fun err => ?_)
  exact (sweepM_within p err zero hCost).bind (m := 0) (fun r => by cases r <;> exact Method.within_pure _ _)

variable (b : Fin n → ℝ) (u : BoxData ℝ m) (d : RowData n m L)
variable (caps : Fin L → Fin m → ℝ) (w : Fin L → ℝ × ℝ)

/-- Exact response contract needed by the multiplicative-weights loop. -/
def ResponsePost : Sum (Vector Bool n) (Action ℝ n m) → Prop
  | .inl S => Violation G b u.model (cutSet S)
  | .inr a => u.model.Fits a.flow ∧ a.error = remainder G b a.flow ∧
      ∑ i : Fin L × Bool, signed w i * (d.model caps i.1).gain G b a.flow i.2 ≤ 0

-- Sketch: A negative error on a lower threshold gives a violated
-- directed cut, because the linear optimizer saturates its outgoing
-- directions. If no such threshold exists, a positive weighted
-- pairing would contradict the residual sweep theorem.
theorem responseM_correct {c : Fin m → ℝ} (hu : u.model.Valid c) (hb : ZeroSum b) :
    ResponsePost G b u d caps w
      (evalExact (responseM G d d.members u b 0 (rowInv G b d caps) w)) := by
  classical
  let p := potential G b (d.model caps) (signed w)
  let f := boxOptimizer G u.model p
  let err := remainder G b f
  have h := sweepM_correct p err
  unfold responseM
  rw [evalExact_bind, potentialM_eval, evalExact_bind, optimizerM_eval, evalExact_bind,
    remainderM_eval, evalExact_bind]
  change ResponsePost G b u d caps w
    (evalExact (match evalExact (sweepM p err 0) with
      | some S => pure (.inl S)
      | none => pure (.inr ⟨f, err⟩)))
  cases he : evalExact (sweepM p err 0) with
  | some S =>
    rw [he] at h
    obtain ⟨v, hv, hn⟩ := h
    change Violation G b u.model (cutSet S)
    rw [hv]
    rw [hv] at hn
    unfold Violation
    have hsat := cutDemand_boxOptimizer_lower G u.model p (p v)
    change cutDemand (G.inflow f) (lower p (p v)) = _ at hsat
    have heq : cutDemand err (lower p (p v)) = cutDemand b (lower p (p v)) -
        cutDemand (G.inflow f) (lower p (p v)) := by
      simp [err, remainder, cutDemand, sum_sub_distrib]
    rw [heq, hsat] at hn
    linarith
  | none =>
    rw [he] at h
    change u.model.Fits f ∧ err = remainder G b f ∧ _
    refine ⟨boxOptimizer_fits G hu p, rfl, ?_⟩
    rw [← pairing_eq]
    apply le_of_not_gt
    intro hpos
    change 0 < ∑ v, p v * (b v - G.inflow f v) at hpos
    obtain ⟨v, hv⟩ := candidates_nonempty G b u.model hu hb p hpos
    have hv' : Violation G b u.model (lower p (p v)) := (mem_filter.mp hv).2
    have hnonneg := h v (by simp)
    have hsat := cutDemand_boxOptimizer_lower G u.model p (p v)
    change cutDemand (G.inflow f) (lower p (p v)) = _ at hsat
    have heq : cutDemand err (lower p (p v)) = cutDemand b (lower p (p v)) -
        cutDemand (G.inflow f) (lower p (p v)) := by
      simp [err, remainder, cutDemand, sum_sub_distrib]
    rw [heq, hsat] at hnonneg
    unfold Violation at hv'
    linarith

end BlockFlow.Impl.Fair
