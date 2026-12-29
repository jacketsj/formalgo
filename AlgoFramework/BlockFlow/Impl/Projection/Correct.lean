import BlockFlow.Impl.Projection.Replay
import BlockFlow.Approx.CMGSparseProjectionReplay

/-!
# Agreement with the flow-matrix analysis

LRW Appendix A. The dense matrix appears only in the postcondition.
No positivity, distinctness, loop exclusion or exact matching property
is needed for the replay identity.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut BlockFlow.Approx

variable {n : ℕ} (d z : Fin n → ℝ)

/-- Interpret an input record at the exact scalar type. -/
def Edge.arc (e : Edge ℝ n) : Arc (Fin n) := ⟨e.tail, e.head, e.amount⟩

-- Sketch: Evaluate the arithmetic service and read through both
-- updates. The head sees the tail update in both models.
theorem step_eval (a : Vector ℝ n) (e : Edge ℝ n) :
    Method.readVector (evalExact (step d z a e)) =
      projectionRecordStep d z (Method.readVector a) e.arc := by
  simp only [step, evalExact_bind, evalExact_pure, evalExact_ask, evalOp, Rat.cast_ofNat]
  have read (v : Vector ℝ n) (i : Fin n) : v[i.val] = Method.readVector v i := rfl
  simp only [read, Method.readVector_set]
  rfl

-- Sketch: Simulate the vector fold by the mathematical update on
-- functions, starting with the same entries everywhere.
theorem update_eval (es : List (Edge ℝ n)) :
    evalExact (update d z es) = sparseProjectionUpdate d z (es.map Edge.arc) := by
  rw [update, evalExact_bind, evalExact_pure,
    eval_fold_sim (step d z) _ _ _ (step_eval d z)]
  have h : Method.readVector (Vector.ofFn z) = z := by
    funext i
    simp [Method.readVector]
  rw [h]
  rfl

-- Sketch: The only two constants in the first gather are ±1.
theorem start_eval (σ : Fin n → Bool) (i : Fin n) :
    evalExact (start d σ i) = d i * sgn (σ i) := by
  change d i * (Rat.cast (if σ i then 1 else -1) : ℝ) = _
  unfold sgn
  cases σ i <;> simp

-- Sketch: Simulate the outer fold by the real replay, normalize at
-- each vertex and invoke the matrix identity for the whole history.
theorem replay_correct (history : List (List (Edge ℝ n))) (σ : Fin n → Bool) :
    ((replay d history σ).link exact).Ensures (fun r =>
      r = fmProj d (historyMatrix d (history.map (List.map Edge.arc))) σ) := by
  rw [link_exact_iff, ← projectionReplay_correct]
  simp only [replay, evalExact_bind, eval_gather, start_eval]
  have h := eval_fold_sim (update d) (sparseProjectionUpdate d) id
    (List.map Edge.arc) (update_eval d) history (fun i => d i * sgn (σ i))
  simp only [id_eq] at h
  rw [h]
  rfl

end BlockFlow.Impl.Projection
