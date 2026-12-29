import BlockFlow.Impl.CMGPrep.Weights
import BlockFlow.Approx.Repair.Setting

/-!
# Opaque residual boundary degrees for repair

One local edge traversal accumulates capacities crossing the removed
set inside the parent. Keep only the endpoint on the surviving side.
This realizes the repair source contribution from removed vertices
without computing a separate capacity sum for each vertex.
-/

namespace BlockFlow.Impl.Repair

open Engine BlockFlow.Spec BlockFlow.Approx Finset

variable {V : Type} {n m : ℕ} (G : Digraph n m)

/-- An internal edge crossing the removed-set membership bits. -/
def selected (parent removed : Fin n → Bool) (e : Fin m) : Bool :=
  parent (G.tail e) && parent (G.head e) &&
    decide (removed (G.tail e) ≠ removed (G.head e))

/-- Compute the boundary degree and retain only surviving endpoints. -/
def outerM (c : Fin m → V) (parent removed : Fin n → Bool) :
    Method (OpRet V) (Fin n → V) := do
  let d ← CMGPrep.degreeM G c (selected G parent removed)
  let zero ← Method.ask (R := OpRet V) (.const 0)
  pure (fun v => if parent v && !removed v then d v else zero)

-- Sketch: The edge-degree update uses at most two additions per edge.
-- The zero seed and outside zero value cost two constants.
theorem outerM_within (c : Fin m → V) (parent removed : Fin n → Bool) (hCost : ℕ) :
    (outerM G c parent removed).Within (opFee hCost) (2 * m + 2) := by
  unfold outerM
  refine ((CMGPrep.degreeM_within G c (selected G parent removed) hCost).bind (m := 1) ?_).mono (by omega)
  intro d
  exact (Method.within_ask _ _).bind (m := 0) (fun _ => Method.within_pure _ _)

variable {G}

/-- Sketch: The endpoint masks and inequality test identify precisely
an internal edge crossing the removed set. -/
theorem selected_iff (A R : Finset (Fin n)) (parent removed : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ A)) (hr : ∀ v, removed v = decide (v ∈ R)) (e : Fin m) :
    selected G parent removed e = true ↔
      G.tail e ∈ A ∧ G.head e ∈ A ∧ CrossS G R e := by
  unfold selected CrossS Digraph.Crosses
  simp only [hp, hr, Bool.and_eq_true, decide_eq_true_eq]
  by_cases ht : G.tail e ∈ R <;> by_cases hh : G.head e ∈ R <;> simp [ht, hh, and_assoc]

-- Sketch: At a surviving vertex, an internal crossing edge contributes
-- exactly its original capacity if its other endpoint is in R.
-- This is capTo with induced capacities, whose omitted edges contribute zero.
theorem degree_outer (c : Fin m → ℝ) (A R : Finset (Fin n)) (v : Fin n) (hv : v ∈ A \ R) :
    degIn G c (fun e => G.tail e ∈ A ∧ G.head e ∈ A ∧ CrossS G R e) v =
      capTo G (indCap G c A) R v := by
  obtain ⟨hA, hR⟩ := mem_sdiff.mp hv
  unfold degIn capTo
  rw [sum_filter, sum_filter]
  apply sum_congr rfl
  intro e _
  unfold CrossS Digraph.Crosses indCap
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [ht, hh, hA, hR, Ne.symm] <;>
    split_ifs <;> simp_all

-- Sketch: Exact degree accumulation realizes the selected degree
-- predicate, and the surviving-side mask yields the outer weighting.
theorem outerM_eval (c : Fin m → ℝ) (A R : Finset (Fin n)) (parent removed : Fin n → Bool)
    (hp : ∀ v, parent v = decide (v ∈ A)) (hr : ∀ v, removed v = decide (v ∈ R)) :
    evalExact (outerM G c parent removed) = Repair.outer G c A R := by
  simp only [outerM, evalExact_bind, CMGPrep.degreeM_eval, evalExact_ask, evalOp, Rat.cast_zero,
    evalExact_pure, degreeScan_eq]
  funext v
  by_cases hv : v ∈ A \ R
  · have hm := mem_sdiff.mp hv
    simp only [hp, hr, hm.1, hm.2, decide_true, decide_false, Bool.not_false, Bool.and_self,
      if_true, Repair.outer, if_pos hv]
    unfold degIn
    simp only [selected_iff A R parent removed hp hr]
    exact degree_outer c A R v hv
  · have hm : ¬ (v ∈ A ∧ v ∉ R) := by simpa [mem_sdiff] using hv
    simp [hp, hr, hm, Repair.outer, hv]

end BlockFlow.Impl.Repair
