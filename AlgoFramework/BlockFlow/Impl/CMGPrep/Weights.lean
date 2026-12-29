import BlockFlow.Spec.EvalGather
import BlockFlow.Approx.CMGSparseWeights

/-!
# D12 preparation of game weights

Traverse the selected original edges once, adding their capacities to
both endpoints if they are not loops. Apply the parent-set mask and
construct the padded weight vector with one comparison per vertex.
A final summation gives the fixed parent volume. The prepared vectors
can then be read by every round without recomputing incident sums.
-/

namespace BlockFlow.Impl.CMGPrep

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen Finset

variable {A : Type} {n m : ℕ} (G : Digraph n m)

/-- Add the selected nonloop edge's capacity to its two endpoint cells. -/
def degreeStep (c : Fin m → A) (selected : Fin m → Bool) (acc : Vector A n) (e : Fin m) :
    Method (OpRet A) (Vector A n) :=
  if selected e && decide (G.tail e ≠ G.head e) then do
    let x ← Method.ask (R := OpRet A) (.add acc[(G.tail e).val] (c e))
    let next := acc.set (G.tail e).val x
    let y ← Method.ask (R := OpRet A) (.add next[(G.head e).val] (c e))
    pure (next.set (G.head e).val y)
  else pure acc

/-- Weighted degree by one edge traversal with zero initial cells. -/
def degreeM (c : Fin m → A) (selected : Fin m → Bool) : Method (OpRet A) (Fin n → A) := do
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let result ← (List.finRange m).foldlM (degreeStep G c selected) (Vector.replicate n zero)
  pure (Method.readVector result)

/-- Structural predicate for an edge to cross either label partition or
parent membership. It reads only the two endpoint entries. -/
def selectedEdge (P : Fin n → ℕ) (active : Fin n → Bool) (e : Fin m) : Bool :=
  decide (P (G.tail e) ≠ P (G.head e)) || decide (active (G.tail e) ≠ active (G.head e))

/-- Padding comparison used at each vertex. -/
def pad (one w : A) : Method (OpRet A) A := do
  let small : Bool ← Method.ask (R := OpRet A) (.le w one)
  pure (if small then one else w)

/-- Prepared actual and padded weight tables, and their parent total. -/
structure Weights (A : Type) (n : ℕ) where
  actual : Fin n → A
  padded : Fin n → A
  total : A

/-- All weight preparation uses one graph traversal and two vertex traversals. -/
def weightsM [Inhabited A] (c : Fin m → A) (P : Fin n → ℕ) (active : Fin n → Bool) :
    Method (OpRet A) (Weights A n) := do
  let d ← degreeM G c (selectedEdge G P active)
  let zero ← Method.ask (R := OpRet A) (.const 0)
  let one ← Method.ask (R := OpRet A) (.const 1)
  let actual := fun v => if active v then d v else zero
  let padded ← Method.gather (fun v => pad one (actual v))
  let total ← (List.finRange n).foldlM
    (fun acc v => Method.ask (R := OpRet A) (.add acc (actual v))) zero
  pure ⟨actual, padded, total⟩

-- Sketch: Only a selected nonloop edge uses scalar operations, two additions.
theorem degreeStep_within (c : Fin m → A) (selected : Fin m → Bool) (acc : Vector A n)
    (e : Fin m) (hCost : ℕ) : (degreeStep G c selected acc e).Within (opFee hCost) 2 := by
  unfold degreeStep
  split
  · exact fun _ _ => Nat.le_refl _
  · exact Method.within_pure _ _

-- Sketch: Initialize zero once, then count the two-request bound for
-- each edge index.
theorem degreeM_within (c : Fin m → A) (selected : Fin m → Bool) (hCost : ℕ) :
    (degreeM G c selected).Within (opFee hCost) (1 + 2 * m) := by
  unfold degreeM
  refine ((Method.within_ask _ _).bind (m := 2 * m) ?_).mono (by rfl)
  intro zero
  have h := Method.Within.foldlM (fun _ => 2) (fun a e => degreeStep_within G c selected a e hCost)
    (Vector.replicate n zero) (List.finRange m)
  have hl : ((List.finRange m).map fun _ => 2).sum = 2 * m := by simp [List.sum_replicate, mul_comm]
  rw [hl] at h
  exact h.bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: One comparison per vertex pads weights. One addition per
-- vertex sums the actual table, following the weighted-degree scan.
theorem weightsM_within [Inhabited A] (c : Fin m → A) (P : Fin n → ℕ)
    (active : Fin n → Bool) (hCost : ℕ) :
    (weightsM G c P active).Within (opFee hCost) (2 * m + 2 * n + 3) := by
  unfold weightsM
  refine ((degreeM_within G c (selectedEdge G P active) hCost).bind
    (m := 1 + (1 + (n * 1 + n * 1))) ?_).mono (by omega)
  intro d
  refine (Method.within_ask _ _).bind ?_
  intro zero
  refine (Method.within_ask _ _).bind ?_
  intro one
  have hp : ∀ v, (pad one (if active v then d v else zero)).Within (opFee hCost) 1 :=
    fun _ _ => Nat.le_refl _
  refine (gather_within (A := A) hp).bind ?_
  intro padded
  have hstep (a : A) (v : Fin n) :
      (Method.ask (R := OpRet A) (OpQ.add a (if active v then d v else zero))).Within (opFee hCost) 1 :=
    fun _ => Nat.le_refl _
  have hs := Method.Within.foldlM (fun _ => 1) hstep zero (List.finRange n)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange] at hs
  exact hs.bind (m := 0) (fun _ => Method.within_pure _ _)

-- Sketch: The exact additions are the same two-cell writes used by the
-- endpoint accumulator, with zero edge contribution on unselected edges.
theorem degreeStep_eval (c : Fin m → ℝ) (selected : Fin m → Bool) (acc : Vector ℝ n)
    (e : Fin m) :
    let w := fun e => if selected e = true ∧ G.tail e ≠ G.head e then c e else 0
    Method.readVector (evalExact (degreeStep G c selected acc e)) =
      endpointStep G w w (Method.readVector acc) e := by
  have read (a : Vector ℝ n) (i : Fin n) : a[i.val] = Method.readVector a i := rfl
  simp only [degreeStep, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h
  · simp only [evalExact_bind, evalExact_ask, evalOp, evalExact_pure, read, Method.readVector_set,
      endpointStep, h.1, true_and]
    rw [if_pos h.2]
  · simp only [evalExact_pure, endpointStep, h, if_false, add_zero, Function.update_eq_self]

-- Sketch: Start from zero, simulate the edge traversal by endpoint
-- additions, then identify the selected-degree scan.
theorem degreeM_eval (c : Fin m → ℝ) (selected : Fin m → Bool) :
    evalExact (degreeM G c selected) = degreeScan G c (fun e => selected e = true) := by
  simp only [degreeM, evalExact_bind, evalExact_ask, evalExact_pure, evalOp, Rat.cast_zero]
  rw [eval_fold_sim (degreeStep G c selected) _ _ _ (degreeStep_eval G c selected)]
  rw [show (List.finRange m).map (fun a => a) = List.finRange m from List.map_id _]
  have h : Method.readVector (Vector.replicate n (0 : ℝ)) = fun _ => 0 := by
    funext i
    exact Vector.getElem_replicate _
  rw [h]
  rfl

-- Sketch: Label inequality and inequality of endpoint membership bits
-- are exactly the two crossing predicates.
theorem selectedEdge_iff (P : Fin n → ℕ) (U : Finset (Fin n)) (active : Fin n → Bool)
    (ha : ∀ v, active v = decide (v ∈ U)) (e : Fin m) :
    selectedEdge G P active e = true ↔ CrossP G P e ∨ CrossS G U e := by
  unfold selectedEdge CrossP CrossS Digraph.Crosses
  rw [ha, ha]
  by_cases ht : G.tail e ∈ U <;> by_cases hh : G.head e ∈ U <;> simp [ht, hh]

-- Sketch: Exact comparison and branch choose the maximum of w and one.
theorem pad_eval (w : ℝ) : evalExact (pad 1 w) = max 1 w := by
  by_cases h : w ≤ 1
  · simp [pad, evalOp, h]
  · simp [pad, evalOp, h, max_eq_right (le_of_lt (lt_of_not_ge h))]

-- Sketch: Induction on the vertex list adds exactly its entries.
theorem sumFold_eval (d : Fin n → ℝ) (xs : List (Fin n)) (acc : ℝ) :
    evalExact (xs.foldlM (fun a v => Method.ask (R := OpRet ℝ) (.add a (d v))) acc) =
      acc + (xs.map d).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons v xs ih =>
    rw [List.foldlM_cons, evalExact_bind, ih]
    change acc + d v + (xs.map d).sum = _
    simp [add_assoc]

-- Sketch: The selected-edge predicate matches the dW definition. The
-- incidence scan and parent mask produce the actual table, padding is
-- pointwise and the total sums the table, which vanishes outside the parent.
theorem weightsM_eval (c : Fin m → ℝ) (P : Fin n → ℕ) (U : Finset (Fin n))
    (active : Fin n → Bool) (ha : ∀ v, active v = decide (v ∈ U)) :
    evalExact (weightsM G c P active) =
      let d := dW G c P U
      Weights.mk d (fun v => max 1 (d v)) (∑ v ∈ U, d v) := by
  have hd : (fun v => if active v then
      degreeScan G c (fun e => selectedEdge G P active e = true) v else 0) = dW G c P U := by
    funext v
    rw [ha, degreeScan_eq]
    unfold dW
    simp only [decide_eq_true_eq]
    split_ifs
    · unfold degIn
      simp only [sum_filter, selectedEdge_iff G P U active ha]
    · rfl
  simp only [weightsM, evalExact_bind, degreeM_eval, evalExact_ask, evalOp, Rat.cast_zero,
    Rat.cast_one, eval_gather, pad_eval, sumFold_eval, zero_add, evalExact_pure]
  rw [hd]
  have he : ((List.finRange n).map (dW G c P U)).sum = ∑ v ∈ U, dW G c P U v := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
    exact (sum_subset (subset_univ U) (fun v _ hv => by simp [dW, hv])).symm
  rw [he]
  have hp := congrArg (fun d : Fin n → ℝ => fun v => max 1 (d v)) hd
  exact congrArg (fun p => Weights.mk (dW G c P U) p (∑ v ∈ U, dW G c P U v)) hp

end BlockFlow.Impl.CMGPrep
