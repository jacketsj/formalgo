import BlockFlow.Impl.Fair.RowsMeasure
import BlockFlow.Approx.Fair.Row

/-!
# Cached normalization of residual row constraints

Each row scale is the maximum of its absolute target demand and its
reference boundary capacity. The reciprocal of three times that
scale is cached for all multiplicative-weights rounds. A zero
denominator is handled explicitly. The row sums visit only the
supplied sparse membership lists.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {V : Type} [Inhabited V] {n m L : ℕ} (G : Digraph n m)

/-- One row's inverse normalization factor. -/
def inverseRow (zero one three : V) (b : Fin n → V) (c : Fin m → V)
    (vs : List (Fin n)) (es : List (Fin m)) : Method (OpRet V) V := do
  let demand ← sumListM zero b vs
  let boundary ← sumListM zero c es
  let ad ← Method.ask (R := OpRet V) (.abs demand)
  let small : Bool ← Method.ask (R := OpRet V) (.le ad boundary)
  let denom ← Method.ask (R := OpRet V) (.mul three (if small then boundary else ad))
  let empty : Bool ← Method.ask (R := OpRet V) (.le denom zero)
  if empty then pure zero else Method.ask (R := OpRet V) (.div one denom)

-- Sketch: The two traversals pay their actual lengths, followed by
-- five scalar operations including the zero-denominator guard.
theorem inverseRow_within (zero one three : V) (b : Fin n → V) (c : Fin m → V)
    (vs : List (Fin n)) (es : List (Fin m)) (hCost : ℕ) :
    (inverseRow zero one three b c vs es).Within (opFee hCost) (vs.length + es.length + 5) := by
  unfold inverseRow
  refine ((sumListM_within zero b vs hCost).bind (m := es.length + 5) ?_).mono (by omega)
  intro demand
  refine (sumListM_within zero c es hCost).bind (fun boundary => ?_)
  refine (Method.within_ask _ _).bind (m := 4) (fun ad => ?_)
  refine (Method.within_ask _ _).bind (m := 3) (fun small => ?_)
  refine (Method.within_ask _ _).bind (m := 2) (fun denom => ?_)
  refine (Method.within_ask _ _).bind (m := 1) ?_
  intro empty
  cases empty
  · exact Method.within_ask _ _
  · exact Method.within_pure _ _

-- Sketch: Exact max comparison picks the normalization scale.
-- A nonpositive maximum is zero, whose reciprocal is zero.
theorem inverseRow_eval (b : Fin n → ℝ) (c : Fin m → ℝ) (vs : List (Fin n)) (es : List (Fin m))
    (hc : ∀ e, 0 ≤ c e) :
    evalExact (inverseRow 0 1 3 b c vs es) = 1 / (3 * max |(vs.map b).sum| (es.map c).sum) := by
  unfold inverseRow
  rw [evalExact_bind, sumListM_eval, evalExact_bind, sumListM_eval]
  simp only [evalExact_bind, evalExact_ask, evalOp]
  simp only [decide_eq_true_eq, ← max_def]
  let M := max |(vs.map b).sum| (es.map c).sum
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left ..)
  have hm : (if decide (|(vs.map b).sum| ≤ (es.map c).sum) = true then (es.map c).sum else |(vs.map b).sum|) = M := by
    simp [M, max_def]
  erw [hm]
  change evalExact (if 3 * M ≤ 0 then (pure (0 : ℝ) : Method (OpRet ℝ) ℝ) else Method.ask (R := OpRet ℝ) (.div 1 (3 * M))) = 1 / (3 * M)
  by_cases h : M = 0
  · rw [if_pos (by rw [h, mul_zero])]
    simp [h, evalExact_pure]
  · have hp : 0 < M := lt_of_le_of_ne hM (Ne.symm h)
    rw [if_neg (not_le.mpr (by positivity : 0 < 3 * M))]
    rfl


/-- Gather all inverse scales from sparse row lists. -/
def inversesM (d : RowData n m L) (zero one three : V) (b : Fin n → V)
    (caps : Fin L → Fin m → V) : Method (OpRet V) (Fin L → V) :=
  Method.gather (fun i => inverseRow zero one three b (caps i)
    (Buckets.row d.vertices i) (Buckets.row d.edges i))

-- Sketch: Variable gather fee sums row lengths instead of multiplying
-- the number of rows by a worst-case dense input size.
theorem inversesM_within (d : RowData n m L) (zero one three : V) (b : Fin n → V)
    (caps : Fin L → Fin m → V) (hCost : ℕ) :
    (inversesM d zero one three b caps).Within (opFee hCost)
      (d.vertexSize + d.edgeSize + 5 * L) := by
  unfold inversesM
  refine (gather_within_sum (fun i =>
    inverseRow_within zero one three b (caps i) (Buckets.row d.vertices i) (Buckets.row d.edges i) hCost)).mono ?_
  simp [RowData.vertexSize, RowData.edgeSize, sum_add_distrib, mul_comm]

-- Sketch: Duplicate-free vertex and edge lists have the same sums
-- as the mathematical cut and its crossing-edge capacity.
theorem inversesM_eval {d : RowData n m L} (hd : d.WellFormed G) (b : Fin n → ℝ)
    (caps : Fin L → Fin m → ℝ) (hc : ∀ i e, 0 ≤ caps i e) :
    evalExact (inversesM d 0 1 3 b caps) = fun i => 1 / (3 * (d.model caps i).scale G b) := by
  rw [inversesM, eval_gather]
  funext i
  rw [inverseRow_eval b (caps i) _ _ (hc i), ← List.sum_toFinset _ (hd.nodup i),
    ← List.sum_toFinset _ (hd.edge_nodup i)]
  have he : (Buckets.row d.edges i).toFinset =
      univ.filter (G.Crosses (Buckets.row d.vertices i).toFinset) := by
    ext e
    simp [hd.edge_mem]
  rw [he, sum_filter]
  rfl

end BlockFlow.Impl.Fair
