import BlockFlow.Impl.Fair.Normalize
import BlockFlow.Approx.Fair.Response
import Engine.Library.BucketTranspose

/-!
# Sparse signed-row weights and vertex potential

Store one negative and one positive multiplier per row. Compute a
signed coefficient using their difference and the cached reciprocal
scale. A single sparse transpose of the vertex rows supplies the
membership lists for each vertex, so gathering the potential visits
exactly the original membership volume.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Approx.Fair BlockFlow.Gen.CutCoords Finset

variable {V : Type} [Inhabited V] {n m L : ℕ}

/-- Signed weight function, first component for false and second for true. -/
def signed (w : Fin L → V × V) (i : Fin L × Bool) : V :=
  if i.2 then (w i.1).2 else (w i.1).1

/-- Transpose the fixed vertex rows once to sparse inverse memberships. -/
def RowData.members (d : RowData n m L) : Vector (List (Fin L)) n :=
  Buckets.transpose (Buckets.row d.vertices)

-- Sketch: Transpose storage is bounded by the original membership count.
theorem members_size (d : RowData n m L) : Buckets.size d.members ≤ d.vertexSize :=
  Buckets.size_transpose_le _

/-- One normalized signed coefficient. -/
def coeffM (w : V × V) (inv : V) : Method (OpRet V) V := do
  let diff ← Method.ask (R := OpRet V) (.sub w.2 w.1)
  Method.ask (R := OpRet V) (.mul diff inv)

/-- Gather the potential from the cached membership transpose. -/
def potentialM (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (zero : V) (inv : Fin L → V) (w : Fin L → V × V) :
    Method (OpRet V) (Fin n → V) := do
  let a ← Method.gather (fun i => coeffM (w i) (inv i))
  Method.gather (fun v => sumListM zero a (Buckets.row members v))

-- Sketch: Two scalar requests per row coefficient, then one addition
-- per inverse membership.
theorem potentialM_within (d : RowData n m L) (members : Vector (List (Fin L)) n)
    (zero : V) (inv : Fin L → V) (w : Fin L → V × V) (hCost : ℕ) :
    (potentialM d members zero inv w).Within (opFee hCost) (2 * L + Buckets.size members) := by
  unfold potentialM
  have hc : ∀ i, (coeffM (w i) (inv i)).Within (opFee hCost) 2 :=
    fun _ _ _ => Nat.le_refl _
  refine ((gather_within hc).bind (m := Buckets.size members) ?_).mono (by omega)
  intro a
  exact gather_within_sum (fun v => sumListM_within zero a (Buckets.row members v) hCost)

variable (G : Digraph n m) (b : Fin n → ℝ) (d : RowData n m L)
variable (caps : Fin L → Fin m → ℝ)

/-- Mathematical normalized factor corresponding to each stored row. -/
noncomputable def rowInv (i : Fin L) := 1 / (3 * (d.model caps i).scale G b)

-- Sketch: Sum over exactly the inverse membership list. The two signed
-- contributions combine to the positive-negative difference with the
-- common reciprocal normalization factor.
theorem potentialM_eval (w : Fin L → ℝ × ℝ) :
    evalExact (potentialM d d.members 0 (rowInv G b d caps) w) =
      potential G b (d.model caps) (signed w) := by
  simp only [potentialM, evalExact_bind, eval_gather, coeffM, evalExact_ask, evalOp, sumListM_eval]
  funext v
  rw [RowData.members, Buckets.row_transpose,
    ← List.sum_toFinset _ ((List.nodup_finRange L).filter _)]
  have hset : ((List.finRange L).filter (fun i => decide (v ∈ Buckets.row d.vertices i))).toFinset =
      univ.filter (fun i => v ∈ (d.model caps i).cut) := by
    ext i
    simp [RowData.model]
  rw [hset, sum_filter]
  unfold potential
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases h : v ∈ (d.model caps i).cut
  · simp [h, signed, rowInv]
    change ((w i).2 - (w i).1) * (1 / (3 * (d.model caps i).scale G b)) = _
    ring
  · simp [h, signed, rowInv]

variable {G b d caps}

/-- Update both signed weights using the one stored normalized row error. -/
def updateRow (zero one ρ inv : V) (error : Fin n → V) (vs : List (Fin n)) (w : V × V) :
    Method (OpRet V) (V × V) := do
  let err ← sumListM zero error vs
  let g ← Method.ask (R := OpRet V) (.mul err inv)
  let q ← Method.ask (R := OpRet V) (.mul ρ g)
  let a ← Method.ask (R := OpRet V) (.sub one q)
  let b ← Method.ask (R := OpRet V) (.add one q)
  let neg ← Method.ask (R := OpRet V) (.mul w.1 a)
  let pos ← Method.ask (R := OpRet V) (.mul w.2 b)
  pure (neg, pos)

/-- Gather all new weights after a fitted directed action. -/
def updateM (d : RowData n m L) (zero one ρ : V) (inv : Fin L → V)
    (error : Fin n → V) (w : Fin L → V × V) :
    Method (OpRet V) (Fin L → V × V) :=
  Method.gather (fun i => updateRow zero one ρ (inv i) error (Buckets.row d.vertices i) (w i))

-- Sketch: Charge the row's actual membership sum and six scalar updates.
theorem updateM_within (d : RowData n m L) (zero one ρ : V) (inv : Fin L → V)
    (error : Fin n → V) (w : Fin L → V × V) (hCost : ℕ) :
    (updateM d zero one ρ inv error w).Within (opFee hCost) (d.vertexSize + 6 * L) := by
  unfold updateM
  have h (i : Fin L) : (updateRow zero one ρ (inv i) error (Buckets.row d.vertices i) (w i)).Within
      (opFee hCost) ((Buckets.row d.vertices i).length + 6) := by
    unfold updateRow
    exact (sumListM_within zero error _ hCost).bind (m := 6) (fun _ _ _ _ _ _ _ => Nat.le_refl _)
  simpa [RowData.vertexSize, sum_add_distrib, mul_comm] using gather_within_sum h

-- Sketch: The sparse row sum is exactly its cut error, and the two
-- multipliers are the mathematical updates for negative and positive gain.
theorem updateM_eval (hd : d.WellFormed G) (w : Fin L → ℝ × ℝ) (ρ : ℝ) (f : Fin m → ℝ) :
    signed (evalExact (updateM d 0 1 ρ (rowInv G b d caps) (fun v => b v - G.inflow f v) w)) =
      BlockFlow.Gen.Weights.update ρ (signed w) (fun i => (d.model caps i.1).gain G b f i.2) := by
  funext i
  rcases i with ⟨i, sign⟩
  simp only [updateM, eval_gather, updateRow, evalExact_bind, sumListM_eval, evalExact_ask, evalOp, evalExact_pure]
  cases sign <;> simp only [signed, Bool.false_eq_true, if_false, if_true]
  all_goals rw [← List.sum_toFinset _ (hd.nodup i)]
  all_goals simp [signed, rowInv, Row.gain, Row.error, RowData.model, cutDemand,
    BlockFlow.Gen.Weights.update] <;> ring <;> simp

end BlockFlow.Impl.Fair
