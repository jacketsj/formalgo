import BlockFlow.Impl.Fair.ResponseMeasure
import BlockFlow.Impl.Fair.Mean

/-!
# Measured multiplicative weights and mean flow

Each actually reached weighted response pays the retained sort and
sparse row/edge scans. A fitted response updates all signed weights
by a row-local pass. The response fuel bounds the structural fee
independently of replies, and the final mean reads exactly the
successful list of indexed action vectors.
-/

namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec

variable {V : Type} [Inhabited V] {n m L : ℕ}
variable (G : Digraph n m) (d : RowData n m L) (members : Vector (List (Fin L)) n)
variable (u : BoxData V m) (b : Fin n → V) (zero one ρ : V) (inv : Fin L → V)

/-- Weight-update row reads, output gather, and one control block. -/
def updateScanBudget (L rowSize : ℕ) : ℕ := 16 * (L + rowSize + 1)

/-- Bounded actual response loop with retained structural meter. -/
def runWeightsMeasured : ℕ → (Fin L → V × V) →
    Method (OpRet V) (Charged (Sum (Vector Bool n) (List (Fin m → V))))
  | 0, _ => pure ⟨.inr [], 4⟩
  | k + 1, w => do
    let out ← responseMeasured G d members u b zero inv w
    match out.value with
    | .inl S => pure ⟨.inl S, out.cost + 4⟩
    | .inr a =>
      let next ← updateM d zero one ρ inv a.error w
      let result ← runWeightsMeasured k next
      pure ⟨result.value.map id (List.cons a.flow),
        out.cost + updateScanBudget L d.vertexSize + result.cost + 4⟩

-- Sketch: Erase the structural meter of the current weighted
-- response. The update and recursive continuation then use the
-- same reply, and erasing the continuation gives the original list.
theorem runWeightsMeasured_value (K : ℕ) (w : Fin L → V × V) :
    Charged.value <$> runWeightsMeasured G d members u b zero one ρ inv K w =
      runWeightsM G d members u b zero one ρ inv K w := by
  induction K generalizing w with
  | zero => rfl
  | succ K ih =>
    unfold runWeightsMeasured runWeightsM
    rw [← bind_pure_comp, bind_assoc]
    conv_rhs => rw [← responseMeasured_value, ← bind_pure_comp, bind_assoc]
    apply congrArg (fun h => responseMeasured G d members u b zero inv w >>= h)
    funext out
    simp only [pure_bind]
    cases h : out.value with
    | inl S => rfl
    | inr a =>
      rw [bind_assoc]
      apply congrArg (fun h => updateM d zero one ρ inv a.error w >>= h)
      funext next
      rw [bind_assoc]
      simp only [pure_bind]
      conv_rhs => rw [← ih next, ← bind_pure_comp, bind_assoc]
      congr 1

/-- One response, fitted weight gather, and continuation charge. -/
def weightStructuralBudget (n m L memberships rowSize : ℕ) : ℕ :=
  responseStructuralBudget n m L memberships + updateScanBudget L rowSize + 4

-- Sketch: Induct on the response fuel. Each reached response
-- retains its measured work bound; a certificate skips the update
-- and remaining responses. A full action list has exactly K entries.
theorem runWeightsMeasured_work (K : ℕ) (w : Fin L → V × V) :
    (runWeightsMeasured G d members u b zero one ρ inv K w).Ensures (fun out =>
      out.cost ≤ 4 + K * weightStructuralBudget n m L (Buckets.size members) d.vertexSize ∧
      ResultLength K out.value) := by
  let F := weightStructuralBudget n m L (Buckets.size members) d.vertexSize
  induction K generalizing w with
  | zero => exact ⟨by change 4 ≤ 4 + 0 * F; simp, rfl⟩
  | succ K ih =>
    unfold runWeightsMeasured
    rw [Method.ensures_bind]
    refine (responseMeasured_work G d members u b zero inv w).weaken ?_
    intro out hout
    cases h : out.value with
    | inl S =>
      apply (Method.ensures_pure _ _).mpr
      refine ⟨?_, trivial⟩
      change out.cost + 4 ≤ 4 + (K + 1) * F
      rw [Nat.add_mul, Nat.one_mul]
      unfold F weightStructuralBudget
      omega
    | inr a =>
      rw [Method.ensures_bind]
      apply Method.any_reply
      intro next
      rw [Method.ensures_bind]
      refine (ih next).weaken ?_
      intro r hr
      apply (Method.ensures_pure _ _).mpr
      refine ⟨?_, ?_⟩
      · change out.cost + updateScanBudget L d.vertexSize + r.cost + 4 ≤ 4 + (K + 1) * F
        have hr' : r.cost ≤ 4 + K * F := hr.1
        rw [Nat.add_mul, Nat.one_mul]
        have he : out.cost + updateScanBudget L d.vertexSize + 4 ≤ F := by
          unfold F weightStructuralBudget
          omega
        omega
      · cases hrv : r.value with
        | inl S => trivial
        | inr xs =>
          have hlen := hr.2
          simp only [ResultLength, hrv] at hlen
          change (a.flow :: xs).length = K + 1
          simp [hlen]

/-- Charge the shared action-list count and one actual list pass
per edge in the final mean, including vector initialization. -/
def meanScanBudget (m actions : ℕ) : ℕ := 16 * (m + 1) * (actions + 1)

/-- Actual measured directed flow/violated-cut solver after row
normalization. -/
def solveWeightsMeasured (K : ℕ) :
    Method (OpRet V) (Charged (Sum (Vector Bool n) (Fin m → V))) := do
  let out ← runWeightsMeasured G d members u b zero one ρ inv K (fun _ => (one, one))
  match out.value with
  | .inl S => pure ⟨.inl S, out.cost⟩
  | .inr xs =>
    let f ← meanM zero xs
    pure ⟨.inr f, out.cost + meanScanBudget m xs.length⟩

-- Sketch: After erasing the response-list meter, the mean receives
-- exactly the original chronological action sequence.
theorem solveWeightsMeasured_value (K : ℕ) :
    Charged.value <$> solveWeightsMeasured G d members u b zero one ρ inv K =
      solveWeightsM G d members u b zero one ρ inv K := by
  unfold solveWeightsMeasured solveWeightsM
  rw [← bind_pure_comp, bind_assoc]
  conv_rhs => rw [← runWeightsMeasured_value, ← bind_pure_comp, bind_assoc]
  apply congrArg (fun h => runWeightsMeasured G d members u b zero one ρ inv K
    (fun _ => (one, one)) >>= h)
  funext out
  simp only [pure_bind]
  cases h : out.value with
  | inl S => rfl
  | inr xs =>
    rw [bind_assoc]
    simp only [pure_bind]

/-- Uniform structural fee of the weighted solver and final mean. -/
def solveWeightsStructuralBudget (n m L memberships rowSize K : ℕ) : ℕ :=
  4 + K * weightStructuralBudget n m L memberships rowSize + meanScanBudget m K

-- Sketch: Pay the actual response meter; a completed action list
-- has exactly K allocated action vectors, so the actual mean
-- traversal obeys the K-based scan allowance.
theorem solveWeightsMeasured_work (K : ℕ) :
    (solveWeightsMeasured G d members u b zero one ρ inv K).Ensures (fun out =>
      out.cost ≤ solveWeightsStructuralBudget n m L (Buckets.size members) d.vertexSize K) := by
  unfold solveWeightsMeasured
  rw [Method.ensures_bind]
  refine (runWeightsMeasured_work G d members u b zero one ρ inv K _).weaken ?_
  intro out hout
  cases h : out.value with
  | inl S =>
    apply (Method.ensures_pure _ _).mpr
    unfold solveWeightsStructuralBudget
    change out.cost ≤ _
    omega
  | inr xs =>
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro f
    apply (Method.ensures_pure _ _).mpr
    have hlen := hout.2
    simp only [ResultLength, h] at hlen
    change out.cost + meanScanBudget m xs.length ≤ _
    rw [hlen]
    unfold solveWeightsStructuralBudget
    exact Nat.add_le_add_right hout.1 _

end BlockFlow.Impl.Fair
