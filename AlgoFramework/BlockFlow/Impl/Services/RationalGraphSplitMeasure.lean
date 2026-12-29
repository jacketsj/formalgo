import BlockFlow.Impl.Services.RationalGraphSize

/-!
# Split finite graph work accounts

Expose the structural charge and the separate arithmetic-query and
sign-bit charge for a controller keeping independent accounts.
Input scaling expressions are included in the structural charge.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Approx.Level
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling BlockFlow.Gen.IncidentPack

variable {n m : ℕ}

/-- Return independent structural and scalar/sign query accounts. -/
def finiteGraphSplitMeasuredM (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Method Level.SignRet (Option (Family n) × ℕ × ℕ) := do
  let envelope := dyadicPlan (35 * ell)
  let B := envelope.value
  if n ≤ B ∧ m ≤ B then
    let plan := rationalScalePlan w ell
    let out ← Level.rationalSignsMeasured (roundedFullMeasuredBuilderM
      (fun D z => pure (gridFloorRat D z)) G (Method.readVector plan.value) B (a + 1))
    match out with
    | none => pure (none, plan.cost + envelope.cost + 8, 0)
    | some ((f,cost),q) => pure (f, cost + plan.cost + envelope.cost + 8, q)
  else pure (none, envelope.cost + 8, 0)

-- Sketch: Summing the two charges recovers the earlier service
-- at every interpreter terminal.
theorem finiteGraphSplitMeasuredM_sum (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    (fun out => (out.1, out.2.1 + out.2.2)) <$> finiteGraphSplitMeasuredM G w ell a =
      finiteGraphMeasuredM G w ell a := by
  unfold finiteGraphSplitMeasuredM finiteGraphMeasuredM
  simp only [(dyadicPlan_spec _).1]
  by_cases h : n ≤ 2 ^ (35 * ell) ∧ m ≤ 2 ^ (35 * ell)
  · rw [if_pos h, if_pos h]
    rw [← bind_pure_comp, bind_assoc]
    congr 1
    funext out
    rcases out with _ | ⟨⟨f,cost⟩,q⟩
    · simp [pure_bind]
    · simp only [pure_bind]
      congr 2 <;> omega
  · rw [if_neg h, if_neg h]
    simp

-- Sketch: Combining or discarding two counters has the same
-- first component, and the combined service already erases.
theorem finiteGraphSplitMeasuredM_value (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    Prod.fst <$> finiteGraphSplitMeasuredM G w ell a = finiteGraphM G w ell a := by
  rw [← finiteGraphEagerM_eq]
  unfold finiteGraphEagerM
  rw [← finiteGraphSplitMeasuredM_sum, Functor.map_map]

-- Sketch: The two actual nonnegative counts fit their joint
-- public envelope. Each is also separately bounded by it.
theorem finiteGraphSplitMeasuredM_work (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) :
    (finiteGraphSplitMeasuredM G w ell a).Ensures (fun out =>
      out.2.1 + out.2.2 ≤ finiteGraphWorkPolynomial ell a * (1 + n + 2 * m)) := by
  have h := finiteGraphMeasuredM_work G w ell a
  rw [← finiteGraphSplitMeasuredM_sum, Method.ensures_map] at h
  exact h

-- Sketch: Project the original all-path size and volume theorem
-- through the combined-account output equality.
theorem finiteGraphSplitMeasuredM_size_weight
    (G : Digraph n m) (w : Fin m → ℚ) (ell a : ℕ) (weight : Fin n → ℕ) :
    (finiteGraphSplitMeasuredM G w ell a).Ensures (fun y => ∀ f, y.1 = some f →
      f.count ≤ levelCountBound (Online.bound ell) * n ∧
      Buckets.size f.rows ≤ levelCountBound (Online.bound ell) * n ∧
      familyWeight weight f ≤ levelCountBound (Online.bound ell) * ∑ u, weight u) := by
  have h := finiteGraphMeasuredM_size_weight G w ell a weight
  rw [← finiteGraphSplitMeasuredM_sum, Method.ensures_map] at h
  exact h

end BlockFlow.Impl.Services
