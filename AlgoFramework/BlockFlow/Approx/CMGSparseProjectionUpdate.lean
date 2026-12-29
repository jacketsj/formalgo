import BlockFlow.Gen.Shortcut.PairRecords
import BlockFlow.Approx.FlowMatrix
import Engine.Fold

/-!
# Applying one sparse symmetric matching to a scalar projection

LRW Appendix A, Claim `compute-projection`. The matching is represented
by weighted endpoint records. Each record contributes opposite deltas
at its two endpoints, computed from a read-only old projection vector.
A record scan writes these deltas into a separate vector. Its result
agrees with the dense matching formula even with parallel records.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n : ℕ}

/-- Scalar change at the tail of an undirected matching record. -/
noncomputable def projectionDelta (d z : Fin n → ℝ) (a : Arc (Fin n)) : ℝ :=
  a.amount / 2 * (z a.head / d a.head - z a.tail / d a.tail)

/-- Signed contribution of one record to a new scalar coordinate. -/
noncomputable def projectionContribution (d z : Fin n → ℝ) (a : Arc (Fin n)) (u : Fin n) : ℝ :=
  (if a.tail = u then projectionDelta d z a else 0) -
    (if a.head = u then projectionDelta d z a else 0)

/-- One record reads the old z at its endpoints and adds two opposite
changes to the new accumulator. The second update reads its current value,
so the formula also handles loops. -/
noncomputable def projectionRecordStep (d z : Fin n → ℝ) (acc : Fin n → ℝ) (a : Arc (Fin n)) :
    Fin n → ℝ :=
  let δ := projectionDelta d z a
  let next := Function.update acc a.tail (acc a.tail + δ)
  Function.update next a.head (next a.head - δ)

-- Sketch: Compute the effect of updating the two specified coordinates.
-- If they coincide, the two updates cancel.
theorem projectionRecordStep_eq (d z acc : Fin n → ℝ) (a : Arc (Fin n)) (u : Fin n) :
    projectionRecordStep d z acc a u = acc u + projectionContribution d z a u := by
  unfold projectionRecordStep projectionContribution
  by_cases ht : a.tail = u <;> by_cases hh : a.head = u <;>
    simp [Function.update_apply, ht, hh, Ne.symm, projectionDelta] <;> ring

/-- Scan all records, beginning with the old vector as the initial accumulator. -/
noncomputable def sparseProjectionUpdate (d z : Fin n → ℝ) (es : List (Arc (Fin n))) : Fin n → ℝ :=
  es.foldl (projectionRecordStep d z) z

-- Sketch: Induct over the record scan, using the old vector for each new delta.
-- The accumulated contributions are exactly their list sum.
theorem projectionScan_eq (d z acc : Fin n → ℝ) (es : List (Arc (Fin n))) (u : Fin n) :
    (es.foldl (projectionRecordStep d z) acc) u =
      acc u + (es.map fun a => projectionContribution d z a u).sum := by
  induction es generalizing acc with
  | nil => simp
  | cons a es ih =>
    simp only [List.foldl_cons, ih, projectionRecordStep_eq, List.map_cons, List.sum_cons]
    ring

-- Sketch: A single record contributes its weight to the two symmetric entries.
-- Summing the Laplacian update over the opposite endpoint gives its tail delta
-- or its negated head delta, with loops cancelling.
theorem projectionContribution_single (d z : Fin n → ℝ) (a : Arc (Fin n)) (u : Fin n) :
    projectionContribution d z a u =
      ∑ v, symMass [a] u v / 2 * (z v / d v - z u / d u) := by
  unfold projectionContribution projectionDelta symMass pairMass mass
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp_rw [add_div, add_mul]
  rw [sum_add_distrib]
  by_cases ht : a.tail = u <;> by_cases hh : a.head = u <;>
    simp [ht, hh, ite_div, ite_mul] <;> ring

-- Sketch: Splitting off the first record adds the corresponding two pair
-- entries. Distribute the finite sum and apply the single-record identity.
theorem projectionContributions_eq (d z : Fin n → ℝ) (es : List (Arc (Fin n))) (u : Fin n) :
    (es.map fun a => projectionContribution d z a u).sum =
      ∑ v, symMass es u v / 2 * (z v / d v - z u / d u) := by
  induction es with
  | nil => simp [symMass, pairMass, mass]
  | cons a es ih =>
    have he (v : Fin n) : symMass (a :: es) u v = symMass [a] u v + symMass es u v := by
      simp only [symMass, pairMass_cons]
      simp [pairMass, mass]
      ring
    simp only [List.map_cons, List.sum_cons, projectionContribution_single d z a u, ih, he,
      add_div, add_mul, sum_add_distrib]

-- Sketch: Substitute the accumulated list sum and identify it with the
-- symmetric matching matrix update.
theorem sparseProjectionUpdate_eq (d z : Fin n → ℝ) (es : List (Arc (Fin n))) (u : Fin n) :
    sparseProjectionUpdate d z es u = z u + ∑ v, symMass es u v / 2 * (z v / d v - z u / d u) := by
  unfold sparseProjectionUpdate
  rw [projectionScan_eq, projectionContributions_eq]

-- Sketch: The Engine fold uses the record transition directly. The metered
-- length counts one record step per input occurrence and one final unit;
-- each record step consists of a fixed number of indexed scalar operations.
theorem sparseProjection_scan (d z : Fin n → ℝ) :
    (Engine.Kernel.fold (projectionRecordStep d z)).Solves
      (fun x y => y.1 = x.1 ∧ ∀ u, y.2 u = x.2 u +
        ∑ v, symMass x.1 u v / 2 * (z v / d v - z u / d u))
      (fun x => x.1.length + 1) := by
  intro x
  obtain ⟨y, k, hrun, hpost, hwork⟩ := Engine.Kernel.fold_correct (projectionRecordStep d z) x
  refine ⟨y, k, hrun, ⟨hpost.1, fun u => ?_⟩, hwork⟩
  rw [hpost.2, projectionScan_eq, projectionContributions_eq]

end BlockFlow.Approx
