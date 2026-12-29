import BlockFlow.Gen.Shortcut.Decompose

/-!
# Sparse endpoint record matrices

A list of weighted endpoint records represents a directed pair matrix by
summing the amounts with each pair of endpoints. Its transpose sum
represents an undirected matching. Parallel records have no effect on
these definitions and need not be grouped for sparse computations.
-/

namespace BlockFlow.Gen.Shortcut

open Finset

variable {n : ℕ}

/-- Weight represented on one ordered pair of vertices. -/
noncomputable def pairMass (es : List (Arc (Fin n))) (u v : Fin n) : ℝ :=
  mass es (fun a => a.tail = u ∧ a.head = v)

/-- Symmetric matching mass represented by the same list of records. -/
noncomputable def symMass (es : List (Arc (Fin n))) (u v : Fin n) : ℝ :=
  pairMass es u v + pairMass es v u

-- Sketch: The head of the list contributes its own amount exactly when the
-- endpoints match, and all other records keep their contributions.
theorem pairMass_cons (a : Arc (Fin n)) (es : List (Arc (Fin n))) (u v : Fin n) :
    pairMass (a :: es) u v = (if a.tail = u ∧ a.head = v then a.amount else 0) + pairMass es u v := rfl

-- Sketch: Sum the contribution of a record over the opposite endpoint. It
-- contributes once if its source matches the row and zero otherwise.
theorem pairMass_row (es : List (Arc (Fin n))) (u : Fin n) : ∑ v, pairMass es u v = rowMass es u := by
  classical
  induction es with
  | nil => simp [pairMass, rowMass, mass]
  | cons a es ih =>
    simp only [pairMass_cons, sum_add_distrib, ih]
    change (∑ v, if a.tail = u ∧ a.head = v then a.amount else 0) + rowMass es u =
      (if a.tail = u then a.amount else 0) + rowMass es u
    congr 1
    by_cases h : a.tail = u <;> simp [h]

-- Sketch: The column statement sums over all possible origins instead.
theorem pairMass_col (es : List (Arc (Fin n))) (v : Fin n) : ∑ u, pairMass es u v = colMass es v := by
  classical
  induction es with
  | nil => simp [pairMass, colMass, mass]
  | cons a es ih =>
    simp only [pairMass_cons, sum_add_distrib, ih]
    change (∑ u, if a.tail = u ∧ a.head = v then a.amount else 0) + colMass es v =
      (if a.head = v then a.amount else 0) + colMass es v
    congr 1
    by_cases h : a.head = v <;> simp [h]

-- Sketch: The represented weight is a sum of nonnegative selected amounts.
theorem pairMass_nonneg {es : List (Arc (Fin n))} (h : ∀ a ∈ es, 0 ≤ a.amount) (u v : Fin n) :
    0 ≤ pairMass es u v := by
  unfold pairMass mass
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact h a ha
  · exact le_rfl

-- Sketch: Symmetrization adds the nonnegative directed masses.
theorem symMass_nonneg {es : List (Arc (Fin n))} (h : ∀ a ∈ es, 0 ≤ a.amount) (u v : Fin n) :
    0 ≤ symMass es u v := add_nonneg (pairMass_nonneg h u v) (pairMass_nonneg h v u)

-- Sketch: Exchange the two terms of the transpose sum.
theorem symMass_symmetric (es : List (Arc (Fin n))) (u v : Fin n) : symMass es u v = symMass es v u := by
  simp [symMass, add_comm]

-- Sketch: The symmetric row sum is the directed row plus the directed column.
theorem symMass_degree (es : List (Arc (Fin n))) (u : Fin n) :
    ∑ v, symMass es u v = rowMass es u + colMass es u := by
  unfold symMass
  rw [sum_add_distrib, pairMass_row, pairMass_col]

end BlockFlow.Gen.Shortcut
