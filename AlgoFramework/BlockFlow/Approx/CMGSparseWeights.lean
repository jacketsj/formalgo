import BlockFlow.Gen.IncidenceScan
import BlockFlow.Approx.CMGContext

/-!
# One-pass weight preparation for cut-matching

The fixed game weights are the degrees on edges crossing the top
partition or the current vertex set. An edge scan adds its capacity
to each endpoint when the edge is selected and its endpoints differ.
Only vertices of A retain these degrees. This prepares the actual and
padded weight tables for the subsequent scalar and matching operations.
-/

namespace BlockFlow.Approx

open Finset BlockFlow.Gen

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- An edge contributes its capacity to the degree accumulator exactly when
selected and not a loop. -/
noncomputable def degreeScan (F : Fin m → Prop) [DecidablePred F] : Fin n → ℝ :=
  let w e := if F e ∧ G.tail e ≠ G.head e then c e else 0
  endpointScan G w w

-- Sketch: For each vertex, a selected nonloop contributes its capacity
-- exactly when that vertex equals either endpoint. Expand the scan and
-- compare the edgewise terms with the degree definition.
theorem degreeScan_eq (F : Fin m → Prop) [DecidablePred F] : degreeScan G c F = degIn G c F := by
  funext v
  unfold degreeScan degIn
  rw [endpointScan_eq, sum_filter]
  apply sum_congr rfl
  intro e _
  unfold endpointTerm
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
  · simp [ht, hh]
  · simp [ht, hh, Ne.symm]
  · simp [ht, hh]
  · simp [ht, hh]

/-- The cut-matching degree weights from the same edge scan and a vertex mask. -/
noncomputable def weightScan (P : Fin n → ℕ) (A : Finset (Fin n)) : Fin n → ℝ :=
  let d := degreeScan G c (fun e => CrossP G P e ∨ CrossS G A e)
  fun v => if v ∈ A then d v else 0

-- Sketch: The degree scan gives the selected-edge degrees and the mask is
-- precisely the outside-A zeroing in dW.
theorem weightScan_eq (P : Fin n → ℕ) (A : Finset (Fin n)) :
    weightScan G c P A = dW G c P A := by
  unfold weightScan dW
  rw [degreeScan_eq]

end BlockFlow.Approx
