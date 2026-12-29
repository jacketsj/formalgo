import BlockFlow.Approx.CMGSparseProjectionReplay
import Engine.Captured
import Engine.IterationPlan

/-!
# Counted sparse projection replay

The source plan uses one vector initialization/copy scan and the record
scan for each prior matching. The history traversal calls this plan at
each matching index through Engine's call-range combinator. These costs count
structural fold steps. The coefficient 24 is slack in the step
bound. D12 scalar fees require an opaque implementation. A machine
bound must also realize the vector writes and history reads, including
the length and indexed access to the history.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Engine

variable {n : ℕ}

/-- Write one coordinate of a target vector into a separate buffer. -/
def projectionCopyStep (z acc : Fin n → ℝ) (v : Fin n) : Fin n → ℝ :=
  Function.update acc v (z v)

-- Sketch: Each write replaces exactly one coordinate with its target value.
-- Thus a coordinate written at least once has its copied value and every other
-- coordinate retains the initial accumulator.
theorem projectionCopy_formula (z acc : Fin n → ℝ) (vs : List (Fin n)) (v : Fin n) :
    vs.foldl (projectionCopyStep z) acc v = if v ∈ vs then z v else acc v := by
  induction vs generalizing acc with
  | nil => simp
  | cons u vs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hm : v ∈ vs
    · simp [hm]
    · by_cases he : v = u
      · simp [he, projectionCopyStep]
      · simp [hm, he, projectionCopyStep, Function.update_of_ne]

-- Sketch: A coordinate appearing in the copied index list has its target value.
theorem projectionCopy_scan (z acc : Fin n → ℝ) (vs : List (Fin n)) (v : Fin n) (hv : v ∈ vs) :
    vs.foldl (projectionCopyStep z) acc v = z v := by
  rw [projectionCopy_formula, if_pos hv]

/-- A vector-copy plan, with one indexed write per coordinate and a bound
including allocation/initialization of the fresh zero buffer. -/
noncomputable def projectionCopyPlan : Algorithm (fun z : Fin n → ℝ => z) :=
  let scan := ((Algorithm.foldWith projectionCopyStep).prepare
    (fun z : Fin n → ℝ => (List.finRange n, z, fun _ => 0))).congr (fun z => by
      funext v
      exact projectionCopy_scan z (fun _ => 0) _ v (by simp))
  scan.bound (fun _ => 2 * n + 3) (fun _ => by
    change 1 + (List.finRange n).length + 1 + 1 ≤ 2 * n + 3
    simp; omega)

/-- A plan for one matching scan. The old vector is kept read-only, and the
new accumulator is initialized by the explicit copy plan. -/
noncomputable def projectionUpdatePlan (d : Fin n → ℝ) :
    Algorithm (fun x : List (Arc (Fin n)) × (Fin n → ℝ) => sparseProjectionUpdate d x.2 x.1) :=
  let prep := (((projectionCopyPlan (n := n)).first (List (Arc (Fin n)) × (Fin n → ℝ))).prepare
    (fun x : List (Arc (Fin n)) × (Fin n → ℝ) => (x.2, x))).map
      (fun y => (y.2.1, y.2.2, y.1))
  let scan := prep.thenDo (Algorithm.foldWith (projectionRecordStep d))
  scan.bound (fun x => 2 * n + 24 * x.1.length + 7) (fun x => by
    change 1 + (2 * n + 3) + 1 + (x.1.length + 1 + 1) ≤ _
    omega)

/-- The record list at one history position; the fallback is never used by the
bounded range loop. Index lookup is the read-only history accessor. -/
def projectionHistoryAt (history : List (List (Arc (Fin n)))) (i : ℕ) : List (Arc (Fin n)) :=
  (history[i]?).getD []

-- Sketch: Enumerating the history's valid indices recovers exactly the list
-- of its matching records, so the indexed fold is the ordinary replay fold.
theorem projectionReplay_range (d : Fin n → ℝ) (history : List (List (Arc (Fin n))))
    (z : Fin n → ℝ) :
    (List.range history.length).foldl (fun acc i => sparseProjectionUpdate d acc (projectionHistoryAt history i)) z =
      projectionReplayFrom d history z := by
  have hmap : (List.range history.length).map (projectionHistoryAt history) = history := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [projectionHistoryAt, List.getElem?_eq_getElem hj]
  rw [← List.foldl_map, hmap]
  rfl

/-- Replay plan using the separately counted matching-update plan at every
history index. No matching-list scan is hidden in an outer unit action. -/
noncomputable def projectionReplayPlan (d : Fin n → ℝ) :
    Algorithm (fun x : List (List (Arc (Fin n))) × (Fin n → ℝ) => projectionReplayFrom d x.1 x.2) :=
  let step := fun hist z i => sparseProjectionUpdate d z (projectionHistoryAt hist i)
  let inner := (projectionUpdatePlan d).prepare
    (fun x : List (List (Arc (Fin n))) × (Fin n → ℝ) × ℕ => (projectionHistoryAt x.1 x.2.2, x.2.1))
  let fee := fun hist i => 2 * n + 24 * (projectionHistoryAt hist i).length + 8
  let full := Algorithm.rangeCallsBounded List.length step inner fee (fun _ => by
    change 1 + _ ≤ _
    simp [projectionUpdatePlan, Algorithm.bound, fee]
    omega)
  (full.map Prod.snd).congr (fun x => projectionReplay_range d x.1 x.2)

-- Sketch: Every visited index is valid and its record length is bounded by M.
-- Sum the per-call fee including the explicit range-loop overhead. The charged
-- work is linear in both the history length and per-matching representation size.
theorem projectionReplayPlan_cost (d z : Fin n → ℝ) (history : List (List (Arc (Fin n)))) {M : ℕ}
    (hM : ∀ es ∈ history, es.length ≤ M) :
    (projectionReplayPlan d).cost (history, z) ≤ history.length * (2 * n + 24 * M + 11) + 4 := by
  change ((List.range history.length).map (fun i => 2 * n + 24 *
    (projectionHistoryAt history i).length + 8 + 3)).sum + 3 + 1 ≤ _
  have hs : ((List.range history.length).map (fun i => 2 * n + 24 *
      (projectionHistoryAt history i).length + 8 + 3)).sum ≤
      ((List.range history.length).map (fun _ => 2 * n + 24 * M + 11)).sum := by
    apply List.sum_le_sum
    intro i hi
    have hlt : i < history.length := List.mem_range.mp hi
    have he : projectionHistoryAt history i ∈ history := by
      simp [projectionHistoryAt, List.getElem?_eq_getElem hlt]
    have h := hM _ he
    omega
  have hconst : ((List.range history.length).map (fun _ => 2 * n + 24 * M + 11)).sum =
      history.length * (2 * n + 24 * M + 11) := by simp [List.sum_replicate, mul_comm]
  omega

end BlockFlow.Approx
