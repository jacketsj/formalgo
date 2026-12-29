import BlockFlow.MaxFlow.Check.Vertex
import BlockFlow.MaxFlow.Check.Plan

/-!
# Exact certificate verification in linear work

D27. The postcondition includes both directions and rejects
malformed certificate lengths. A failed internal computation can
therefore produce an arbitrary candidate without compromising
soundness. Completeness is available for every optimal pair.
-/

namespace BlockFlow.MaxFlow.Check

variable (P : Input) (y : Candidate)

-- Sketch: The terminal membership conditions are exactly the two
-- mark checks. Capacity of this cut is the scan's third component.
theorem terminals_iff :
    y.2.2.getD P.s.val 0 ≠ 0 ∧ y.2.2.getD P.t.val 0 = 0 ↔
      P.IsCut (decode P y).cut := by
  rw [Input.IsCut, mem_side, mem_side, not_ne_iff]

-- Sketch: Expose the final comparisons. Neither length check depends
-- on a table read, and both are required even when all numbers are zero.
theorem comparisons :
    check (graph P, y) = 1 ↔
      Sized P y ∧ (y.2.2.getD P.s.val 0 ≠ 0 ∧ y.2.2.getD P.t.val 0 = 0) ∧
      (scan (graph P, y)).2.2.2 = 0 ∧
      violations (graph P, y) (scan (graph P, y)) = 0 ∧
      (scan (graph P, y)).1.getD P.t.val 0 =
        (scan (graph P, y)).2.1.getD P.t.val 0 + y.1 ∧
      (scan (graph P, y)).2.2.1 = y.1 := by
  have hg : (graph P).2.2.2.length = P.m := by simp [graph]
  have hit (b : Prop) [Decidable b] : (if b then (1 : ℕ) else 0) = 1 ↔ b := by
    split <;> simp_all
  simp only [check, finish, hit, hg, Sized, and_assoc]
  rfl

-- Sketch: Discharge the length tests first. For correctly sized lists
-- identify each comparison by the edge and vertex scan invariants,
-- then invoke the max-flow/min-cut certificate theorem.
theorem check_iff :
    check (graph P, y) = 1 ↔ Sized P y ∧ P.MaxFlowSolved (decode P y) := by
  rw [comparisons, terminals_iff, ← certified_iff]
  refine and_congr_right fun h => ?_
  rw [scan_caps P y h, violations_iff P y h, sink_iff P y h, scan_cut P y h]
  unfold Certified Input.IsFlow
  change _ ↔ (_ ∧ _) ∧ _ ∧ _ ∧ _ = y.1
  tauto

-- Sketch: Canonical encoding has the prescribed lengths and decodes
-- to the same candidate. No uniqueness of optimal answers is used.
theorem check_encode (o : P.MaxFlowResult) :
    check (graph P, encode P o) = 1 ↔ P.MaxFlowSolved o := by
  rw [check_iff, decode_encode, and_iff_right (sized_encode P o)]

-- Sketch: The execution plan returns the computed bit. For every
-- public graph matching the request, apply the independent checker theorem.
theorem correct (x : Request) : Valid x (check x) := by
  obtain ⟨g, y⟩ := x
  refine ⟨rfl, ?_⟩
  intro G he
  change g = graph G at he
  subst g
  exact check_iff G y

-- Sketch: The work theorem counts both tables and both scans.
theorem solves : plan.kernel.Solves Valid work :=
  (plan.solves correct).bound (fun x => (plan_cost x).le)

end BlockFlow.MaxFlow.Check
