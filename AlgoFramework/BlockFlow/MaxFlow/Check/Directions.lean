import BlockFlow.MaxFlow.Check.Residual
import BlockFlow.MaxFlow.Check.Spec
import Engine.Library.IndexReach.Correct

/-!
# Residual record layout

Index i is forward and m+i is backward. The comparison uses the
candidate list directly. No feasibility assumption is needed.
-/

namespace BlockFlow.MaxFlow.Check

open Engine.Library.IndexReach

variable (P : Input) (y : Nat × List Nat)

/-- Edge flow interpreted at the public graph shape. -/
def flow (e : Fin P.m) : Nat := y.2.getD e.val 0

/-- Residual array view at a public graph. -/
def net : Network := residual (graph P, y)

-- Sketch: Read the first record for e. A strictly positive capacity
-- gap enables the forward direction.
theorem forward (e : Fin P.m) :
    (net P y).tail e.val = (P.G.tail e).val ∧
    (net P y).dest e.val = (P.G.head e).val ∧
    ((net P y).use e.val = true ↔ flow P y e < P.cap e) := by
  simp only [net, residual, graph, List.length_ofFn, e.isLt, ↓reduceIte, record,
    original, read_ofFn, decide_eq_true_eq, flow, and_self]

-- Sketch: The offset of the second copy recovers the same original key.
theorem backward (e : Fin P.m) :
    (net P y).tail (P.m + e.val) = (P.G.head e).val ∧
    (net P y).dest (P.m + e.val) = (P.G.tail e).val ∧
    ((net P y).use (P.m + e.val) = true ↔ 0 < flow P y e) := by
  have he : ¬P.m + e.val < P.m := by omega
  simp only [net, residual, graph, List.length_ofFn, he, ↓reduceIte, record,
    original, Nat.add_sub_cancel_left, read_ofFn, decide_eq_true_eq, flow, and_self]


-- Sketch: The residual keys split into two contiguous intervals.
theorem record_cases {i : Nat} (hi : i < (net P y).m) :
    (∃ e : Fin P.m, i = e.val) ∨ (∃ e : Fin P.m, i = P.m + e.val) := by
  simp only [net, residual, graph, List.length_ofFn] at hi
  by_cases h : i < P.m
  · exact .inl ⟨⟨i, h⟩, rfl⟩
  · exact .inr ⟨⟨i - P.m, by omega⟩, by simp only; omega⟩

-- Sketch: Both endpoints of each direction come from public Fin labels.
theorem net_valid : (net P y).Valid := by
  constructor
  · exact P.s.isLt
  · intro i hi
    rcases record_cases P y hi with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [(forward P y e).1]
      exact (P.G.tail e).isLt
    · rw [(backward P y e).1]
      exact (P.G.head e).isLt
  · intro i hi
    rcases record_cases P y hi with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [(forward P y e).2.1]
      exact (P.G.head e).isLt
    · rw [(backward P y e).2.1]
      exact (P.G.tail e).isLt

end BlockFlow.MaxFlow.Check
