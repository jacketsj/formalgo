import BlockFlow.MaxFlow.Normalize
import BlockFlow.MaxFlow.Check.Spec

/-!
# Return a checked cut using only active vertex labels

D27. Check the answer on the compact graph before expanding the
labels. Map the source side back through the numbering and erase
flow on replacement loops. This preserves value and cut capacity
without any reachability computation on isolated vertices.
-/

namespace BlockFlow.MaxFlow.Input

open Finset

variable (P : Input)

/-- A cut given by the original labels of its active vertices. -/
noncomputable def liftSide (s : Finset (Fin P.normalized.n)) : Finset (Fin P.n) :=
  s.image fun i => (P.numbering.symm i).val

-- Sketch: The inverse numbering maps back to a prescribed active
-- label if and only if the packed index was its forward image.
theorem mem_liftSide (s : Finset (Fin P.normalized.n)) (v : Fin P.n)
    (hv : v ∈ P.activeVertices) :
    v ∈ P.liftSide s ↔ P.numbering ⟨v, hv⟩ ∈ s := by
  rw [liftSide, mem_image]
  constructor
  · rintro ⟨i, hi, he⟩
    have he' : P.numbering.symm i = ⟨v, hv⟩ := Subtype.ext he
    rw [← he', Equiv.apply_symm_apply]
    exact hi
  · intro h
    exact ⟨_, h, by simp⟩

-- Sketch: Replaced edges are loops with zero cut contribution.
-- All other directed capacities are unchanged.
theorem positive_cutCapacity (s : Finset (Fin P.n)) :
    P.positive.cutCapacity s = P.cutCapacity s := by
  refine sum_congr rfl fun e _ => ?_
  by_cases hz : P.cap e = 0
  · simp [positive, hz]
  · have he : 1 ≤ P.cap e := Nat.one_le_iff_ne_zero.mpr hz
    simp only [positive, if_neg hz, max_eq_right he]
    rfl

-- Sketch: The active-set membership lemma applies at both endpoints.
theorem lift_capacity (s : Finset (Fin P.normalized.n)) :
    P.cutCapacity (P.liftSide s) = P.normalized.cutCapacity s := by
  change _ = (P.packed P.numbering).positive.cutCapacity s
  rw [positive_cutCapacity]
  unfold cutCapacity
  refine sum_congr rfl fun i _ => ?_
  simp only [mem_liftSide P s _ (P.tail_active i), mem_liftSide P s _ (P.head_active i)]
  rfl

/-- Expand a pair without changing the edge indexing. -/
noncomputable def liftPair (o : P.normalized.MaxFlowResult) : P.MaxFlowResult :=
  ⟨o.value, P.eraseLoops o.flow, P.liftSide o.cut⟩

-- Sketch: Transfer feasibility and value through packing and zero-edge
-- removal. Map both terminals back and reapply the certificate theorem.
theorem liftPair_solved {o : P.normalized.MaxFlowResult}
    (h : P.normalized.MaxFlowSolved o) : P.MaxFlowSolved (P.liftPair o) := by
  have hflow : P.normalized.FlowSolved ⟨o.value, o.flow⟩ := ⟨h.1, h.2.1⟩
  have hr := P.recover_solved hflow
  apply (Check.certified_iff P _).mp
  refine ⟨hr.1.1, ?_, hr.2.1, ?_⟩
  · change P.s ∈ P.liftSide o.cut ∧ P.t ∉ P.liftSide o.cut
    rw [mem_liftSide P o.cut _ P.source_active, mem_liftSide P o.cut _ P.sink_active]
    exact h.2.2.1.1
  · exact (P.lift_capacity o.cut).trans h.2.2.2

end BlockFlow.MaxFlow.Input
