import BlockFlow.MaxFlow.ResidualAugment
import BlockFlow.MaxFlow.CutBalance

/-!
# L7: extract a minimum cut from a maximum integral flow

The source side is the set of residual-reachable vertices.
The sink is excluded by the unit augmentation argument.
An outgoing edge of this set must be saturated and an incoming
edge must have zero flow, since otherwise residual reachability
would cross the set. The cut's capacity equals the maximum flow
value, so the cut is minimum.
-/

namespace BlockFlow.MaxFlow.Input

open Finset

variable (P : Input)

/-- Source side obtained by residual graph reachability. -/
noncomputable def residualCut (f : Fin P.m → ℕ) : Finset (Fin P.n) := by
  classical
  exact univ.filter (fun v => Relation.ReflTransGen (P.ResidualAdj f) P.s v)

/-- Membership in the residual cut is reachability from the source. -/
-- Sketch: Expand the finite set comprehension.
theorem mem_residualCut {f : Fin P.m → ℕ} {v : Fin P.n} :
    v ∈ P.residualCut f ↔ Relation.ReflTransGen (P.ResidualAdj f) P.s v := by
  classical
  simp [residualCut]

/-- A maximum flow's residual reachable set separates the terminals. -/
-- Sketch: The source reaches itself, while residual augmentation
-- excludes a path to the sink.
theorem residualCut_isCut {f : Fin P.m → ℕ} (hf : P.IsMaxFlow f) :
    P.IsCut (P.residualCut f) := by
  constructor
  · exact P.mem_residualCut.mpr Relation.ReflTransGen.refl
  · intro ht
    exact P.not_residual_reach_of_max hf (P.mem_residualCut.mp ht)

/-- Every outgoing edge of the residual reachable set is saturated. -/
-- Sketch: An unsaturated outgoing edge is a forward residual arc,
-- making its head reachable and contradicting the outgoing condition.
theorem residualCut_saturated {f : Fin P.m → ℕ} (hf : P.IsFlow f)
    (e : Fin P.m) (ht : P.G.tail e ∈ P.residualCut f) (hh : P.G.head e ∉ P.residualCut f) :
    f e = P.cap e := by
  by_contra hn
  have hlt : f e < P.cap e := lt_of_le_of_ne (hf.1 e) hn
  have hadj : P.ResidualAdj f (P.G.tail e) (P.G.head e) :=
    ⟨e, Or.inl ⟨rfl, rfl, hlt⟩⟩
  exact hh (P.mem_residualCut.mpr ((P.mem_residualCut.mp ht).tail hadj))

/-- Every incoming edge of the residual reachable set has zero flow. -/
-- Sketch: Positive incoming flow supplies a backward residual arc,
-- making the edge's tail reachable.
theorem residualCut_incoming_zero {f : Fin P.m → ℕ}
    (e : Fin P.m) (hh : P.G.head e ∈ P.residualCut f) (ht : P.G.tail e ∉ P.residualCut f) :
    f e = 0 := by
  by_contra hn
  have hpos : 0 < f e := Nat.pos_of_ne_zero hn
  have hadj : P.ResidualAdj f (P.G.head e) (P.G.tail e) :=
    ⟨e, Or.inr ⟨rfl, rfl, hpos⟩⟩
  exact ht (P.mem_residualCut.mpr ((P.mem_residualCut.mp hh).tail hadj))

/-- The residual cut of a maximum flow has the same capacity as its flow value. -/
-- Sketch: Apply the cut balance equality with the two residual
-- edge conditions.
theorem residualCut_value {f : Fin P.m → ℕ} (hf : P.IsMaxFlow f) :
    P.value f = P.cutCapacity (P.residualCut f) :=
  P.value_eq_cutCapacity hf.1 (P.residualCut_isCut hf)
    (P.residualCut_saturated hf.1) P.residualCut_incoming_zero

/-- The reachable set is a minimum directed source/sink cut. -/
-- Sketch: Every other cut bounds the same flow value from above.
theorem residualCut_minCut {f : Fin P.m → ℕ} (hf : P.IsMaxFlow f) :
    P.IsMinCut (P.residualCut f) := by
  refine ⟨P.residualCut_isCut hf, fun T hT => ?_⟩
  have hh := P.value_le_cutCapacity hf.1 hT
  rw [P.residualCut_value hf] at hh
  exact_mod_cast hh

end BlockFlow.MaxFlow.Input
