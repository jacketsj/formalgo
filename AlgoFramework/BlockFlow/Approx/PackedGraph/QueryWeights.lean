import BlockFlow.Approx.PackedGraph.AuxPack
import BlockFlow.Approx.PackedGraph.Context
import BlockFlow.Approx.Repair.Setting

/-!
# Terminal weights for the packed game and repair

Round capacities computed on the compact context equal the packed
original capacities with lifted active sets. Repair weights have the same
property, since the outer-boundary degree and weighted degree agree.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx Finset

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {C : CMGContext G c} (p : IncidentPack G C.A k l)

-- Sketch: Packed membership in the remaining positive-weight set agrees
-- with original membership by the degree and parent membership identities.
theorem active_lift (R : Finset (Fin k)) :
    p.liftSet (p.context.active R) = C.active (p.liftSet R) := by
  ext v
  rw [C.mem_active]
  by_cases hv : v ∈ C.A
  · have hp := (p.inside v).mp hv
    simp [liftSet, hv, p.context.mem_active, show p.context.A = p.localA from rfl, hp, p.context_weight v hv]
  · simp [liftSet, hv]

-- Sketch: Each compact supported vertex is the pack of an original
-- parent vertex. At that vertex left/right membership agrees and the
-- degree is preserved. Outside the parent both weights are zero.
theorem restrict_roundSource (Ap Ar : Finset (Fin k)) :
    p.restrict (fun v =>
      (if v ∈ p.liftSet Ap \ p.liftSet Ar then C.φ * C.weight v else 0) +
      C.ε * C.φ * C.weight v) =
    (fun w => (if w ∈ Ap \ Ar then C.φ * p.context.weight w else 0) +
      C.ε * C.φ * p.context.weight w) := by
  funext w
  by_cases hw : w ∈ p.localA
  · obtain ⟨v, hv, rfl⟩ := p.covers w hw
    rw [p.restrict_pack _ v hv, p.context_weight v hv]
    simp [liftSet, hv]
  · have hz := p.context.weight_outside hw
    simp [restrict, hw, hz]

-- Sketch: The same membership and degree agreement holds for the right
-- sink term, with zero weights on the exterior.
theorem restrict_roundSink (Ar : Finset (Fin k)) :
    p.restrict (fun v => if v ∈ p.liftSet Ar then 12 * C.φ * C.weight v else 0) =
      (fun w => if w ∈ Ar then 12 * C.φ * p.context.weight w else 0) := by
  funext w
  by_cases hw : w ∈ p.localA
  · obtain ⟨v, hv, rfl⟩ := p.covers w hw
    rw [p.restrict_pack _ v hv, p.context_weight v hv]
    simp [liftSet, hv]
  · have hz := p.context.weight_outside hw
    simp [restrict, hw, hz]

-- Sketch: On a supported vertex, remaining-set membership and the
-- capacity of induced edges into the removed cut are identical.
theorem repair_outer_eq (R : Finset (Fin k)) (v : Fin n) (hv : v ∈ C.A) :
    Repair.outer p.graph (p.cap c) p.localA R (p.pack v) =
      Repair.outer G c C.A (p.liftSet R) v := by
  simp [Repair.outer, ← p.inside, liftSet, hv, p.capTo_eq c R v hv]

-- Sketch: Use preserved outer and weighted degrees on parent vertices.
-- The exterior source weight vanishes, just as its restriction does.
theorem restrict_repairSource (R : Finset (Fin k)) :
    p.restrict (Repair.source G c C.Ptop C.A (p.liftSet R) C.ε C.φ) =
      Repair.source p.graph (p.cap c) p.context.Ptop p.context.A R p.context.ε p.context.φ := by
  funext w
  by_cases hw : w ∈ p.localA
  · obtain ⟨v, hv, rfl⟩ := p.covers w hw
    rw [p.restrict_pack _ v hv]
    change Repair.outer G c C.A (p.liftSet R) v + C.ε * C.φ * C.weight v =
      Repair.outer p.graph (p.cap c) p.localA R (p.pack v) + C.ε * C.φ * p.context.weight (p.pack v)
    rw [p.repair_outer_eq R v hv, p.context_weight v hv]
  · have hz := p.context.weight_outside hw
    change p.restrict _ w =
      Repair.outer p.graph (p.cap c) p.localA R w + C.ε * C.φ * p.context.weight w
    simp [restrict, hw, Repair.outer, hz]

-- Sketch: The repair sink is supported on remaining vertices; the
-- same right-side membership and degree argument applies.
theorem restrict_repairSink (R : Finset (Fin k)) :
    p.restrict (Repair.sink G c C.Ptop C.A (p.liftSet R) C.φ) =
      Repair.sink p.graph (p.cap c) p.context.Ptop p.context.A R p.context.φ := by
  funext w
  by_cases hw : w ∈ p.localA
  · obtain ⟨v, hv, rfl⟩ := p.covers w hw
    rw [p.restrict_pack _ v hv]
    change (if v ∈ C.A \ p.liftSet R then 12 * C.φ * C.weight v else 0) =
      (if p.pack v ∈ p.localA \ R then 12 * C.φ * p.context.weight (p.pack v) else 0)
    rw [p.context_weight v hv]
    simp [← p.inside, liftSet, hv]
  · simp [restrict, hw, Repair.sink, show p.context.A = p.localA from rfl]

end BlockFlow.Gen.IncidentPack
