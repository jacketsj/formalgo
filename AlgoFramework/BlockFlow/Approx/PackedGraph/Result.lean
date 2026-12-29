import BlockFlow.Approx.PackedGraph.Lift
import BlockFlow.Approx.CMGSparseProcess

/-!
# Compact cut-matching output law on an original parent

The compact game preserves the deterministic sparse-cut, volume and
D19 boundary guarantees. Its balanced or mixing alternative lifts to
the original parent with the same constants. Its vertex count and
parent volume satisfy the global round budget, so the same failure
probability applies to the lifted sparse-game output.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx Engine Finset

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {C : CMGContext G c} (p : IncidentPack G C.A k l)

-- Sketch: Induced boundary and parent-volume preservation transfer the
-- cut inequalities directly. Lift the local D19 certificate by its
-- original source subset and same routing parameters.
theorem lift_deterministic {U : Finset (Fin k)} (h : CMGDeterministic p.context U) :
    CMGDeterministic C (p.liftSet U) := by
  have hsub : U ⊆ p.localA := h.subset
  have hs := h.sparse
  have hv := h.volume_le
  change p.graph.boundary (indCap p.graph (p.cap c) p.localA) U ≤
    C.φ * p.context.volume U + C.φ / (6 * (C.T : ℝ)) * p.context.volume p.localA at hs
  change p.context.volume U ≤ 2 / 3 * p.context.volume p.localA at hv
  rw [p.boundary_eq c U, p.context_volume U hsub, p.context_total] at hs
  rw [p.context_volume U hsub, p.context_total] at hv
  exact ⟨p.liftSet_subset U, hs, hv, lift_boundaryCert c p h.cert⟩

-- Sketch: Local balance is the same volume test; otherwise lift the
-- mixing of the remaining compact weight by the demand correspondence.
theorem lift_success {U : Finset (Fin k)} (hsub : U ⊆ p.localA)
    (h : CMGSuccess p.context U) : CMGSuccess C (p.liftSet U) := by
  rcases h with hbal | hmix
  · exact Or.inl ((p.context_balanced U hsub).mp hbal)
  · apply Or.inr
    have hl := p.lift_mixes c (d := fun w => if w ∈ p.localA \ U then p.context.weight w else 0)
      (fun w => by split_ifs; exact p.context.weight_nonneg w; exact le_rfl) hmix
    rw [p.expand_remaining U] at hl
    exact hl

-- Sketch: Both halves of the successful compact game contract lift.
theorem lift_result {U : Finset (Fin k)} (h : CMGResult p.context U) :
    CMGResult C (p.liftSet U) :=
  ⟨p.lift_deterministic h.1, p.lift_success h.1.subset h.2⟩

/-- Run the sparse game on the compact incident graph and lift its output. -/
noncomputable def packedResultLaw (oracle : CMGFairOracle p.context) : PMF (Finset (Fin n)) :=
  (cmgSparseResultLaw p.context (CMGPrepared.make p.context) oracle).map p.liftSet

-- Sketch: The compact game respects the original budget and has its own
-- sign-vector tape. Map its successful result through the proved transfer.
theorem packedResultLaw_almost (oracle : CMGFairOracle p.context) {δ : ℝ}
    (hδ : 0 < δ) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    Almost (p.packedResultLaw oracle) (CMGResult C) (ENNReal.ofReal δ) := by
  unfold packedResultLaw
  apply Almost.map
  refine (cmgSparseResultLaw_almost p.context (CMGPrepared.make p.context) oracle hδ
    (p.context_budget hδ hT)).monoOn ?_
  intro U _ h
  exact p.lift_result h

end BlockFlow.Gen.IncidentPack
