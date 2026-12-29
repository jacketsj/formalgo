import BlockFlow.MaxFlow.Locate.Proposal

/-!
# Public success from a conditional local improvement service

Tie both sides of the represented scalar method to the contracts of
the compiled normalization and return programs. For supported ticket
lists the verifier specification suffices. The overall risk uses the
original number of edges, even for isolated labels and zero capacities.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.MaxFlow.Check BlockFlow.Impl.Stage
open scoped ENNReal

variable {T : Type} (u : Solver ℝ T)
    (draw : ℕ → P.normalized.Setup →
      Cursor ℝ P.normalized.n P.normalized.redEdges P.normalized.redEdges → PMF T)

/-- Sufficient conditional improvement accuracy, on compact active states only. -/
def ReliableAt (a : ℕ) :=
  P.normalized.LocalGuarantee (u P.normalized) draw P.normalized_positive
    (P.normalized.improveRisk (a + 2))

-- Sketch: Spend the search and controller budgets at the compact
-- scale. That scale already dominates the original edge count plus one.
theorem compact_almost (a : ℕ) (hu : P.ReliableAt u draw a) :
    Almost ((P.publicTickets u draw).map (fun ts =>
        evalExact (P.normalized.locateM P.normalized.endpoints P.normalized.capacities
          (u P.normalized) ts))) P.normalized.Located
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  have h := P.normalized.locateM_almost _ _ _ _ P.normalized_positive
    P.normalized.endpoints_eq P.normalized.capacities_eq hu
  refine h.trans ((P.normalized.locateRisk_le P.normalized_positive a).trans ?_)
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) P.normalized_scale_lower a))

-- Sketch: Unpack the proposal's evaluation and use the verifier's
-- accepted-output theorem on the good search event.
theorem represented_almost (a : ℕ) (hu : P.ReliableAt u draw a)
    (r : Pack.Output) (hr : Pack.Valid (graph P) r)
    (out : List (List T) → Return.Output)
    (hv : ∀ ts ∈ (P.publicTickets u draw).support,
      Return.Valid (graph P, evalExact (proposeM u r.1 ts)) (out ts)) :
    Almost (Return.outputs P (P.publicTickets u draw) out)
      (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) := by
  refine P.recover_located _ _ out ?_ (P.compact_almost u draw a hu)
  intro ts ht
  specialize hv ts ht
  rw [P.proposeM_eq u r hr, evalExact_bind, evalExact_pure] at hv
  exact hv

end BlockFlow.MaxFlow.Input
