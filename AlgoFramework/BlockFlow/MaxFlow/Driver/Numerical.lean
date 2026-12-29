import BlockFlow.MaxFlow.Driver.Runtime

/-!
# Numerical improvement reliability at every threshold

The numerical controller reads explicit prepared tickets. The
conditional law here uses the bounded hierarchy model to supply
them. Its schedule cap and probability parameters depend on the
problem scale and target exponent, not the hidden trajectory.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime
open scoped ENNReal

/-- Model distribution of the prepared inputs to the actual method.
An out-of-range threshold is never needed on a successful path. -/
noncomputable def numericalDraw (hcap : ∀ e, 0 < P.cap e) (a F : ℕ) (_ : P.Setup)
    (c : Cursor ℝ P.n P.redEdges P.redEdges) : PMF (Option (Ticket ℝ)) :=
  if hF : F ≤ P.capSum then
    (P.thresholdProblem F hF hcap).ticketLaw (P.reduced_graphSize_le F hF hcap) a c
  else PMF.pure none

-- Sketch: At a legal threshold use the exact static preparation
-- identity. Every active cursor satisfies the ticket-law hypotheses.
theorem numerical_local (hcap : ∀ e, 0 < P.cap e) (a : ℕ) :
    P.LocalGuarantee (numerical P) (P.numericalDraw hcap a) hcap (P.improveRisk a) := by
  intro F hF b hb p r s hs
  have h := (P.thresholdProblem F hF hcap).ticketLaw_almost
    (P.reduced_graphSize_le F hF hcap) a hs
  simp only [numericalDraw, dif_pos hF, numerical]
  refine h.monoOn ?_
  intro t _ ht
  erw [P.runtime_eval F hF hcap b hb p r (view s) t]
  exact ht

/-- Numerical inputs for the whole search on the normalized instance. -/
noncomputable def numericalTickets (a : ℕ) :=
  P.publicTickets numerical (P.normalized.numericalDraw P.normalized_positive (a + 2))

-- Sketch: Specialize the represented search theorem. The only remaining
-- program relations here are those of the compiled packing and recovery.
theorem numerical_almost (a : ℕ) (r : Pack.Output) (hr : Pack.Valid (Check.graph P) r)
    (out : List (List (Option (Ticket ℝ))) → Return.Output)
    (hv : ∀ ts ∈ (P.numericalTickets a).support,
      Return.Valid (Check.graph P, evalExact (proposeM numerical r.1 ts)) (out ts)) :
    Almost (Return.outputs P (P.numericalTickets a) out)
      (fun o => ∃ sol, o = some sol ∧ P.MaxFlowSolved sol)
      (ENNReal.ofReal (1 / ((P.m : ℝ) + 1) ^ a)) :=
  P.represented_almost numerical _ a
    (P.normalized.numerical_local P.normalized_positive (a + 2)) r hr out hv

end BlockFlow.MaxFlow.Input
