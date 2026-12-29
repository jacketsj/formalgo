import BlockFlow.Ipm.Driver.Restore
import BlockFlow.Ipm.Driver.MarkedTickets
import BlockFlow.Ipm.Driver.HierarchyDriver

/-!
# A conditional ticket law on numerical cursors

Use the actual trim and a fresh hierarchy at every live cursor.
The out-of-domain branch makes the probability kernel total. The
controller ignores the ticket at a stage boundary.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime

variable (sz : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ)

/-- Conditional service on a reconstructed active state. -/
noncomputable def ticketAt (p : Phase) (r : ℕ) (s : IpmState I) : PMF (Option (Ticket ℝ)) := by
  classical
  exact if hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s then
    d.markedTickets (hierarchyOracle d.data.two_le sz a) (chosenRetries d.R a) hs
  else PMF.pure none

/-- Only draw a numerical ticket at a refinement. -/
noncomputable def ticketLaw (c : Cursor ℝ I.n I.m I.J) : PMF (Option (Ticket ℝ)) :=
  match c.left with
  | 0 => PMF.pure none
  | r + 1 => d.ticketAt sz a c.phase r (d.restore c)

-- Sketch: Each live cursor recovers the very same state. Use the
-- oracle and attempt guarantees at that state, with the common risk.
theorem ticketLaw_almost {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    Almost (d.ticketLaw sz a ⟨p, r + 1, view s⟩)
      (fun u => d.Improved s (evalExact (improve d.context (view s) d.depth u)))
      (cutRisk d.R a + ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries d.R a)) := by
  simp only [ticketLaw, d.restore_view hs]
  rw [ticketAt, dif_pos hs]
  exact d.marked_almost _ _ hs

end BlockFlow.Ipm.Driver.LinearProblem
