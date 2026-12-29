import BlockFlow.Ipm.Driver.RuntimeTrim
import BlockFlow.Ipm.Driver.ExecuteLaw

/-!
# Linking a prepared ticket to the parameterized call

After the public-depth trim, a ticket only supplies external cut
rows, numerical settings and the trial draws. The numerical run
constructs its own system and point. Its law can thus be proved for
any ordering of the supplied row entries.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime

variable {s : IpmState I} {ht : 0 ≤ s.st.tau}
    (c : LinearCallInput s d.w d.L d.ε ht)
    (rows : Vector (List (Fin (I.n + I.m))) c.cuts.length)

/-- Erase the mathematical assumptions, state and system from the ticket. -/
noncomputable def payload (gs : List c.plan.Trial) : Ticket ℝ :=
  ⟨I.n + I.m, c.cuts.length, rows, c.params.alpha, c.params.h, c.params.mu,
    c.plan.η, c.plan.B', c.plan.Bcut, c.plan.D, c.plan.nUp, c.plan.nDown, c.plan.nBis,
    c.plan.K, gs⟩

-- Sketch: Remove the system from sparseRefine. Its input is exactly
-- the indexed static data and the freshly trimmed frame.
theorem dispatch_eq (gs : List c.plan.Trial) :
    dispatch d.context (view (trimState s c.lam)) (d.payload c rows gs) =
      c.execute d.singleton rows gs := by
  rw [LinearCallInput.execute, refine_eq, dispatch, dif_pos (by rfl)]
  rfl

-- Sketch: The actual trim is independent of the numerical ticket.
-- Substitute its exact output before applying the dispatch identity.
theorem improve_eq (hc : c.lam = d.multipliers s) (gs : List c.plan.Trial) :
    evalExact (improve d.context (view s) d.depth (some (d.payload c rows gs))) =
    evalExact (c.execute d.singleton rows gs) := by
  rw [improve, evalExact_bind]
  change evalExact (adjust d.context (view s) (d.multipliers s) >>= _) = _
  rw [← hc, evalExact_bind, d.adjust_eq]
  exact congrArg evalExact (d.dispatch_eq c rows gs)

/-- Distribution of represented tickets conditional on a prepared call. -/
noncomputable def payloads (retries : ℕ) : PMF (Option (Ticket ℝ)) :=
  (c.plan.tape retries).map fun gs => some (d.payload c rows gs)

-- Sketch: Substitute the pathwise evaluation under the trial distribution.
-- The conditional guarantee is unchanged by numerical representation.
theorem payloads_almost {p : Phase} {r : ℕ}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s)
    (hc : c.lam = d.multipliers s) (hr : Layout.Rows c.cuts rows) (retries : ℕ) :
    Almost (d.payloads c rows retries) (fun t =>
      d.Improved s (evalExact (improve d.context (view s) d.depth t)))
      (ENNReal.ofReal ((1 / 4 : ℝ) ^ retries)) := by
  apply Almost.map
  have he := execute_almost d.curvature d.connected d.edges d.eps_pos d.eps_le d.w d.linear
    d.facts hs c d.singleton rows hr retries
  rw [Almost, PMF.toOuterMeasure_map_apply] at he
  simp only [d.improve_eq c rows hc]
  exact he

end BlockFlow.Ipm.Driver.LinearProblem
