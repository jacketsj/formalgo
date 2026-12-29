import BlockFlow.Impl.Runtime.Capped
import BlockFlow.Ipm.Driver.TicketLaw
import BlockFlow.Ipm.Driver.FrameWork

/-!
# The scalar guard preserves the conditional numerical law

Only dispatch is guarded. For any successful oracle draw the
sparse-family certificate covers every trial tape in the support,
including tapes on which the final proposal fails verification.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime BlockFlow.Gen

variable {p : Phase} {r : ℕ} {s : IpmState I} {hCost budget : ℕ}

-- Sketch: After trimming, dispatch is the indexed solve on the
-- represented system. Its exact path fits the dispatch allowance.
theorem limited_payload {ht : 0 ≤ s.st.tau} (c : LinearCallInput s d.w d.L d.ε ht)
    (rows : Vector (List (Fin (I.n + I.m))) c.cuts.length)
    (hc : c.lam = d.multipliers s) (hr : Layout.Rows c.cuts rows) (t : ℕ)
    (hb : c.refineCost t hCost ≤ budget)
    {gs : List c.plan.Trial} (hgs : gs ∈ (c.plan.tape t).support) :
    evalExact (limited d.context (view s) hCost budget d.depth (some (d.payload c rows gs))) =
    evalExact (c.execute d.singleton rows gs) := by
  rw [limited, evalExact_bind]
  change evalExact (adjust d.context (view s) (d.multipliers s) >>= _) = _
  rw [← hc, evalExact_bind, d.adjust_eq]
  change evalExact (Method.budgeted _ _ _ (dispatch _ _ _)) = _
  rw [d.dispatch_eq c rows gs]
  exact evalExact_budgeted_eq _ _ _ _ ((c.execute_within d.singleton rows hr t hCost hgs).mono hb)

-- Sketch: Condition on the bounded hierarchy call and apply the
-- public allowance to the family it returned. On the good branch
-- the guarded and unguarded solves agree on the trial support.
theorem limited_almost (sz : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ)
    (hb : d.refinementAllowance a hCost ≤ (budget : ℝ))
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    Almost (d.ticketLaw sz a ⟨p, r + 1, view s⟩)
      (fun u => d.Improved s (evalExact (limited d.context (view s) hCost budget d.depth u)))
      (cutRisk d.R a + ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries d.R a)) := by
  simp only [ticketLaw, d.restore_view hs]
  rw [ticketAt, dif_pos hs]
  let h := d.multipliers_ok hs
  let oracle := hierarchyOracle d.data.two_le sz a
  unfold markedTickets
  refine (oracle.almost _ (d.inRange hs h)).bind ?_
  rintro (_ | reply) _ hgood
  · exact False.elim (hgood rfl)
  · let c := prepareLinearCall d.curvature d.edges d.eps_pos d.eps_le d.w d.linear
      d.singleton hs h reply.val oracle.quality_nonneg reply.property
    have hf := d.prepared_refinement_le sz a hCost hs h reply.val reply.property
    have ht : c.refineCost (chosenRetries d.R a) hCost ≤ budget := by
      apply Nat.cast_le (α := ℝ) |>.mp
      exact le_trans (le_add_of_nonneg_left (by positivity)) (le_trans hf hb)
    refine (d.payloads_almost c (enumerate c.cuts) hs rfl (enumerate_rows _) _).monoOn ?_
    intro u hu himp
    rw [payloads, PMF.support_map] at hu
    obtain ⟨gs, hgs, rfl⟩ := hu
    rw [d.improve_eq c _ rfl] at himp
    rw [d.limited_payload c _ rfl (enumerate_rows _) _ ht hgs]
    exact himp

end BlockFlow.Ipm.Driver.LinearProblem
