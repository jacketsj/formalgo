import BlockFlow.Ipm.Driver.RawPayloads

/-!
# Conditional ticket law without a hierarchy certificate test

Read the two edge arrays after the represented trim. A range guard
makes the hierarchy sampler total outside its input domain. At every
live refinement this guard succeeds. Both good and bad cut families
go directly to the numerical payload sampler.
-/

namespace BlockFlow.Ipm.Driver.LinearProblem

open Engine BlockFlow.Spec BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
  BlockFlow.Gen.Curvature BlockFlow.Impl BlockFlow.Impl.Stage
open scoped ENNReal

variable {I : BlockInstance} (d : LinearProblem I) {T A : Type}

open BlockFlow.Impl.Runtime BlockFlow.Gen BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level

/-- Edge weights for the split graph after trimming the represented frame. -/
noncomputable def edgeWeights (f : Frame ℝ I.n I.m I.J) : Fin (I.m + I.m) → ℝ :=
  let lam := evalExact (trimLamM (trimInput d.context f) d.depth)
  let t := evalExact (adjust d.context f lam)
  Fin.addCases t.point.1 t.point.2.1

-- Sketch: Trim changes only the flows. The two gathered arrays
-- therefore coincide with the two halves of the split graph.
theorem edgeWeights_eq (s : IpmState I) :
    d.edgeWeights (view s) = splitWeights I (trimState s (d.multipliers s)).X := by
  simp only [edgeWeights]
  rw [d.adjust_eq]
  rfl

/-- Conditional draw from the unfiltered hierarchy model. -/
noncomputable def rawTickets (a : ℕ) (c : Cursor ℝ I.n I.m I.J) :
    PMF (Option (Ticket ℝ)) := by
  classical
  let w := d.edgeWeights c.frame
  exact if c.left = 0 then PMF.pure none else
    if hw : Envelope w (I.n + I.m) (cutSize d.R) (dyadicScale d.R ^ 25) then
      (oracleLaw (splitGraph I.G) hw (a + 1)).bind (d.rawPayloads a c.left)
    else PMF.pure none

-- Sketch: A valid trim meets the scale envelope. Condition on a
-- hierarchy sample and use the numerical bound only on the good event.
theorem rawTickets_almost (sz : (I.n + I.m : ℝ) ≤ d.R) (a : ℕ)
    {hCost budget : ℕ} (hb : d.refinementAllowance a hCost ≤ (budget : ℝ))
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r + 1) s) :
    Almost (d.rawTickets a ⟨p, r + 1, view s⟩)
      (fun u => d.Improved s (evalExact (limited d.context (view s) hCost budget d.depth u)))
      (cutRisk d.R a + ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries d.R a)) := by
  have hx := (d.inRange hs (d.multipliers_ok hs)).envelope d.data.two_le sz
  rw [← d.edgeWeights_eq] at hx
  simp only [rawTickets, Nat.succ_ne_zero, if_false, dif_pos hx]
  refine (oracleLaw_almost (splitGraph I.G) hx (a + 1)).bind ?_
  intro cuts _ hc
  rw [d.edgeWeights_eq] at hc
  exact d.rawPayloads_almost a hs cuts hc sz hb

end BlockFlow.Ipm.Driver.LinearProblem
