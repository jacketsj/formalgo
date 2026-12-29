import BlockFlow.Impl.Online.Refine
import BlockFlow.Ipm.Driver.RawTickets
import BlockFlow.MaxFlow.Driver.Capped

/-!
# The conditional numerical service for the max-flow specialization

The probability kernel sees only the data of a single numerical
request. The singleton reduction fixes L and ε to one and uses
one block and group per edge. Its hierarchy size and precision
are given directly in terms of the represented bit length.
-/

namespace BlockFlow.Impl.Online

open Engine BlockFlow.Ipm.Driver BlockFlow.Ipm.Driver.LinearProblem
  BlockFlow.Ipm.PriceRep BlockFlow.Approx.Level BlockFlow.Impl.Runtime

variable (a : ℕ) (r : Request ℝ)

/-- Size bound for the scaled split graph. -/
def bound (ell : ℕ) : ℕ := 2 ^ (35 * ell)

/-- Numerical settings after observing the family length. -/
noncomputable def sampleTrials (cuts : List (Finset (Fin (r.n + r.m)))) :=
  let x : RefineShape := ⟨r.m, r.m, r.m, cuts.length⟩
  let Γ : ℝ := 9 * (r.m : ℝ) / 2 ^ (169 * r.ell - r.left)
  let q := qualityBound (bound r.ell) (gameExponent (a + 1))
  let p := x.params (5 * Γ) 1 1 q
  trials (enumerate cuts) p (x.plan p (levelCountBound (bound r.ell))) ((a + 15) * r.ell)

/-- The model answers exactly one external request. It has no access
to the current prices, target flow or mathematical loop invariant. -/
noncomputable def sample : PMF (Option (Ticket ℝ)) := by
  classical
  exact if hw : Envelope r.weights (r.n + r.m) (bound r.ell) (((2 : ℝ) ^ r.ell) ^ 25) then
    (oracleLaw (splitGraph r.graph) hw (a + 1)).bind (sampleTrials a r)
  else PMF.pure none

end BlockFlow.Impl.Online

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

/-- Draw a ticket only on the refinement branches of a numerical step. -/
noncomputable def onlineDraw (draw : Request ℝ → PMF (Option (Ticket ℝ)))
    (_ : ℕ) (b : P.Setup) (c : Cursor ℝ P.n P.redEdges P.redEdges) :=
  if c.left = 0 then PMF.pure none
  else draw (current (P.staticContext (evalExact (P.staticM b))) c.frame b.ell c.left)

-- Sketch: The scalar prefix of the online method recovers the two
-- split edge arrays of the represented state. Its schedule determines
-- the same error target, hierarchy size and retry count.
theorem onlineDraw_eq (a F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (c : Cursor ℝ P.n P.redEdges P.redEdges) :
    P.onlineDraw (sample a) F b c = (P.thresholdProblem F hF hcap).rawTickets a c := by
  rw [onlineDraw, P.staticContext_eq F hF hcap b hb, hb.bits]
  rfl

-- Sketch: Apply the unfiltered conditional law at each active
-- threshold and transfer through the scalar prefix.
theorem online_local (hcap : ∀ e, 0 < P.cap e) {a hCost k : ℕ}
    (hk : refineFactor a hCost ≤ (k : ℝ)) :
    P.LocalGuarantee (capped hCost k P) (P.onlineDraw (sample a)) hcap (P.improveRisk a) := by
  intro F hF b hb p r s hs
  rw [P.onlineDraw_eq a F hF hcap b hb]
  have h := (P.thresholdProblem F hF hcap).rawTickets_almost
    (P.reduced_graphSize_le F hF hcap) a (P.dispatchFee_leeway F hF hcap hk) hs
  refine h.monoOn ?_
  intro t _ ht
  erw [P.capped_eval F hF hcap hCost k b hb p r (view s) t]
  exact ht

end BlockFlow.MaxFlow.Input
