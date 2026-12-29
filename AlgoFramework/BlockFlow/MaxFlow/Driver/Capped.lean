import BlockFlow.MaxFlow.Driver.DispatchFee

/-!
# Bounded improvement on every proposed ticket

The stored bit length determines both the trim depth and the solve
allowance. Even an arbitrary ticket and scalar reply sequence cannot
request operations beyond the stated fee.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime

variable {V : Type} [Inhabited V]

/-- Budgeted numerical solver for the represented search. -/
def capped (hCost k : ℕ) : Solver V (Option (Ticket V)) :=
  fun Q _ a _ _ f t => do
    let b ← Q.staticM a
    limited (Q.staticContext b) f hCost (Q.dispatchFee k a.ell) (75 * a.ell) t

/-- Price of a full improvement including setup, trim and dispatch. -/
def cappedFee (k ell : ℕ) :=
  P.staticAskBudget + (20 * (P.redEdges + 1) + 20 * (75 * ell + 2) * (2 * P.redEdges)
    + (1 + P.redEdges * 4 + P.dispatchFee k ell))

omit [Inhabited V] in
-- Sketch: Under the identity group map all inverse fibers have one edge.
theorem member_count (b : Layout.Base V P.n P.redEdges P.redEdges P.redEdges)
    (f : Frame V P.n P.redEdges P.redEdges) :
    (∑ j, (((trimInput (P.staticContext b) f).members j).length + 1)) =
      2 * P.redEdges := by
  have he (j : Fin P.redEdges) : (Finset.univ.filter fun i => i = j) = {j} := by
    ext
    simp
  simp [trimInput, Layout.fill, staticContext, Layout.build, Fibers.length, he, Nat.mul_comm]

-- Sketch: Substitute the stored bit length in the allowance only
-- after resolving the input representation invariant.
theorem capped_priced (hCost k : ℕ) :
    P.Priced (capped (V := V) hCost k P) hCost
      (P.cappedFee k (scaleBits P.decisionScale)) := by
  intro F a ha p r f t
  unfold capped cappedFee
  refine (P.staticM_within a hCost).bind fun b => ?_
  have h := limited_within (P.staticContext b) f hCost (P.dispatchFee k a.ell) (75 * a.ell) t
  rw [P.member_count b f] at h
  rw [← ha.bits]
  exact h

-- Sketch: The numerical frame and allowance are both determined
-- by the threshold instance after exact evaluation of the setup.
theorem capped_eval (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (hCost k : ℕ) (a : P.Setup) (ha : Setup.Rep P F a) (p : Phase) (r : ℕ)
    (f : Frame ℝ P.n P.redEdges P.redEdges) (t : Option (Ticket ℝ)) :
    evalExact (capped hCost k P F a p r f t) =
      evalExact (limited (P.thresholdProblem F hF hcap).context f hCost
        (P.dispatchFee k (scaleBits P.decisionScale)) (P.thresholdProblem F hF hcap).depth t) := by
  rw [capped, evalExact_bind, P.staticContext_eq F hF hcap a ha, ha.bits]
  rfl

-- Sketch: The uniform coefficient makes the guard transparent on
-- the conditioned exact path for every live refinement.
theorem capped_local (hcap : ∀ e, 0 < P.cap e) {a hCost k : ℕ}
    (hk : refineFactor a hCost ≤ (k : ℝ)) :
    P.LocalGuarantee (capped hCost k P) (P.numericalDraw hcap a) hcap (P.improveRisk a) := by
  intro F hF b hb p r s hs
  have h := (P.thresholdProblem F hF hcap).limited_almost
    (P.reduced_graphSize_le F hF hcap) a (P.dispatchFee_leeway F hF hcap hk) hs
  simp only [numericalDraw, dif_pos hF]
  refine h.monoOn ?_
  intro t _ ht
  erw [P.capped_eval F hF hcap hCost k b hb p r (view s) t]
  exact ht

end BlockFlow.MaxFlow.Input
