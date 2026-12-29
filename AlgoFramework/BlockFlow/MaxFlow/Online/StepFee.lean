import BlockFlow.MaxFlow.Online.Step

/-!
# Price one online action

At most one external request is charged, including on malformed
replies. Every other operation has its previous scalar price.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Curvature
  BlockFlow.Impl BlockFlow.Impl.Stage BlockFlow.Impl.GridExit BlockFlow.Ipm.Driver
  BlockFlow.Ipm.Loop

open BlockFlow.Impl.Runtime BlockFlow.Impl.Online

variable {V : Type} [Inhabited V] (hCost k c : ℕ)
    (orig : Euler.Input P.n P.m) (F : ℕ) (b : P.Setup)

-- Sketch: The identity fibers have size one under any static
-- scalar replies. Reorder the terms to expose the extra service fee.
theorem onlineImprove_within (left : ℕ) (f : Frame V P.n P.redEdges P.redEdges) :
    (P.onlineImprove hCost k b left f).Within (price hCost c) (P.cappedFee k b.ell + c) := by
  unfold onlineImprove cappedFee
  rw [Nat.add_assoc]
  refine (scalar_within c (P.staticM_within b hCost)).bind fun d => ?_
  have h := refineM_within (P.staticContext d) f hCost (P.dispatchFee k b.ell) b.ell left c
  rw [P.member_count d f] at h
  exact h.mono (by omega)

-- Sketch: At a boundary embed the existing stage action. At a
-- refinement the larger component fee pays for the new action.
theorem onlineStep_within (hb : Setup.Rep P F b) (s : Cursor V P.n P.redEdges P.redEdges) :
    (P.onlineStep hCost k orig F b s).Within (price hCost c)
      (stepFee P.n P.redEdges P.redEdges (P.cappedFee k b.ell) (P.roundGridAskBudget b.ell)
        + c) := by
  rcases s with ⟨p, _ | r, f⟩
  · have hf : Fees (P.services orig (capped (V := V) hCost k P F) b) hCost
        (P.cappedFee k b.ell) (P.roundGridAskBudget b.ell) := by
      refine ⟨?_, fun j x => P.checkM_within orig b.data b.ell j x hCost⟩
      rw [hb.bits]
      exact P.capped_priced hCost k F b hb
    simp only [onlineStep]
    exact (scalar_within c (step_within _ hf _ _)).mono (Nat.le_add_right _ _)
  · simp only [onlineStep]
    refine Method.Within.mono ?_ (Nat.add_le_add_right (le_max_left _ _) _)
    apply (P.onlineImprove_within hCost k c b (r + 1) f).bind (m := 0)
    rintro (_ | pt) <;> exact Method.within_pure _ _

end BlockFlow.MaxFlow.Input
