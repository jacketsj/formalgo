import BlockFlow.MaxFlow.Locate.Update

/-!
# Adaptive draws for the represented outer search

A nontrivial interval draws the tickets for precisely its midpoint.
A collapsed interval requires no solver tickets. Both cases make
progress in the cache representation under the local guarantee.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Impl.Stage BlockFlow.Gen
open scoped ENNReal

variable {T : Type} (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (u : ℕ → P.Improver ℝ T)
    (draw : ℕ → P.Setup → Cursor ℝ P.n P.redEdges P.redEdges → PMF T)

noncomputable def locateAction (s : Cache P.m) (ts : List T) :=
  evalExact (P.locateStep orig cap u s ts)

noncomputable def locateDraw (s : Cache P.m) : PMF (List T) :=
  if s.lo < s.hi then
    P.thresholdTickets orig cap s.mid (u s.mid) (draw s.mid)
  else PMF.pure []

/-- A common conditional bound at every legal threshold. -/
def LocalGuarantee (hcap : ∀ e, 0 < P.cap e) (risk : ℝ≥0∞) :=
  ∀ F (hF : F ≤ P.capSum), P.Improves F (u F) (draw F) hF hcap risk

/-- Total failure price for the actions at one threshold. -/
noncomputable def queryRisk (risk : ℝ≥0∞) :=
  (loopLimits (scaleBits P.decisionScale)).fuel * risk

-- Sketch: Read a mapped guarantee on the underlying ticket list.
private theorem onTickets {α β : Type} {μ : PMF α} {f : α → β} {Q : β → Prop} {r : ℝ≥0∞}
    (h : Almost (μ.map f) Q r) : Almost μ (fun t => Q (f t)) r := by
  rw [Almost, PMF.toOuterMeasure_map_apply] at h
  exact h

-- Sketch: On continuing intervals the midpoint is in range.
-- On a terminal interval directly read the retained maximum witness.
theorem locate_step_almost (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {risk : ℝ≥0∞} (hu : P.LocalGuarantee u draw hcap risk)
    (c : Cache P.m) (hl : P.Cached c) :
    Almost (P.locateDraw orig cap u draw c)
      (fun ts => P.Shrinks c (P.locateAction orig cap u c ts)) (P.queryRisk risk) := by
  obtain ⟨s, rfl⟩ := hl
  by_cases h : s.lo < s.hi
  · have hd : (P.cached s).lo < (P.cached s).hi := h
    have hm := s.mid_le_capSum h
    have ht := P.thresholdM_almost orig cap s.mid (u s.mid) (draw s.mid)
      hm hcap ho hc (hu s.mid hm)
    simp only [locateDraw, if_pos hd]
    refine (onTickets ht).monoOn ?_
    intro ts _ hs
    simp only [locateAction, locateStep, if_pos hd, evalExact_bind, evalExact_pure]
    exact P.record_shrinks s h _ hs
  · have hd : ¬ (P.cached s).lo < (P.cached s).hi := h
    have he : s.lo = s.hi := Nat.le_antisymm s.ordered (Nat.le_of_not_gt h)
    simp only [locateDraw, if_neg hd, locateAction, locateStep, evalExact_pure]
    unfold Almost
    rw [PMF.toOuterMeasure_pure_apply]
    have hg : P.Shrinks (P.cached s)
        (.inr (some ((P.cached s).lo, (P.cached s).flow))) := P.cached_solved s he
    simp [hg]

end BlockFlow.MaxFlow.Input
