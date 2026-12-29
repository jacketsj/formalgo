import BlockFlow.MaxFlow.Bridge.ThresholdMeasure

/-!
# Measured bounded threshold search

The current strict midpoint invokes the compiled seed routine once
on the same compact graph. The measured threshold executes its
actual sparse numerical actions and retains their complete charge.
Interval updates retain the cached integral witness by reference.
The wrapper pays graph serialization, integer midpoint and cache
control, and the initial zero-flow vector.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Stage
open BlockFlow.Impl.Services BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

variable (P : Input) {V : Type} [Inhabited V]

/-- Per-move wrapper allowance including compact graph words and
integer interval/cache updates. -/
def searchMoveBill : ℕ := 16 * (P.m + 1)

/-- One actual search move, preserving the threshold meter. -/
def measuredSeededMove (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result) (s : Cache P.m) :
    Method (Services.Reply V) (Charged (Cache P.m ⊕ Option (Proposal P.m))) := do
  if s.lo < s.hi then
    let out ← P.measuredSeededThreshold a limit t hCost k s.mid h (make (Check.graph P, s.mid))
    pure ⟨P.record s out.value, out.cost + P.searchMoveBill⟩
  else pure ⟨.inr (some (s.lo, s.flow)), P.searchMoveBill⟩

-- Sketch: Erase the actual seeded threshold, and retain the same
-- strict-interval test and cache update.
theorem measuredSeededMove_value (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result) (s : Cache P.m) :
    Charged.value <$> P.measuredSeededMove (V := V) a limit t hCost k h make s =
      ((P.seededMove (V := V) hCost k h make s).link (Sampling.lower a limit)).link
        ((withEagerHierarchy a (settingsM a)).restrict t).lower := by
  unfold measuredSeededMove seededMove
  by_cases hl : s.lo < s.hi
  · simp only [hl, if_true, ← bind_pure_comp, bind_assoc, pure_bind, Method.link_bind]
    conv_rhs => rw [← P.measuredSeededThreshold_value, ← bind_pure_comp, bind_assoc]
    congr 1
  · simp only [hl, if_false]
    rfl

-- Sketch: Every seed result supplied by a valid compiled seed
-- routine has the reduced edge count even for an infeasible
-- threshold. Every strict interval pays its full measured threshold.
theorem measuredSeededMove_work (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result) (s : Cache P.m)
    (hmake : ∀ q, (make (Check.graph P, q)).1.length = P.redEdges)
    (hc : 1 ≤ hCost) (he : 1 ≤ t.ell) (hm : 0 < t.m) :
    (P.measuredSeededMove (V := V) a limit t hCost k h make s).Ensures (fun out =>
      out.cost ≤ P.seededThresholdStructuralFee a limit t k h + P.searchMoveBill) := by
  unfold measuredSeededMove
  split
  · rw [Method.ensures_bind]
    refine (P.measuredSeededThreshold_work a limit t hCost k s.mid h
      (make (Check.graph P, s.mid)) (hmake s.mid) hc he hm).weaken ?_
    intro out hout
    exact (Method.ensures_pure _ _).mpr (Nat.add_le_add_right hout _)
  · exact (Method.ensures_pure _ _).mpr (Nat.le_add_left _ _)

/-- One actual measured search with retained header and cached
initial zero flow. -/
def fullMeasuredSearch (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result) :
    Method (Services.Reply V) (Charged (Option (Proposal P.m))) := do
  let out ← measuredLoop (P.measuredSeededMove a limit t hCost k h make) none h.2.2.1
    ⟨0, h.1, Vector.replicate P.m 0⟩
  pure ⟨out.value, out.cost + 8 * (P.m + 1)⟩

-- Sketch: Erase the bounded loop's meter, apply the per-move
-- erasure equality and move the two service links over the loop.
theorem fullMeasuredSearch_value (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result) :
    Charged.value <$> P.fullMeasuredSearch (V := V) a limit t hCost k h make =
      ((P.seededSearch (V := V) hCost k h make).link (Sampling.lower a limit)).link
        ((withEagerHierarchy a (settingsM a)).restrict t).lower := by
  unfold fullMeasuredSearch seededSearch
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind]
  rw [bind_pure_comp, measuredLoop_value, Stage.online_link, Stage.online_link]
  congr 1
  funext s
  exact P.measuredSeededMove_value a limit t hCost k h make s

/-- Uniform search allowance at its actual header. -/
def searchStructuralFee (a limit : ℕ) (t : Scope) (k : ℕ) (h : Front.Header) : ℕ :=
  h.2.2.1 * (P.seededThresholdStructuralFee a limit t k h + P.searchMoveBill) + 8 * (P.m + 1)

-- Sketch: Apply the measured loop's all-reply budget to the
-- uniformly charged moves, then pay the initial cache allocation.
theorem fullMeasuredSearch_work (a limit : ℕ) (t : Scope) (hCost k : ℕ)
    (h : Front.Header) (make : Seed.Raw → Seed.Result)
    (hmake : ∀ q, (make (Check.graph P, q)).1.length = P.redEdges)
    (hc : 1 ≤ hCost) (he : 1 ≤ t.ell) (hm : 0 < t.m) :
    (P.fullMeasuredSearch (V := V) a limit t hCost k h make).Ensures (fun out =>
      out.cost ≤ P.searchStructuralFee a limit t k h) := by
  unfold fullMeasuredSearch searchStructuralFee
  rw [Method.ensures_bind]
  refine (measuredLoop_work (P.measuredSeededMove a limit t hCost k h make) none h.2.2.1
    ⟨0, h.1, Vector.replicate P.m 0⟩ _ (fun s =>
      P.measuredSeededMove_work a limit t hCost k h make s hmake hc he hm)).weaken ?_
  intro out hout
  exact (Method.ensures_pure _ _).mpr (Nat.add_le_add_right hout _)

end BlockFlow.MaxFlow.Input
