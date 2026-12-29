import BlockFlow.MaxFlow.Locate.Cache

/-!
# Interpreting returned threshold answers in the cached search

The cache contains only a vector and bounds. Construct proof-bearing
replies solely for the correctness argument and apply the existing
strict decrease for either interval update.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- Good observable progress of one query or the terminal read. -/
def Shrinks (s : Cache P.m) :=
  StopTape.progress P.Cached Cache.rank P.Located s

-- Sketch: Both certified updates reduce the same ceiling logarithm.
theorem cached_shrinks (s : P.SearchState) (h : s.lo < s.hi) (a : P.DecisionReply s.mid) :
    P.Shrinks (P.cached s) (.inl (P.cached (s.update h a))) :=
  ⟨⟨_, rfl⟩, Nat.succ_lt_succ (s.update_rank h a)⟩

-- Sketch: A negative reply retains the old flow. A positive one
-- materializes the returned vector at the new lower endpoint.
theorem record_shrinks (s : P.SearchState) (h : s.lo < s.hi) (o : Option P.Answer)
    (ho : Ipm.Driver.LinearProblem.Accepted (P.AnswerOK s.mid) o) :
    P.Shrinks (P.cached s) (P.record (P.cached s) o) := by
  obtain ⟨a, rfl, ha⟩ := ho
  cases a with
  | none => exact P.cached_shrinks s h (.no ha)
  | some f =>
    obtain ⟨hv, he⟩ := ha
    have hf : Vector.ofFn (vectorFn f) = f := by
      apply Vector.ext
      intro i hi
      simp [vectorFn]
    have hu := P.cached_shrinks s h (.yes (vectorFn f) hv he)
    simp only [cached, SearchState.update, hf] at hu
    exact hu

end BlockFlow.MaxFlow.Input
