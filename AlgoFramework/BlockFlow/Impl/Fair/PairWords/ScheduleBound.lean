import BlockFlow.Impl.Fair.PairWords.Schedule
import BlockFlow.Impl.Fair.PairWords.ScheduleFormula

/-! Link the source-only arithmetic width to the actual
physical fair schedule used by its verified callback. -/
namespace BlockFlow.Impl.Fair.PairWords.Schedule

open BlockFlow.Impl.Fair

theorem width_formula (l r : Nat) (a : FairCounts) :
    width l r a=ScheduleFormula.fairWidth l r a := rfl

theorem width_le_trace (l r : Nat) (a : FairCounts) :
    width l r a ≤ 512*Trace.fairBits l r a := by
  rw [width_formula]
  exact ScheduleFormula.width_le_trace l r a

end BlockFlow.Impl.Fair.PairWords.Schedule
