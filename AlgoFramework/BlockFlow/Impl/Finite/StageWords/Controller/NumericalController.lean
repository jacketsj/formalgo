import BlockFlow.Impl.Finite.StageWords.Controller.NumericalPreparation
import BlockFlow.Impl.Finite.StageWords.Controller.Refine

/-! Numerical controller specializing the prepared raw search to
its actual guarded refinement callback. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
/-- All actual graph queries and numerical retries are inside
the nested ranked controller. The result includes the precise
consumed digit offset as well as the observed proposal. -/
def output (call : Refine.GraphCall) (D d : ℕ) (x : Input) : Search.Result :=
  SearchLoop.output (ThresholdLoop.output (Refine.output call)) (prepare D d (shared x))

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
