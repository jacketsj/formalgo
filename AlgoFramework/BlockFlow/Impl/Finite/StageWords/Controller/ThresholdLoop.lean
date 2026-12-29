import BlockFlow.Impl.Finite.StageWords.Controller.StageLoop
import BlockFlow.Impl.Finite.StageWords.Controller.Search

/-! Actual threshold setup followed by the bounded physical
stage controller, with the original shared digit tape and an
explicit public live-state reserve. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.ThresholdLoop
open Engine MachineKit.Control
open BlockFlow.Ipm.Driver BlockFlow.MaxFlow.Input

abbrev Input := Search.Shared × (ℕ × ℕ × ℕ)
/-- Digit index, queried integral value, and shared live cap. -/
def index (x : Input) := x.2.1
def F (x : Input) := x.2.2.1
def cap (x : Input) := x.2.2.2
def stageInput (x : Input) : StageLoop.Input :=
  (((loopLimits x.1.2.1.2.1).fuel,cap x),x.1.1,
    (Setup.output (x.1.2.1,F x),x.1.2.2,index x))
def output (call : ConfiguredRefine) (x : Input) := StageLoop.output call (stageInput x)

abbrev Tail := Config × List ℕ × ℕ × ℕ × ℕ

def prepare (x : Input) : Setup.Input × Tail :=
  ((x.1.2.1,F x),x.1.1,x.1.2.2,index x,cap x,x.1.2.1.2.1)
def assemble (z : Boundary.Input × Tail) : StageLoop.Input :=
  (((loopLimits z.2.2.2.2.2).fuel,z.2.2.2.2.1),z.2.1,(z.1,z.2.2.1,z.2.2.2.1))

def setupPlan : Algorithm stageInput :=
  ((Setup.plan.first Tail).prepare prepare).map assemble

def plan (call : ConfiguredRefine) (p : Algorithm call) : Algorithm (output call) :=
  setupPlan.thenDo (StageLoop.plan call p)

/-- On the actual accepted threshold trajectory, the guard loop
has the same result and consumed offset as the original bounded
physical threshold. -/
-- Sketch: Substitute the identical threshold setup and apply
-- the live-cap stage replay equality.
theorem output_eq (call : ConfiguredRefine) (x : Input)
    (h : StageLoop.Fits call (cap x) (loopLimits x.1.2.1.2.1).fuel (stageInput x).2) :
    output call x=Search.threshold call x.1 (index x) (F x) := StageLoop.output_eq call _ h

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.ThresholdLoop
