import BlockFlow.Impl.Finite.StageWords.Controller.SearchLoop
import BlockFlow.Impl.Finite.StageWords.Controller.ReachableCap

/-! Complete numerical controller source over packed original
graph, public scalar configuration and a shared raw bit tape.
The shared preparation supplies the actual scale and grids.
The live cap is a fixed polynomial of a measured input bound,
and the initial cached witness is a genuine zero array. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine Engine.Library Formalgo.Lib.IR BlockFlow.MaxFlow

abbrev Input := Config × Check.Graph × List ℕ

def shared (x : Input) : Search.Shared := (x.1,Public.output (x.2.1,x.1.2),x.2.2)
def base (x : Search.Shared) := metricBase x.1 (inputMetric x)
def stage (D d : ℕ) (x : Search.Shared) := stageCap D d (base x)
def search (D d : ℕ) (x : Search.Shared) := searchCap (stage D d x) (base x)

def prepare (D d : ℕ) (x : Search.Shared) : SearchLoop.Input :=
  ((x.2.1.2.2.2.2.2,stage D d x,search D d x),x,
    (0,x.2.1.2.2.2.2.1,List.replicate x.2.1.1.2.2.2.length 0),0)


end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
