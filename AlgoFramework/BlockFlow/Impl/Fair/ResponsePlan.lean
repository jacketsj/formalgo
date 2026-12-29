import BlockFlow.Impl.Fair.PotentialWord
import Engine.RationalAccTable
import Engine.RationalRouteWord

/-!
# A physical response to signed row weights

The transpose pass produces guarded rational rows. Extract the
potential column by a charged traversal, then feed it to the
optimizer, residual scan and first-negative sweep.
-/

namespace BlockFlow.Impl.Fair.ResponseWords

open Engine Engine.RationalWords

abbrev Static := List OrientedBox.Edge × Route.Static
abbrev Input := PotentialWords.Input × Static
abbrev Mid := AccTable.Input × Static

def rows (x : Input) : Mid := ((PotentialWords.output x.1).2,x.2)

def start : Algorithm rows :=
  (PotentialWords.plan.first Static).map (fun z => (z.1.2,z.2))

def prepare (z : Mid) : Route.Input := ((z.2.1,(AccTable.output z.1).2),z.2.2)

def transfer : Algorithm prepare :=
  (AccTable.plan.first Static).map (fun z => ((z.2.1,z.1.2),z.2.2))

def output (x : Input) := Route.output (prepare (rows x))

def plan : Algorithm output := (start.thenDo transfer).thenDo Route.plan

end BlockFlow.Impl.Fair.ResponseWords
