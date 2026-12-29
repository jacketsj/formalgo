import BlockFlow.Impl.Fair.CoeffRowsWord
import Engine.RationalSegmentSumsWord

/-!
# Physical sparse potential computation

First execute the coefficient tape. Retain the segmented transpose
through the register loop, copy the scalar results into one dense
column, then invoke the row machine on the shared column.
-/

namespace BlockFlow.Impl.Fair.PotentialWords

open Engine Engine.RationalWords

abbrev Transpose := List Nat × Nat × List SegmentSums.Header
abbrev Input := CoeffRows.Env × Transpose
abbrev Mid := CoeffRows.Output × Transpose

def length (x : Mid) := x.1.1.1.2.2.1
def cell (x : Mid) (i : Nat) := (Coordinates.read x.1.2.2 i).2

def second (x : Mid × List Words) : SegmentSums.Env :=
  (x.1.1.1.1.1,(x.2,x.1.2.1),x.1.2.2)

def output (x : Input) :=
  let z := (CoeffRows.build x.1,x.2)
  SegmentSums.build (second (z,(List.range (length z)).map (cell z)))

def pass := Algorithm.fillRows length cell

def plan : Algorithm output :=
  ((CoeffRows.plan.first Transpose).thenDo pass).thenDo (SegmentSums.plan.prepare second)

end BlockFlow.Impl.Fair.PotentialWords
