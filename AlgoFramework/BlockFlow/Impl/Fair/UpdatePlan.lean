import BlockFlow.Impl.Fair.UpdateRowsWord
import Engine.RationalSegmentSumsWord

/-!
# Signed multiplicative update of a sparse row family

Sum the vertex errors on each row, then attach the inverse and old
weights to that error. The rate is stored once. The update program
returns one pair of signed weights per row.
-/

namespace BlockFlow.Impl.Fair.UpdateWords

open Engine Engine.RationalWords

abbrev Signs := Words × Words × Words
abbrev Static := Words × List Signs
abbrev Input := SegmentSums.Env × Static
abbrev Mid := SegmentSums.Input × Static

def length (x : Mid) := x.1.1.2.2.1
def cell (x : Mid) (i : Nat) : UpdateRows.Row :=
  ((Coordinates.read x.1.2 i).2,Coordinates.read x.2.2 i)

def second (x : Mid × List UpdateRows.Row) : UpdateRows.Env :=
  (x.1.1.1.1,x.1.2.1,length x.1,x.2)

def output (x : Input) :=
  let z := (SegmentSums.build x.1,x.2)
  UpdateRows.build (second (z,(List.range (length z)).map (cell z)))

def pass := Algorithm.fillRows length cell

def plan : Algorithm output :=
  ((SegmentSums.plan.first Static).thenDo pass).thenDo (UpdateRows.plan.prepare second)

end BlockFlow.Impl.Fair.UpdateWords
