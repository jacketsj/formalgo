import BlockFlow.Impl.Fair.ResidualRows
import Engine.Library.CutIndices
import Engine.RationalOrientedBox

/-! # Form the directed residual box

Keep the two original columns live. A single indexed pass prepares
paired records for the register machine. A second pass uses the two
endpoint marks and the signed comparison to publish directed bounds.
-/

namespace BlockFlow.Impl.Fair.ResidualBoxWords
open Engine Engine.Library Engine.RationalWords

abbrev Input := Nat × Words × CutIndices.Input × List Words × List Words
abbrev Stage := ResidualRows.Env × Input
abbrev Data := ResidualRows.Output × Input
abbrev Edges := List OrientedBox.Edge

def size (x : Input) := x.2.2.1.2.length

def read (x : Input) (i : Nat) : ResidualRows.Row :=
  (Coordinates.read x.2.2.2.1 i,Coordinates.read x.2.2.2.2 i)

def start (x : Input) : Stage :=
  ((x.1,x.2.1,size x,(List.range (size x)).map (read x)),x)

def initial : Algorithm start :=
  (Algorithm.fillRows size read).map (fun z => ((z.1.1,z.1.2.1,size z.1,z.2),z.1))

def pair (tail head : Nat) (v : ResidualRows.Values) : Words × Words :=
  if tail = head then v.2.2
  else
    let y := if tail = 0 then OrientedBox.opposite v.2.1 else v.2.1
    let a := FixedGrid.scale y.2 v.1.1
    let b := FixedGrid.scale v.1.2 y.1
    if a.1 + b.2 ≤ a.2 + b.1 then (zero,zero) else v.2.2

def atEdge (z : Data) (i : Nat) : OrientedBox.Edge :=
  let x := z.2.2.2.1
  let e := Coordinates.read x.2 i
  (e.1,e.2,pair (Coordinates.read x.1 e.1) (Coordinates.read x.1 e.2)
    (Coordinates.read z.1.2.2 i))

def publish (z : Data) : Edges × Input :=
  ((List.range (size z.2)).map (atEdge z),z.2)

def last : Algorithm publish :=
  (Algorithm.fillRows (fun z : Data => size z.2) atEdge).map (fun z => (z.2,z.1.2))

def prepared (x : Input) : Data := (ResidualRows.build (start x).1,x)

def output (x : Input) := publish (prepared x)

def plan : Algorithm output :=
  (initial.thenDo (ResidualRows.plan.first Input)).thenDo last

def work (x : Input) :=
  2 * (3 * size x + 5) + ResidualRows.work (start x).1

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := by
  apply plan.correct.bound
  intro x
  change (size x + 1 + (2 * size x + 3) + 1) + ResidualRows.work (start x).1 +
    (size x + 1 + (2 * size x + 3) + 1) ≤ _
  unfold work
  omega

end BlockFlow.Impl.Fair.ResidualBoxWords
