import Engine.Library.IndexFilter
import Engine.Segments

/-! # Prepend a sparse row and relocate existing keys

Keep the original table intact for the next call. A common offset
can move old rows to a second lookup array while the new row
indexes its own source from zero.
-/

namespace Engine.Library.PrependSegment
open Engine MachineKit.Control

abbrev Table := List Nat × Nat × List (Nat × Nat)
abbrev Input := Nat × List Nat × Table

def size (x : Input) := x.2.1.length + x.2.2.1.length

def key (x : Input) (i : Nat) :=
  if i < x.2.1.length then Coordinates.read x.2.1 i
  else x.1 + Coordinates.read x.2.2.1 (i-x.2.1.length)

def shift (n : Nat) (p : Nat × Nat) := (n+p.1,p.2)

def header (x : Input) (i : Nat) : Nat × Nat :=
  if i = 0 then (0,x.2.1.length)
  else shift x.2.1.length (Coordinates.read x.2.2.2.2 (i-1))

def rows (x : Input) := x.2.2.2.1+1
def table (x : Input) : Table :=
  ((List.range (size x)).map (key x),rows x,(List.range (rows x)).map (header x))

def plan : Algorithm (fun x : Input => (x,table x)) :=
  ((Algorithm.fillRows size key).thenDo
    (Algorithm.fillRows (fun z : Input × List Nat => rows z.1) (fun z => header z.1))).map
    (fun z => (z.1.1,z.1.2,rows z.1.1,z.2))

def work (x : Input) := 3*(size x+rows x)+9

theorem price (x : Input) : plan.cost x = work x := by
  change size x+1+(2*size x+3)+(rows x+1+(2*rows x+3))+1 = _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y = (x,table x)) work :=
  plan.correct.bound fun x => (price x).le

instance : Growth work := by
  unfold work size rows
  infer_instance

build_word compiled from solves

end Engine.Library.PrependSegment
