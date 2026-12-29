import Engine.Library.IndexFilter

/-! # Stable vertex and crossing-edge indices of a directed cut

Both filters retain the original mask and endpoint list. An edge
and its reverse are distinct entries. Loops can never cross.
-/

namespace Engine.Library.CutIndices
open Engine MachineKit.Control

abbrev Input := List Nat × List (Nat × Nat)
abbrev Output := Input × List Nat × List Nat

def nodeCount (x : Input) := x.1.length
def edgeCount (x : Input) := x.2.length

def node (x : Input) (i : Nat) :=
  if Coordinates.read x.1 i = 0 then 1 else 0

def edge (x : Input) (i : Nat) :=
  let e := Coordinates.read x.2 i
  if Coordinates.read x.1 e.1 = Coordinates.read x.1 e.2 then 1 else 0

def vertices := IndexFilter.selected nodeCount node
def boundary := IndexFilter.selected edgeCount edge

def output (x : Input) : Output := (x,vertices x,boundary x)

def plan : Algorithm output :=
  ((IndexFilter.plan nodeCount node).thenDo
    ((IndexFilter.plan edgeCount edge).first (List Nat))).map
      (fun y => (y.1.1,y.2,y.1.2))

def work (x : Input) := 12*(nodeCount x+edgeCount x)+41

theorem price (x : Input) : plan.cost x ≤ work x := by
  have hv := IndexFilter.plan_cost nodeCount node x
  have he := IndexFilter.plan_cost edgeCount edge x
  change (IndexFilter.plan nodeCount node).cost x + (IndexFilter.plan edgeCount edge).cost x + 1 ≤ _
  unfold work
  unfold IndexFilter.work at *
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound price

instance : Growth work := by
  unfold work nodeCount edgeCount
  infer_instance

build_word compiled from solves

end Engine.Library.CutIndices
