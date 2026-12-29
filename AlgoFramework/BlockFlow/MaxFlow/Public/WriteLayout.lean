import BlockFlow.MaxFlow.Check.Scan
import Engine.Coordinates

/-! # Physical input packet coordinates

The public graph is already a sparse table of triples. The encoded
packet index selects its fields directly. The one large setting
is represented by the exponent of its single nonzero bit, never
by evaluating the corresponding power of two. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine

abbrev Input := Nat × Nat × Nat × Check.Graph × List Nat
/-- The fixed first setting is passed as a small scalar by the
installed program's constant initializer. -/
abbrev Data := Nat × Input

def L (x : Input) := x.1
def T (x : Input) := x.2.1
def W (x : Input) := x.2.2.1
def graph (x : Input) := x.2.2.2.1
def bits (x : Input) := x.2.2.2.2

def edges (x : Input) := (graph x).2.2.2
def settings (x : Input) := 4+3*(edges x).length
def payloadLength (x : Input) := settings x+4+(bits x).length
def capIndex (x : Input) := settings x+2

def edgeField (x : Check.Edge) (j : Nat) := if j=0 then x.1 else if j=1 then x.2.1 else x.2.2
def edgeCell (es : List Check.Edge) (i : Nat) := edgeField (Coordinates.read es (i/3)) (i%3)

/-- Read an ordinary payload value. The reserved power slot is zero
here, since its bit is supplied separately. -/
def scalarPayload (x : Data) (i : Nat) :=
  let g := graph x.2
  let k := settings x.2
  if i=0 then g.1
  else if i=1 then g.2.1
  else if i=2 then g.2.2.1
  else if i=3 then (edges x.2).length
  else if i<k then edgeCell (edges x.2) (i-4)
  else if i=k then x.1
  else if i=k+1 then 240
  else if i=k+2 then 0
  else if i=k+3 then (bits x.2).length
  else Coordinates.read (bits x.2) (i-(k+4))

/-- The first sixteen slots are registers. The middle range holds
the input packets after the original three-cell tape header. -/
def packetIndex (slot : Nat) := (slot-19)/3
def packetTag (slot : Nat) := (slot-19)%3

def active (x : Input) (slot : Nat) : Prop :=
  19≤slot ∧ slot<16+T x ∧ packetIndex slot<payloadLength x
instance (x : Input) (slot : Nat) : Decidable (active x slot) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def capWord (x : Input) (slot : Nat) : Prop :=
  active x slot ∧ packetTag slot=1 ∧ packetIndex slot=capIndex x
instance (x : Input) (slot : Nat) : Decidable (capWord x slot) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def scalarWord (x : Data) (slot : Nat) :=
  if active x.2 slot then
    if packetTag slot=0 then 1
    else if packetTag slot=1 then scalarPayload x (packetIndex slot)
    else 0
  else 0

def size (x : Input) := (16+T x+T x)*L x

end BlockFlow.MaxFlow.Public.Write
