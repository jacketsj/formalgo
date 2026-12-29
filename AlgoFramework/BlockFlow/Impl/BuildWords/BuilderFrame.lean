import Engine.RationalWords
import Engine.Segments
import Engine.Coordinates

/-! Raw source words for the sparse rational solver-data builder.
The incidence, load membership and cut membership CSR tables retain
the original occurrence order. Each scalar field is a canonical
rational word supplied by the stage/static state. No coefficient,
residual, normalization, or prefix arithmetic is packed here. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords

abbrev CSR := List Nat × List Nat
/-- n, m, J, L, K. -/
abbrev Dims := Nat × Nat × Nat × Nat × Nat
/-- Shared arithmetic cap, alpha, h, tau. -/
abbrev Scalars := Nat × Words × Words × Words
/-- Original incidence, load membership, cut membership, block to coordinate. -/
abbrev Topology := CSR × CSR × CSR × List Nat
/-- Shifted demand, balance price. -/
abbrev Vertex := Words × Words
/-- Tail, head, group, flow, slack, capacity, coefficient,
flow cost, slack cost, capacity price. -/
abbrev Edge := Nat × Nat × Nat × Words × Words × Words × Words × Words × Words × Words
/-- Block index, group size, load, load price, weight, load cost. -/
abbrev Group := Nat × Nat × Words × Words × Words × Words

abbrev Input := Dims × Scalars × Topology × List Vertex × List Edge × List Group

def n (x : Input) := x.1.1
def m (x : Input) := x.1.2.1
def groups (x : Input) := x.1.2.2.1
def cuts (x : Input) := x.1.2.2.2.1
def blocks (x : Input) := x.1.2.2.2.2
def N (x : Input) := m x+(m x+groups x)
def p (x : Input) := cuts x+groups x
def q (x : Input) := m x+(m x+blocks x)

def C (x : Input) := x.2.1.1
def alpha (x : Input) := x.2.1.2.1
def step (x : Input) := x.2.1.2.2.1
def tau (x : Input) := x.2.1.2.2.2

def incidence (x : Input) := x.2.2.1.1
def members (x : Input) := x.2.2.1.2.1
def cutMembers (x : Input) := x.2.2.1.2.2.1
def coordinates (x : Input) := x.2.2.1.2.2.2

def vertex (x : Input) (i : Nat) : Vertex := Coordinates.read x.2.2.2.1 i
def edge (x : Input) (i : Nat) : Edge := Coordinates.read x.2.2.2.2.1 i
def group (x : Input) (i : Nat) : Group := Coordinates.read x.2.2.2.2.2 i

def tail (e : Edge) := e.1
def head (e : Edge) := e.2.1
def groupOf (e : Edge) := e.2.2.1
def flow (e : Edge) := e.2.2.2.1
def slack (e : Edge) := e.2.2.2.2.1
def capacity (e : Edge) := e.2.2.2.2.2.1
def coeff (e : Edge) := e.2.2.2.2.2.2.1
def cFlow (e : Edge) := e.2.2.2.2.2.2.2.1
def cSlack (e : Edge) := e.2.2.2.2.2.2.2.2.1
def yCap (e : Edge) := e.2.2.2.2.2.2.2.2.2

def blockOf (g : Group) := g.1
def groupSize (g : Group) := g.2.1
def load (g : Group) := g.2.2.1
def yLoad (g : Group) := g.2.2.2.1
def w (g : Group) := g.2.2.2.2.1
def cLoad (g : Group) := g.2.2.2.2.2

end BlockFlow.Impl.BuildWords.BuilderFrame
