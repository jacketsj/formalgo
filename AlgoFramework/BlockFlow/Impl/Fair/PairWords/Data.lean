import BlockFlow.Impl.Fair.PairWords.Program
import BlockFlow.Impl.Fair.PairWords.FrontCost
import BlockFlow.Impl.Fair.FinalizeWords.Time
import BlockFlow.Impl.Fair.PairWith

/-! # Runtime layout and width conditions for a single fair pair

Only the sparse tables, endpoints, capacities, terminals and
scalar schedules are supplied. The two phases use different
round counts but the same arithmetic width.
-/

namespace BlockFlow.Impl.Fair.PairWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

structure Data (n m L : ℕ) where
  graph : Euler.Input n m
  rows : RowData n m L
  base : Fin m → ℚ
  s : Fin n
  t : Fin n
  ε : ℚ
  q : ℚ
  N : ℕ
  k : ℕ
  K : ℕ
  E : ℕ
  B : ℕ
  W : ℕ

variable {n m L d w l r v : ℕ}

namespace Data

variable (p : Data n m L)

def D := p.E * Grid.factor p.k^p.N

def outer := Front.data p.graph p.rows p.base p.s p.t p.ε p.q p.N p.k p.D p.B p.W
def last : FinalizeWords.Data n m L :=
  ⟨p.graph,p.rows,p.base,p.s,p.t,p.ε,p.q,p.K,p.D,p.B,p.W⟩

def runtime : Runtime :=
  (p.K,2^(gridWidth p.last.common (m*(2*2^p.B))),p.last.common,Nat.clog 2 m)

def input : Input := (Front.sourceInput p.graph p.outer p.ε p.q p.N,p.runtime)

def source := pairMWith p.graph p.base p.outer.directed p.last.corr.directed
  p.s p.t p.ε p.q p.N

def init := initialData (V := ℚ) (m := m) p.s 0
def iterate := iterationM p.outer.graph p.base p.s p.t p.outer.theta p.outer.eta
  p.outer.directed p.N

def den (d l : ℕ) := d+(1+l)*p.N
def mag (w l : ℕ) := w+Trace.advanceBits l*p.N

end Data

structure Valid (p : Data n m L) (d w l r v : ℕ) : Prop where
  ε : RatWidth l p.ε
  q : RatWidth l p.q
  count : p.N ≤ 2^v
  params : 2*l+v+6 ≤ p.B
  capacity : Trace.Cells p.E w p.base
  grid : GridSize d p.E
  outer : StepWords.Valid p.outer l r
  rounds : p.K ≤ 2^l
  solver : RoutingWords.wordBits p.B l p.B p.B r p.K ≤ p.W
  denominator : p.den d l+(l+5)+(1+l)*Nat.clog 2 m ≤ p.B
  magnitude : Trace.finalBits l (p.mag w l) (Nat.clog 2 m) ≤ p.B

end BlockFlow.Impl.Fair.PairWords
