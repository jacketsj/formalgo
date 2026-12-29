import BlockFlow.Impl.Fair.CorrectionWords.Loop
import BlockFlow.Impl.Fair.DynamicMachine
import BlockFlow.Impl.Fair.TraceCorrection
import BlockFlow.Impl.Finite.GuardBinary

/-! # Source data for the guarded correction loop

The physical configuration uses one common denominator. The live
invariant tracks the smaller denominator of the current demand,
including the entire remaining sequence of factors in its budget.
-/

namespace BlockFlow.Impl.Fair.CorrectionWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

structure Data (n m L : ℕ) where
  graph : Euler.Input n m
  rows : RowData n m L
  base : Fin m → ℚ
  eta : ℚ
  k : ℕ
  D : ℕ
  B : ℕ
  W : ℕ

structure Point (n m : ℕ) where
  scale : ℚ
  demand : Fin n → ℚ
  total : Fin m → ℚ

variable {n m L D d w l r j : ℕ}

namespace Data
variable (p : Data n m L) (a : Point n m)

def G := storedGraph p.graph
def mask (n : ℕ) := Vector.replicate n false
def caps := fun i => a.scale * p.base i
def box : BoxData ℚ m := ⟨p.caps a,p.caps a⟩
def config : Header :=
  (encode p.eta,p.k,2^p.W,2^(gridWidth p.D (m*(2*2^p.B))),p.D)
def input : Input :=
  ((ProgressWords.raw p.G p.rows (mask n),List.ofFn (encode ∘ a.demand)),
    List.ofFn (encode ∘ p.base),p.config,encode a.scale,List.ofFn (encode ∘ a.total))

def directed : RouteCall ℚ n m := routingM p.G p.rows p.k
def contract := contractM p.directed p.base a.scale p.eta a.demand
def call := p.directed a.demand (p.box a) (p.caps a) (mask n) p.eta
def job := RoutingWords.extend p.G p.rows (mask n) a.demand (p.box a) (p.caps a)
  p.eta p.D p.B p.W

def request := DynamicRoute.input p.G p.rows (mask n) a.demand (p.box a) (p.caps a)
  p.eta p.D p.B p.W p.k
def reply := DynamicRoute.result (p.request a)
def start (j : ℕ) : Loop.State := (p.input a,j,0)

end Data

structure Valid (p : Data n m L) (l r : ℕ) : Prop where
  grid : GridSize p.B p.D
  eta : RatWidth p.B p.eta
  vertices : n ≤ 2^l
  edges : m ≤ 2^l
  rounds : p.k ≤ 2^l
  shape : ∀ S, Trace.Shape (p.rows.extend p.G S) l r
  space : 4*p.B+6 ≤ p.W
  solver : RoutingWords.wordBits p.B l p.B p.B r p.k ≤ p.W

structure Room (p : Data n m L) (a : Point n m) (D d w l j : ℕ) : Prop where
  scaled : Trace.Scaled D w p.base a.scale
  demand : Trace.Cells D w a.demand
  total : Trace.Cells D w a.total
  grid : GridSize d D
  divides : D * Grid.factor p.k ^ j ∣ p.D
  denominator : d + (1+l)*j ≤ p.B
  magnitude : Trace.corrBits l w j ≤ p.B

end BlockFlow.Impl.Fair.CorrectionWords
