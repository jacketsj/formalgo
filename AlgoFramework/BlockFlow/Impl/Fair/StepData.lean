import BlockFlow.Impl.Fair.StepWord
import BlockFlow.Impl.Fair.DynamicMachine
import BlockFlow.Impl.Fair.TargetExact
import BlockFlow.Impl.Fair.ResidualPrepExact
import BlockFlow.Impl.Fair.AdvanceExact
import BlockFlow.Impl.Fair.Iteration

/-! # A common physical configuration for every residual step

The fixed denominator is a multiple of each incoming denominator.
Only the numerical bounds vary with the number of completed steps.
The physical driver does not receive a per-step precision oracle.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop

structure Data (n m L : ℕ) where
  graph : Digraph n m
  rows : RowData n m L
  base : Fin m → ℚ
  s : Fin n
  t : Fin n
  theta : ℚ
  eta : ℚ
  k : ℕ
  D : ℕ
  B : ℕ
  W : ℕ

variable {n m L D d w l r : ℕ}

namespace Data
variable (p : Data n m L) (a : IterationData ℚ n m)

def config : Control :=
  (encode p.eta,p.k,2^(gridWidth (p.D*2) (m * (2 * 2^p.B))),p.D*2,p.s.val,p.t.val)

def input : Input :=
  (ResidualBoxWords.input p.graph a.cut p.base a.flow p.theta (2^p.W),
    (p.config,(ProgressWords.raw p.graph p.rows a.cut).2),encode a.value,a.count)

def box := ResidualBoxWords.model p.graph a.cut p.base a.flow p.theta
def residual := ResidualPrep.value p.graph a.cut p.base a.flow p.theta
def demand := TargetWords.demand p.s p.t (p.residual a)

def directed : RouteCall ℚ n m := routingM p.graph p.rows p.k
def source := stepM p.graph p.base p.s p.t p.theta p.eta p.directed a
def call := p.directed (p.demand a) (p.box a) p.base a.cut p.eta
def advance := AdvanceWords.advance p.graph a (p.box a) (p.residual a/2)

def job := RoutingWords.extend p.graph p.rows a.cut (p.demand a) (p.box a) p.base
  p.eta (p.D*2) p.B p.W

def request : DynamicRoute.Input :=
  DynamicRoute.input p.graph p.rows a.cut (p.demand a) (p.box a) p.base
    p.eta (p.D*2) p.B p.W p.k

def reply := DynamicRoute.result (p.request a)

def probed : Tested :=
  ((encode (p.residual a),List.ofFn (BoxWords.edge p.graph (p.box a)),(p.input a).1),
    (p.input a).2)

def saved : Static :=
  (encode p.theta,p.config,(p.input a).2.1.2,(p.input a).1.2.2.1.2,(p.input a).1.2.2.2.1)

def extra : Extra :=
  (((2^p.W,m,encode (p.residual a/2),List.ofFn (BoxWords.edge p.graph (p.box a))),
    AdvanceWords.active a),p.saved a)

end Data

structure Valid (p : Data n m L) (l r : ℕ) : Prop where
  grid : GridSize p.B p.D
  theta : RatWidth p.B p.theta
  eta : RatWidth p.B p.eta
  vertices : n ≤ 2^l
  edges : m ≤ 2^l
  rounds : p.k ≤ 2^l
  shape : ∀ S, Trace.Shape (p.rows.extend p.graph S) l r
  registers : Registers.width (p.B+p.B+1) 4 ≤ p.W
  space : 4*p.B+6 ≤ p.W
  solver : RoutingWords.wordBits (p.B+1) l p.B p.B r p.k ≤ p.W

structure Live (p : Data n m L) (a : IterationData ℚ n m) (D d w l : ℕ) : Prop where
  capacity : Trace.Cells D w p.base
  state : Trace.State D w a
  grid : GridSize d D
  divides : D ∣ p.D
  denominator : d + (1+l) ≤ p.B
  magnitude : w + Trace.advanceBits l ≤ p.B

end BlockFlow.Impl.Fair.StepWords
