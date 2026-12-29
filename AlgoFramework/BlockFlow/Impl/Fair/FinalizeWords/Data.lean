import BlockFlow.Impl.Fair.FinalizeWords.Word
import BlockFlow.Impl.Fair.FinalizeWords.BalanceExact
import BlockFlow.Impl.Fair.FinalizeWords.RescaleExact
import BlockFlow.Impl.Fair.CorrectionWords.FullMachine

/-! # Numerical and graph inputs for finalizing an iteration

The input grid already covers the elapsed outer calls. Reserve one
factor for the initial scale and one for each remaining contraction.
The resulting denominator is also used by the first balance scan.
-/

namespace BlockFlow.Impl.Fair.FinalizeWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open CMGPrep.EndpointCells

structure Data (n m L : ℕ) where
  graph : Euler.Input n m
  rows : RowData n m L
  base : Fin m → ℚ
  s : Fin n
  t : Fin n
  ε : ℚ
  q : ℚ
  k : ℕ
  D : ℕ
  B : ℕ
  W : ℕ

variable {n m L d w l r : ℕ}

namespace Data
variable (p : Data n m L) (t : Postorder n m) (a : IterationData ℚ n m)

def G := storedGraph p.graph
def depth (m : ℕ) := Nat.clog 2 m
def seedGrid := p.D*(p.ε.den*24)
def common := p.seedGrid*Grid.factor p.k^depth m
def corr : CorrectionWords.Data n m L :=
  ⟨p.graph,p.rows,p.base,1/(2*p.q),p.k,p.common,p.B,p.W⟩
def point (b : Fin n → ℚ) : CorrectionWords.Point n m := ⟨p.ε/24,b,0⟩

def source := finalizeM p.graph t p.base p.corr.directed p.s p.t p.ε p.q a
def target := BalancePass.demand p.s p.t a.value
def residual := remainderM p.G (p.target a) a.flow

def config : Config := ((2^p.W,encode p.ε,encode p.q),p.k,p.common,depth m)
def side : Side :=
  (p.config,(ProgressWords.raw p.G p.rows (CorrectionWords.Data.mask n)).2,
    CorrectionWords.Leaf.order t,List.ofFn (encode ∘ p.base))
def input : Input :=
  (BalancePass.input p.G p.s p.t a.value a.flow p.common p.B p.W,p.side t)

def held : Held := ((2^p.W,encode p.ε),List.ofFn (encode ∘ a.flow))
def prepared (b : Fin n → ℚ) : Ready :=
  (CorrectionWords.Full.input t p.corr (p.point b) (depth m),p.held a)

end Data

structure Valid (p : Data n m L) (a : IterationData ℚ n m) (d w l r : ℕ) : Prop where
  epsilon : RatWidth l p.ε
  quality : RatWidth l p.q
  capacity : Trace.Cells p.D w p.base
  state : Trace.State p.D w a
  grid : GridSize d p.D
  vertices : n ≤ 2^l
  edges : m ≤ 2^l
  rounds : p.k ≤ 2^l
  shape : ∀ S, Trace.Shape (p.rows.extend p.G S) l r
  denominator : d+(l+5)+(1+l)*Data.depth m ≤ p.B
  magnitude : Trace.finalBits l w (Data.depth m) ≤ p.B
  space : 4*p.B+6 ≤ p.W
  solver : RoutingWords.wordBits p.B l p.B p.B r p.k ≤ p.W

end BlockFlow.Impl.Fair.FinalizeWords
