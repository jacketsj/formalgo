import BlockFlow.Impl.Finite.ReadoutWords.Pipeline

/-! Raw primitive interface for the complete outer array readout.
All arrays carried by this interface are authoritative data; the
physical transformations below consume their actual lengths.
No indexed Lean function over a variable-size domain is needed
by the readout kernel. -/

namespace BlockFlow.Impl.Finite.Outer.ReadoutWords
open Engine Engine.FixedGrid Engine.Library.FlatRuns BlockFlow.Impl BlockFlow.Impl.Settings

/-- Packed cuts and incidence, primal batch, outer and solver
scales and fraction fields, head indices, split numerators,
load denominators, old prices and observed price coordinates. -/
abbrev Input := CutEventsWords.Input × PrimalWords.Input ×
  (ℕ × ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × List Parts × List Parts

def events (x : Input) := x.1
def primal (x : Input) := x.2.1
def S (x : Input) := x.2.2.1.1
def N (x : Input) := x.2.2.1.2.1
def an (x : Input) := x.2.2.1.2.2.1
def ad (x : Input) := x.2.2.1.2.2.2
def heads (x : Input) := x.2.2.2.1
def splitNums (x : Input) := x.2.2.2.2.1
def loadDenoms (x : Input) := x.2.2.2.2.2.1
def oldPrices (x : Input) := x.2.2.2.2.2.2.1
def priceCoords (x : Input) := x.2.2.2.2.2.2.2

def boundaryInput (x : Input) (ks : List ℕ) : WeightedRows.Input :=
  (CutEventsWords.edgeBase (events x),CutEventsWords.cutCount (events x),ks,splitNums x)

def cutInput (x : Input) (ws : List ℕ) : PriceWords.Input :=
  ((S x,N x,an x,ad x,0),ws,priceCoords x)

def loadInput (x : Input) : PriceWords.Input :=
  ((S x,N x,an x,ad x,CutEventsWords.cutCount (events x)),loadDenoms x,priceCoords x)

def potentialInput (x : Input) (qs : List (ℕ × ℕ)) (cs : List Parts) : PotentialWords.Input :=
  (CutEventsWords.vertices (events x)+CutEventsWords.edges (events x),qs,cs)

def finishInput (x : Input) (P Q : List Parts) : FinishPrices.Input :=
  ((CutEventsWords.vertices (events x),CutEventsWords.edges (events x)),heads x,oldPrices x,P,Q)

def crossKeys (x : Input) := CutEventsWords.crossingKeys (events x)
def uniqueQueries (x : Input) := CutEventsWords.eventQueries (events x)
def boundary (x : Input) := WeightedRows.output (boundaryInput x (crossKeys x))
def cutCoeffs (x : Input) := PriceWords.output (cutInput x (boundary x))
def potentials (x : Input) := PotentialWords.output (potentialInput x (uniqueQueries x) (cutCoeffs x))
def loadCoeffs (x : Input) := PriceWords.output (loadInput x)

def output (x : Input) : List ℕ × List Parts :=
  (PrimalWords.output (primal x),FinishPrices.output (finishInput x (potentials x) (loadCoeffs x)))

variable {n m J L K : ℕ} {V : Type}

/-- Exact raw interface for the stored point and observed
solver coordinates. Physical packing of the original input
arrays and sparse tables is a separate source operation. -/
def sourceInput (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) : Input :=
  (CutEventsWords.sourceInput x,primalWordsInput p N h r,
    (S,N,(α*h).num,(α*h).den),List.ofFn (fun e => (x.head e).val),List.ofFn p.splitNum,
    List.ofFn (fun j : Fin J => 4*p.load[j.val]),List.ofFn (priceRead p),List.ofFn v)

-- Sketch: Both array outputs use the identical retained inputs
-- and exact sparse array transformations. The source cut count
-- is the actual member table's row count.
theorem source_output (x : IpmIn V n m J L K) (p : PointData n m J)
    (S N : ℕ) (α h : Fraction) (r : Fin (m+(m+J)) → Parts) (v : Fin (L+J) → Parts) :
    output (sourceInput x p S N α h r v)=sparseUpdateWords x p S N α h r v := by
  have hL : CutEventsWords.cutCount (CutEventsWords.sourceInput x)=L := by
    rw [CutEventsWords.sourceInput_rep]
    simp [CutEventsWords.pack,CutEventsWords.sourceMembers,CutEventsWords.cutCount]
  unfold output sparseUpdateWords sparsePriceWordsInput finishWordsInput
  unfold potentials loadCoeffs cutCoeffs boundary crossKeys uniqueQueries
  unfold finishInput potentialInput loadInput cutInput boundaryInput sourceInput
  simp only [events,primal,heads,oldPrices,loadDenoms,priceCoords,splitNums,
    ReadoutWords.S,ReadoutWords.N,an,ad,hL,sparseCutWordsInput,
    loadPriceWordsInput,boundaryWordsInput]
  rfl

end BlockFlow.Impl.Finite.Outer.ReadoutWords
