import Engine.FixedGridBlockTransition
import Engine.Tabulate
import Engine.Coordinates

/-!
# Indexed storage for finite sparse block arithmetic

A row header stores a coordinate, contiguous nonzero row interval,
and two static scalar numerators. The column metadata and evolving
column records reside in separate fixed-width arrays. A selected block
gathers only its stored row records, reading one current price and
cache per entry. The compiler allocates just the selected row buffer.
The statically supplied arrays contain primitive coefficients and
scalar parameters, with no pre-evaluated response or rate.
-/

namespace Engine.FixedGrid.Storage

/-- Primal coordinate, start and count of the contiguous row, F(0), B. -/
abbrev Block := Nat × Nat × Nat × Parts × Parts

/-- Column index and signed grid coefficient. -/
abbrev Entry := Nat × Parts

/-- Static price offset and sum of rounded coefficient magnitudes. -/
abbrev Column := Parts × Nat

/-- Current price and its exact cached column totals. -/
abbrev ColumnState := Parts × Dot.Totals

/-- Immutable block, sparse row and column tables. -/
abbrev Static := List Block × List Entry × List Column

/-- Shared dynamic primal, column state and stopping-norm numerator. -/
abbrev Dynamic := List Parts × List ColumnState × Nat

/-- Grid, μ, price inverse and numerator caps, h, root cap, up/down
budgets and bisection count. -/
abbrev Params := Nat × Parts × Nat × Nat × Parts × Nat × Nat × Nat × Nat

/-- Use a total indexed read, as for the generic stored coordinates. -/
abbrev read {A : Type} [Inhabited A] := @Coordinates.read A _

def blockAt (s : Static) (i : Nat) : Block := read s.1 i

/-- A malformed header cannot request records outside the sparse table.
For a valid interval this is its stored length. -/
def rowCount (s : Static) (i : Nat) : Nat :=
  min (blockAt s i).2.2.1 (s.2.1.length - (blockAt s i).2.1)

/-- Combine one already fetched sparse entry with the two column records. -/
def observed (e : Entry) (c : Column) (z : ColumnState) : Updates.Row :=
  (e.1,e.2,z.1,c.1,c.2,z.2)

def rowAt (s : Static) (t : Dynamic) (a : Nat) : Updates.Row :=
  let e := read s.2.1 a
  observed e (read s.2.2 e.1) (read t.2.1 e.1)

abbrev BlockRequest := Static × Params × Dynamic × Nat

def gatherRow (x : BlockRequest) (l : Nat) : Updates.Row :=
  rowAt x.1 x.2.2.1 ((blockAt x.1 x.2.2.2).2.1+l)

def controls (p : Params) (b : Block) (r : Parts) : BlockTransition.Controls :=
  ((p.1,r,b.2.2.2.1,p.2.1),p.2.2.1,p.2.2.2.1,b.2.2.2.2,
    p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2)

def gatherControls (x : BlockRequest) : BlockTransition.Controls :=
  let b := blockAt x.1 x.2.2.2
  controls x.2.1 b (read x.2.2.1.1 b.1)

def gather (x : BlockRequest) : BlockTransition.Input :=
  ((List.range (rowCount x.1 x.2.2.2)).map (gatherRow x),gatherControls x)

/-- Read the header before allocating the local row buffer.
Separate the constant controls from the smaller row traversal frame. -/
abbrev GatherHeader := Block × Params × List Parts × List Entry × List Column × List ColumnState
abbrev GatherFrame := Nat × Nat × List Entry × List Column × List ColumnState

def gatherHeader (x : BlockRequest) : GatherHeader :=
  (blockAt x.1 x.2.2.2,x.2.1,x.2.2.1.1,x.1.2.1,x.1.2.2,x.2.2.1.2.1)

def gatherFrame (x : GatherHeader) : GatherFrame × BlockTransition.Controls :=
  ((x.1.2.1,min x.1.2.2.1 (x.2.2.2.1.length-x.1.2.1),
    x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2),
    controls x.2.1 x.1 (read x.2.2.1 x.1.1))

def frameRow (x : GatherFrame) (l : Nat) : Updates.Row :=
  let e := read x.2.2.1 (x.1+l)
  observed e (read x.2.2.2.1 e.1) (read x.2.2.2.2 e.1)

/-- Bind the sparse entry before reading its two column records. -/
def rowPlan : Algorithm (fun z : GatherFrame × Nat => frameRow z.1 z.2) :=
  (Algorithm.act (fun z : GatherFrame × Nat =>
    (read z.1.2.2.1 (z.1.1+z.2),z.1.2.2.2))).map
    (fun z => observed z.1 (read z.2.1 z.1.1) (read z.2.2 z.1.1))

/-- The allocated output has one entry per selected nonzero record.
Each fill is a fixed-width indexed read and tuple assembly. -/
def gatherPlan : Algorithm gather :=
  (((Algorithm.tabulate (fun x : GatherFrame => x.2.1) frameRow rowPlan).first
    BlockTransition.Controls).prepare gatherFrame).prepare gatherHeader

def gatherWork (x : BlockRequest) : Nat := 8*rowCount x.1 x.2.2.2+7

theorem gatherPlan_cost_le (x : BlockRequest) : gatherPlan.cost x ≤ gatherWork x := by
  change 1+(1+(((List.range (rowCount x.1 x.2.2.2)).map (fun _ => (2+5 : Nat))).sum+
    rowCount x.1 x.2.2.2+5))≤_
  rw [List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.cast_id]
  unfold gatherWork
  omega

theorem gatherSolves : gatherPlan.kernel.Solves (fun x y => y=gather x) gatherWork :=
  gatherPlan.correct.bound gatherPlan_cost_le

@[simp] theorem gather_length (x : BlockRequest) :
    (gather x).1.length = rowCount x.1 x.2.2.2 := by
  simp [gather]

/-- A single price prediction uses the same retained column record. -/
abbrev PriceRequest := Static × Params × Dynamic × Nat

def priceInput (x : PriceRequest) : Updates.PriceInput :=
  let j := x.2.2.2
  let p := x.2.1
  let c := read x.1.2.2 j
  let z := read x.2.2.1.2.1 j
  (j,(p.2.2.1,(p.1,z.1,c.1,p.2.1),z.2),c.2)

end Engine.FixedGrid.Storage
