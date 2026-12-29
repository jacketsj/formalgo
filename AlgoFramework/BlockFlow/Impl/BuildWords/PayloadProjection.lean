import BlockFlow.Impl.BuildWords.StoragePrefix
import BlockFlow.Impl.BuildWords.CoefficientBatch
import BlockFlow.Impl.Finite.Serialization.PayloadWordsData

/-! Materialize the exact raw finite serializer input directly from
the shared entry table, its two sparse index views, and the guarded
column prefixes. One indexed fill per output array suffices. For a
column occurrence at flat position i and column j, the preceding
prefix is at position i+j because every earlier column contributes
one extra initial prefix. No prefix subtraction or coefficient
multiplication is performed here. -/

namespace BlockFlow.Impl.BuildWords.PayloadProjection
open Engine Engine.RationalWords Engine.Library BlockFlow.Impl.Finite.Serialization
open MachineKit.Control

/-- Prefix storage, normalized offset words, coordinate coefficient
words, and the block-to-coordinate index map. -/
abbrev Input := StoragePrefix.Output × List NormalizeBatch.Result × List CoefficientTape.Result × List Nat
abbrev Output := Nat × PayloadWords.Raw

def store (x : Input) := x.1.1
def q (x : Input) := (store x).1.1
def p (x : Input) := (store x).1.2.1
def rowTable (x : Input) := (store x).2.1
def colTable (x : Input) := (store x).2.2
def prefixTable (x : Input) := x.1.2.2
def record (x : Input) (i : Nat) := RecordStorage.record (store x).1 i
def rowCells (x : Input) := (rowTable x).2.length
def colCells (x : Input) := (colTable x).2.length

def rowLength (x : Input) (i : Nat) := Segments.size (rowTable x) i
def colLength (x : Input) (i : Nat) := Segments.size (colTable x) i

def rowEntry (x : Input) (i : Nat) : PayloadWords.RowEntry :=
  let r := record x (Coordinates.read (rowTable x).2 i)
  (r.1.2.1,r.2.2.1)

def colRecord (x : Input) (i : Nat) := record x (Coordinates.read (colTable x).2 i)
def colBlock (x : Input) (i : Nat) := (colRecord x i).1.2.2

def adjacent (x : Input) (i : Nat) : PayloadWords.Prefix :=
  let j := (colRecord x i).1.2.1
  (Coordinates.read (prefixTable x).2 (i+j+1),Coordinates.read (prefixTable x).2 (i+j))

def offset (x : Input) (j : Nat) : Words := (Coordinates.read x.2.1 j).2.2

def coefficient (x : Input) (i : Nat) : PayloadWords.BlockEntry :=
  let c := Coordinates.read x.2.2.2 i
  let r := Coordinates.read x.2.2.1 c
  (c,r.2.1,r.2.2.1,r.2.2.2.1)

abbrev Columns := PayloadWords.ColumnsRaw × List Words
abbrev Rows := PayloadWords.RowsRaw
abbrev Blocks := List PayloadWords.BlockEntry

def columns (x : Input) : Columns :=
  ((q x,(List.range (p x)).map (colLength x),
    (List.range (colCells x)).map (colBlock x),(List.range (colCells x)).map (adjacent x)),
    (List.range (p x)).map (offset x))

def columnsPlan : Algorithm (fun x => (x,columns x)) :=
  (((Algorithm.fillRows p colLength).thenDo
    (Algorithm.fillRows (fun z : Input × List Nat => colCells z.1) (fun z i => colBlock z.1 i))).thenDo
    (Algorithm.fillRows (fun z : (Input × List Nat) × List Nat => colCells z.1.1)
      (fun z i => adjacent z.1.1 i))).thenDo
    (Algorithm.fillRows (fun z : ((Input × List Nat) × List Nat) × List PayloadWords.Prefix => p z.1.1.1)
      (fun z j => offset z.1.1.1 j)) |>.map
        (fun z => (z.1.1.1.1,((q z.1.1.1.1,z.1.1.1.2,z.1.1.2,z.1.2),z.2)))

def rows (x : Input) : Rows :=
  ((List.range (q x)).map (rowLength x),(List.range (rowCells x)).map (rowEntry x))

def rowsPlan : Algorithm (fun x => (x,rows x)) :=
  ((Algorithm.fillRows q rowLength).thenDo
    (Algorithm.fillRows (fun z : Input × List Nat => rowCells z.1) (fun z i => rowEntry z.1 i))).map
      (fun z => (z.1.1,z.1.2,z.2))

def blocks (x : Input) : Blocks := (List.range (q x)).map (coefficient x)
def blocksPlan : Algorithm (fun x => (x,blocks x)) := Algorithm.fillRows q coefficient

def flagCount (x : Input) := (store x).1.2.2.2.length+x.2.1.length+x.2.2.1.length

def flag (x : Input) (i : Nat) :=
  let n := (store x).1.2.2.2.length
  if i<n then (record x i).2.1 else
    if i-n<x.2.1.length then (Coordinates.read x.2.1 (i-n)).1
    else (Coordinates.read x.2.2.1 (i-n-x.2.1.length)).1

def good (x : Input) := (List.range (flagCount x)).foldl (fun a i => min a (flag x i)) x.1.2.1

def flagsPlan : Algorithm (fun x => (x,good x)) :=
  (Algorithm.rangeFoldKeeping (fun x a i => min a (flag x i))).prepare
    (fun x : Input => (flagCount x,x,x.1.2.1))

def output (x : Input) : Output := (good x,(columns x).1,(columns x).2,rows x,blocks x)

def plan : Algorithm output :=
  (((flagsPlan.thenDo (columnsPlan.first Nat)).thenDo
    ((rowsPlan.first (Columns × Nat)).prepare
      (fun z : (Input × Columns) × Nat => (z.1.1,z.1.2,z.2)))).thenDo
    ((blocksPlan.first (Rows × Columns × Nat)).prepare
      (fun z : (Input × Rows) × Columns × Nat => (z.1.1,z.1.2,z.2)))).map
      (fun z => (z.2.2.2,z.2.2.1.1,z.2.2.1.2,z.2.1,z.1.2))

def work (x : Input) : Nat := 2*flagCount x+9*p x+6*q x+6*colCells x+3*rowCells x+50

theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have hf : flagsPlan.cost x=1+(2*flagCount x+3+1) := rfl
  unfold plan columnsPlan rowsPlan blocksPlan
  simp only [Algorithm.thenDo,Algorithm.prepare,Algorithm.first,Algorithm.map,
    Algorithm.act,Algorithm.fillRows]
  rw [hf]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

end BlockFlow.Impl.BuildWords.PayloadProjection
