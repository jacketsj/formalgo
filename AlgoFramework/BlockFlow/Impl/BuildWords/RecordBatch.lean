import Engine.RationalNormalizeBatch
import Engine.RationalRatioAbsBatch
import Engine.RationalNegation
import Engine.Library.FlatRuns.ExpandCorrect

/-! Construct the original dual-table insertion stream in fixed
records. Crossing events follow their oriented cut CSR order, then
flow-to-load entries and singleton loads. The rational ratio batch
receives raw numerator/denominator words and returns each value and
absolute value. Row/column/block indices are retained separately. -/

namespace BlockFlow.Impl.BuildWords.RecordBatch
open Engine Engine.RationalWords Engine.Library Engine.Library.FlatRuns

abbrev CSR := List Nat × List Nat
abbrev Meta := Nat × Nat × Nat
abbrev Record := Meta × RatioAbsBatch.Result
/-- Cap, original edge count, cut count, oriented crossing CSR,
half primal table, normalized columns, flow groups and load blocks. -/
abbrev Input := Nat × Nat × Nat × CSR × List Words × List NormalizeBatch.Result × List Nat × List Nat
abbrev Frame := Nat × Nat × Nat × List Nat × List Words × List NormalizeBatch.Result × List Nat × List Nat
abbrev Saved := Nat × Nat × Nat × List Words × List NormalizeBatch.Result × List Nat × List Nat
abbrev Output := List NormalizeBatch.Result × List Record

def tagBase (m : Nat) : Nat := 4*m+1

def rowQueries (x : Input) : List (Nat × Nat) :=
  (List.range x.2.2.2.1.1.length).map (fun i => (i,i))

def expandInput (x : Input) : Expand.Input := (tagBase x.2.1,x.2.2.2.1,rowQueries x)

def expanded (x : Input) : Frame :=
  (x.1,x.2.1,x.2.2.1,Expand.output (expandInput x),x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2)

def expandPlan : Algorithm expanded :=
  (Algorithm.fillRows (fun x : Input => x.2.2.2.1.1.length) (fun _ i => (i,i))).thenDo
    (((Expand.plan.first Saved).prepare (fun z : Input × List (Nat × Nat) =>
      ((tagBase z.1.2.1,z.1.2.2.2.1,z.2),
        z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.2))).map
          (fun z => (z.2.1,z.2.2.1,z.2.2.2.1,z.1,z.2.2.2.2)))

def crossingCount (x : Frame) : Nat := x.2.2.2.1.length
def groupCount (x : Frame) : Nat := x.2.2.2.2.2.2.2.length
def count (x : Frame) : Nat := crossingCount x+x.2.1+groupCount x

def cutKey (x : Frame) (i : Nat) : Nat := Coordinates.read x.2.2.2.1 i

def cutMeta (x : Frame) (k : Nat) : Meta :=
  let t := k%tagBase x.2.1
  (t/2,k/tagBase x.2.1,t/2)

def recordMeta (x : Frame) (i : Nat) : Meta :=
  if i<crossingCount x then cutMeta x (cutKey x i)
  else
    let e := i-crossingCount x
    if e<x.2.1 then (e,x.2.2.1+Coordinates.read x.2.2.2.2.2.2.1 e,e)
    else
      let j := e-x.2.1
      (2*x.2.1+j,x.2.2.1+j,2*x.2.1+Coordinates.read x.2.2.2.2.2.2.2 j)

def columnDen (x : Frame) (j : Nat) : Words :=
  (x.2.2.2.2.2.1[j]?).getD (0,zero,zero) |>.2.1

def half (x : Frame) (i : Nat) : Words := (x.2.2.2.2.1[i]?).getD zero

def ratio (x : Frame) (i : Nat) : RatioAbsBatch.Row :=
  if i<crossingCount x then
    let k := cutKey x i
    let t := k%tagBase x.2.1
    (if t%2=0 then negateWord (half x (t/2)) else half x (t/2),columnDen x (k/tagBase x.2.1))
  else
    let e := i-crossingCount x
    if e<x.2.1 then
      (negateWord (half x e),columnDen x (x.2.2.1+Coordinates.read x.2.2.2.2.2.2.1 e))
    else (((1,0),4),((1,0),1))

def metas (x : Frame) : List Meta := (List.range (count x)).map (recordMeta x)
def ratios (x : Frame) : List RatioAbsBatch.Row := (List.range (count x)).map (ratio x)

abbrev BatchSaved := List Meta × List NormalizeBatch.Result
abbrev Prepared := RatioAbsBatch.Env × BatchSaved
abbrev Evaluated := RatioAbsBatch.Output × BatchSaved

def prepare (x : Frame) : Prepared :=
  ((x.1,0,count x,ratios x),metas x,x.2.2.2.2.2.1)

def preparePlan : Algorithm prepare :=
  ((Algorithm.fillRows count recordMeta).thenDo (Algorithm.fillRows (fun z : Frame × List Meta => count z.1)
    (fun z i => ratio z.1 i))).map (fun z =>
      ((z.1.1.1,0,count z.1.1,z.2),z.1.2,z.1.1.2.2.2.2.2.1))

def evaluate (x : Frame) : Evaluated :=
  (RatioAbsBatch.build (prepare x).1,(prepare x).2)

def evalPlan : Algorithm evaluate := preparePlan.thenDo (RatioAbsBatch.plan.first BatchSaved)

def record (z : Evaluated) (i : Nat) : Record :=
  (Coordinates.read z.2.1 i,Coordinates.read z.1.2.2 i)

def records (z : Evaluated) : List Record := (List.range z.2.1.length).map (record z)

def finish (z : Evaluated) : Output := (z.2.2,records z)

def finishPlan : Algorithm finish :=
  (Algorithm.fillRows (fun z : Evaluated => z.2.1.length) record).map
    (fun z => (z.1.2.2,z.2))

def output (x : Input) : Output := finish (evaluate (expanded x))

def plan : Algorithm output := (expandPlan.thenDo evalPlan).thenDo finishPlan

theorem solves : plan.kernel.Solves (fun x y => y=output x) plan.cost := plan.correct

end BlockFlow.Impl.BuildWords.RecordBatch
