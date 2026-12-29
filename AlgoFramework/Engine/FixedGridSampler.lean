import Engine.FixedGridStorage
import Engine.NaturalMassForest

/-!
# Shared two-level integer sampler

The top tree is mutable. Each compact static column tree has a
descriptor in a shared forest and a contiguous block-key interval.
A draw descends the top tree once, and at most one column tree.
The forest and block-key table remain in indexed storage throughout.
The resulting option is a price index, a block index shifted by the
price count, or the idle sentinel equal to their total count.
-/

namespace Engine.FixedGrid.Storage
open Engine.NaturalMassTree

/-- Block-key start, support count, heap base, height, padded count. -/
abbrev ColumnSpan := Nat × Nat × Nat × Nat × Nat

/-- Static column descriptors, block keys, and shared heap forest. -/
abbrev SamplerTables := List ColumnSpan × List Nat × List Nat

abbrev TopTree := Nat × Nat × List Nat

/-- Squared-grid top cap, draw alphabet size, public column height cap. -/
abbrev SamplerParams := Nat × Nat × Nat

/-- Price and block counts, tables, selected column, alphabet size,
second draw and height cap. -/
abbrev ColumnRequest := (Nat × Nat) × SamplerTables × Nat × Nat × Nat × Nat

/-- Prepare the descriptor before descent. -/
abbrev ColumnFrame := (Nat × Nat) × List Nat × List Nat × ColumnSpan × Nat × Nat × Nat
abbrev ColumnReplyFrame := (Nat × Nat) × List Nat × ColumnSpan

def columnSpan (s : SamplerTables) (j : Nat) : ColumnSpan := s.1.getD j default

def columnFrame (x : ColumnRequest) : ColumnFrame :=
  (x.1,x.2.1.2.1,x.2.1.2.2,columnSpan x.2.1 x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2)

def columnSegment (x : ColumnFrame) : Forest.Segment :=
  (x.2.2.1,x.2.2.2.1.2.2.1,2*x.2.2.2.1.2.2.2.2)

def columnForestInput (x : ColumnFrame) : Forest.Request :=
  let sp := x.2.2.2.1
  let seg := columnSegment x
  (min sp.2.2.2.1 x.2.2.2.2.2.2,sp.2.2.2.2,seg,Forest.readAt seg 1,
    x.2.2.2.2.1,x.2.2.2.2.2.1)

def columnReplyFrame (x : ColumnFrame) : ColumnReplyFrame :=
  (x.1,x.2.1,x.2.2.2.1)

def columnFinish (x : ColumnReplyFrame) (l : Nat) : Nat :=
  let p := x.1.1
  let q := x.1.2
  let sp := x.2.2
  if l<sp.2.1 ∧ l<sp.2.2.2.2 then
    let k := read x.2.1 (sp.1+l)
    if k<q then p+k else p+q
  else p+q

def columnPick (x : ColumnRequest) : Nat :=
  let frame := columnFrame x
  columnFinish (columnReplyFrame frame) (Forest.selectAt (columnForestInput frame))

/-- Keep only the key table and descriptor across the forest query,
so its immutable heap does not need to appear in the reply frame. -/
def columnPlan : Algorithm columnPick :=
  (((Forest.selectAtPlan.first ColumnReplyFrame).prepare (fun x : ColumnFrame =>
    (columnForestInput x,columnReplyFrame x))).map
      (fun z => columnFinish z.2 z.1)).prepare columnFrame

def columnWork (x : ColumnRequest) : Nat := 2*x.2.2.2.2.2+9

theorem columnPlan_cost_le (x : ColumnRequest) : columnPlan.cost x ≤ columnWork x := by
  let frame := columnFrame x
  have h := Forest.selectAtPlan_cost_le (columnForestInput frame)
  have hh : (columnForestInput frame).1 ≤ x.2.2.2.2.2 := min_le_right _ _
  change 1+(1+Forest.selectAtPlan.cost (columnForestInput frame)+1)≤_
  unfold Forest.selectAtWork at h
  unfold columnWork
  omega

/-- Dimensions, column forest, current top heap, public controls, draws. -/
abbrev SampleInput := (Nat × Nat) × SamplerTables × TopTree × SamplerParams × (Nat × Nat)
abbrev TopReplyFrame := (Nat × Nat) × SamplerTables × SamplerParams × Nat

def topInput (x : SampleInput) : Engine.NaturalMassTree.Input :=
  (x.2.2.1.1,x.2.2.1.2.1,x.2.2.1.2.2,x.2.2.2.1.1,x.2.2.2.1.2.1,x.2.2.2.2.1)

def topReplyFrame (x : SampleInput) : TopReplyFrame :=
  (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.2)

def optionCount (x : TopReplyFrame) : Nat := x.1.1+x.1.2

def secondRequest (x : Nat × TopReplyFrame) : ColumnRequest :=
  let a := x.2
  (a.1,a.2.1,x.1-optionCount a,a.2.2.1.2.1,a.2.2.2,a.2.2.1.2.2)

def finishPick (x : Nat × TopReplyFrame) : Nat :=
  if x.1<optionCount x.2 then x.1
  else if x.1<optionCount x.2+x.2.1.1 then columnPick (secondRequest x)
  else optionCount x.2

def sample (x : SampleInput) : Nat := finishPick (select (topInput x),topReplyFrame x)

def finishPlan : Algorithm finishPick :=
  Algorithm.branch (fun x : Nat × TopReplyFrame => x.1<optionCount x.2)
    (Algorithm.act Prod.fst)
    (Algorithm.branch (fun x : Nat × TopReplyFrame => x.1<optionCount x.2+x.2.1.1)
      (columnPlan.prepare secondRequest)
      (Algorithm.act (fun x : Nat × TopReplyFrame => optionCount x.2)))

theorem finishPlan_cost_le (x : Nat × TopReplyFrame) :
    finishPlan.cost x ≤ 2*x.2.2.2.1.2.2+12 := by
  have h := columnPlan_cost_le (secondRequest x)
  change columnPlan.cost (secondRequest x) ≤ 2*x.2.2.2.1.2.2+9 at h
  change 1+max 1 (1+max (1+columnPlan.cost (secondRequest x)) 1)≤_
  omega

/-- One top descent and at most one indexed forest descent. -/
def samplePlan : Algorithm sample :=
  ((selectPlan.first TopReplyFrame).prepare (fun x : SampleInput =>
    (topInput x,topReplyFrame x))).thenDo finishPlan

def sampleWork (x : SampleInput) : Nat := 2*x.2.2.1.1+2*x.2.2.2.1.2.2+19

theorem samplePlan_cost_le (x : SampleInput) : samplePlan.cost x ≤ sampleWork x := by
  have h₁ := selectPlan_cost_le (topInput x)
  have h₂ := finishPlan_cost_le (select (topInput x),topReplyFrame x)
  change selectPlan.cost (topInput x) ≤ 2*x.2.2.1.1+6 at h₁
  change finishPlan.cost (select (topInput x),topReplyFrame x) ≤ 2*x.2.2.2.1.2.2+12 at h₂
  change 1+selectPlan.cost (topInput x)+finishPlan.cost (select (topInput x),topReplyFrame x)≤_
  unfold sampleWork
  omega

theorem sampleSolves : samplePlan.kernel.Solves (fun x y => y=sample x) sampleWork :=
  samplePlan.correct.bound samplePlan_cost_le

end Engine.FixedGrid.Storage
