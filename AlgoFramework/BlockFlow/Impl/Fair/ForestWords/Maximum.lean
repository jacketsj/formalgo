import Engine.Library.UnionFindWords.Kruskal
import Engine.Library.ForestWords.Retained
import Engine.RationalRankSortWord
import Engine.RationalNegation
import Engine.MapCalls
import MachineKit.Retain

/-! Physical maximum spanning forest. Stable sorting of the negated
capacity words feeds the actual ordered Kruskal scan. The selected
mask is used once by the existing oriented DFS; its parent and
postorder arrays are returned beside the unchanged endpoint table. -/
namespace BlockFlow.Impl.Fair.ForestWords.Maximum
open Engine Engine.Library Engine.RationalWords MachineKit.Control

abbrev Graph := ArcRowsWords.Input
abbrev Input := Graph × Rank.Sort.Input
abbrev Postorder := List Nat × List Nat
abbrev Output := Graph × Postorder

def sortInput (x : Input) : Rank.Sort.Input :=
  (x.2.1.map negateWord,x.2.2)
def ordered (x : Input) : UnionFindWords.Kruskal.Input :=
  (x.1,Rank.Sort.output (sortInput x))
def selected (x : Input) : Engine.Library.ForestWords.GraphInput :=
  UnionFindWords.Kruskal.output (ordered x)
def output (x : Input) : Output := (x.1,Engine.Library.ForestWords.graphOutput (selected x))

abbrev SortSaved := Nat × Graph
def negPlan : Algorithm (fun x : Input => (sortInput x,x.1)) :=
  (((Algorithm.mapItems negateWord (Algorithm.act negateWord)).first SortSaved).prepare
    (fun x : Input => (x.2.1,x.2.2,x.1))).map (fun z => ((z.1,z.2.1),z.2.2))

def orderedPlan : Algorithm ordered :=
  (negPlan.thenDo (Rank.Sort.plan.first Graph)).map Prod.swap
def forestPlan : Algorithm (fun x : Engine.Library.ForestWords.GraphInput =>
    (x.1,Engine.Library.ForestWords.graphOutput x)) :=
  Engine.Library.ForestWords.retainedGraphPlan.map (fun z => (z.1.1,z.2))
def plan : Algorithm output :=
  ((orderedPlan.thenDo UnionFindWords.Kruskal.plan).thenDo forestPlan).congr (fun _ => rfl)

def work (x : Input) : Nat :=
  2*x.2.1.length+6+Rank.Sort.work (sortInput x)+
    UnionFindWords.Kruskal.work (ordered x)+Engine.Library.ForestWords.graphWork (selected x)+2

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hn : negPlan.cost x=2*x.2.1.length+5 := by
    change 1+((x.2.1.map (fun _ => 1+1)).sum+3)+1=_
    simp [List.map_const',List.sum_replicate]
    omega
  have hr := Rank.Sort.plan_cost (sortInput x)
  have hk := UnionFindWords.Kruskal.plan_cost (ordered x)
  have hf := Engine.Library.ForestWords.retainedGraphPlan_cost (selected x)
  change negPlan.cost x+Rank.Sort.plan.cost (sortInput x)+1+
    UnionFindWords.Kruskal.plan.cost (ordered x)+
    (Engine.Library.ForestWords.retainedGraphPlan.cost (selected x)+1) ≤ _
  rw [hn]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

theorem order_length (x : Input) : (ordered x).2.length=x.2.1.length := by
  have h := (Radix.order_perm Rank.Sort.len Rank.Sort.bound Rank.Sort.value
    (Rank.Sort.table (sortInput x))).length_eq
  simpa [ordered,Rank.Sort.output,Rank.Sort.len,Rank.Sort.table,sortInput] using h

set_option synthInstance.maxSize 8192 in
instance : Growth work := by
  unfold work UnionFindWords.Kruskal.work UnionFindWords.Kruskal.n
    UnionFindWords.Kruskal.m UnionFindWords.Kruskal.limit
  simp only [order_length]
  -- Both graph phases preserve the original endpoint table.
  change Growth (fun x : Input => 2*x.2.1.length+6+Rank.Sort.work (sortInput x)+
    (4*x.1.1+x.1.2.1+2*(x.1.1.log2+1)+20+
      (2*(x.1.1.log2+1)+13)*x.2.1.length)+
      (ArcRowsWords.work x.1+13*x.1.1+8*x.1.2.1+14)+2)
  have he (x : Input) : Rank.Sort.work (sortInput x)=Rank.Sort.work x.2 := by
    simp [Rank.Sort.work,sortInput]
  simp only [he]
  letI : Growth (fun x : Input => ArcRowsWords.work x.1) := Growth.fst ArcRowsWords.work
  letI : Growth (fun x : Input => Rank.Sort.work x.2) := Growth.snd Rank.Sort.work
  infer_instance

noncomputable def rankTree : InvariantProgram Rank.Sort.plan.kernel := .infer _
set_option maxHeartbeats 10000000 in
-- Compile the checked stable rank sort independently of graph arrays.
noncomputable def rankCode := compile_invariant_region(rankTree)
noncomputable def graphTree : InvariantProgram Engine.Library.ForestWords.retainedGraphPlan.kernel := .infer _
set_option maxHeartbeats 4000000 in
-- Compile only the retained physical graph traversal.
noncomputable def graphCode := compile_invariant_region(graphTree)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer _)
    (InvariantProgram.retain rankCode rankTree Graph)) (.infer _))
    UnionFindWords.Kruskal.cachedTree) (.thenDo (.cached graphCode graphTree) (.infer _))
set_option maxHeartbeats 4000000 in
-- Reuse the independently compiled sort, union scan and DFS.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.ForestWords.Maximum
