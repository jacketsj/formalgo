import BlockFlow.Impl.Fair.ForestWords.Maximum

/-! The correction caller still needs the original capacities. Fill
the negated-key array directly from the retained column, then return
that same original array and graph beside the computed postorder.
No additional copy of either array is made. -/
namespace BlockFlow.Impl.Fair.ForestWords.Maximum
open Engine Engine.Library Engine.RationalWords MachineKit.Control

abbrev Retained := Graph × List Words
abbrev RetainedOutput := Graph × List Words × Postorder

def retainedOutput (x : Input) : RetainedOutput := (x.1,x.2.1,(output x).2)

def retainedNeg (x : Input) : Rank.Sort.Input × Retained := (sortInput x,x.1,x.2.1)
def retainedNegPlan : Algorithm retainedNeg :=
  ((Algorithm.fillRows (fun x : Input => x.2.1.length)
      (fun x i => negateWord (Coordinates.read x.2.1 i))).map
    (fun z => ((z.2,z.1.2.2),z.1.1,z.1.2.1))).congr (fun x => by
      unfold retainedNeg sortInput
      congr 2
      have h : (List.range x.2.1.length).map (Coordinates.read x.2.1)=x.2.1 := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp [Coordinates.read,List.getElem?_eq_getElem hj]
      change (List.range x.2.1.length).map (fun i => negateWord (Coordinates.read x.2.1 i))=x.2.1.map negateWord
      calc
        _ = ((List.range x.2.1.length).map (Coordinates.read x.2.1)).map negateWord := by rw [List.map_map]; rfl
        _ = _ := congrArg (List.map negateWord) h)

abbrev Ranked := UnionFindWords.Kruskal.Input × List Words
def retainedOrder (x : Input) : Ranked := (ordered x,x.2.1)
def retainedOrderPlan : Algorithm retainedOrder :=
  (retainedNegPlan.thenDo (Rank.Sort.plan.first Retained)).map
    (fun z => ((z.2.1,z.1),z.2.2))

def retainedPlan : Algorithm retainedOutput :=
  ((retainedOrderPlan.thenDo (UnionFindWords.Kruskal.plan.first (List Words))).thenDo
    (Engine.Library.ForestWords.retainedGraphPlan.first (List Words))).map
      (fun z => (z.1.1.1,z.2,z.1.2))

def retainedWork (x : Input) := work x+x.2.1.length+2

theorem retainedPlan_cost (x : Input) : retainedPlan.cost x  ≤  retainedWork x := by
  have hr := Rank.Sort.plan_cost (sortInput x)
  have hk := UnionFindWords.Kruskal.plan_cost (ordered x)
  have hg := Engine.Library.ForestWords.retainedGraphPlan_cost (selected x)
  change x.2.1.length+1+(2*x.2.1.length+3)+1+
    Rank.Sort.plan.cost (sortInput x)+1+UnionFindWords.Kruskal.plan.cost (ordered x)+
    Engine.Library.ForestWords.retainedGraphPlan.cost (selected x)+1 ≤ _
  unfold retainedWork work
  omega

theorem retainedSolves : retainedPlan.kernel.Solves (fun x y => y=retainedOutput x) retainedWork :=
  retainedPlan.correct.bound retainedPlan_cost
instance : Growth retainedWork := by unfold retainedWork; infer_instance

noncomputable def retainedTree : InvariantProgram retainedPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo (.infer _)
    (InvariantProgram.retain rankCode rankTree Retained)) (.infer _))
    (InvariantProgram.retain UnionFindWords.Kruskal.code UnionFindWords.Kruskal.tree (List Words)))
    (InvariantProgram.retain graphCode graphTree (List Words))) (.infer _)

set_option maxHeartbeats 4000000 in
-- Reuse all three checked forest-region statements with retained capacities.
noncomputable def retainedCode := compile_invariant_region(retainedTree)
noncomputable def retainedCached := InvariantProgram.cached retainedCode retainedTree

build_word retainedCompiled from (Mobile.certificate retainedCode retainedSolves)

end BlockFlow.Impl.Fair.ForestWords.Maximum
