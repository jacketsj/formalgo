import BlockFlow.Impl.Finite.StageWords.Controller.BuilderRowsCorrect
import BlockFlow.Impl.Finite.OuterProvider

/-! Split graph and weights on a common raw dyadic grid.
Both half-edges start at their original endpoint and point
to the corresponding midpoint. The actual flat flow/slack
interval is the complete weight numerator array. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Split
open Engine Engine.Library Engine.FixedGrid MachineKit.Control
open BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.PriceRep

abbrev Input := Boundary.Input
abbrev Output := ArcRowsWords.Input × List ℕ

def endpoints (x : Input) (i : ℕ) : ℕ × ℕ :=
  if i < Boundary.m x then
    ((Coordinates.read x.1.1.1.2.2 i).1,Boundary.n x+i)
  else
    let e := i-Boundary.m x
    ((Coordinates.read x.1.1.1.2.2 e).2,Boundary.n x+e)
def edgeRows (x : Input) := (List.range (2*Boundary.m x)).map (endpoints x)
def nums (x : Input) := (List.range (2*Boundary.m x)).map (Coordinates.read x.2.2.1.1)
def output (x : Input) : Output :=
  ((Boundary.n x+Boundary.m x,2*Boundary.m x,edgeRows x),nums x)

def edgePlan : Algorithm (fun x : Input => (x,edgeRows x)) :=
  Algorithm.fillRows (fun x : Input => 2*Boundary.m x) endpoints
def numPlan : Algorithm (fun z : Input × List (ℕ × ℕ) => (z,nums z.1)) :=
  Algorithm.fillRows (fun z : Input × List (ℕ × ℕ) => 2*Boundary.m z.1)
    (fun z i => Coordinates.read z.1.2.2.1.1 i)
def plan : Algorithm output :=
  (edgePlan.thenDo numPlan).map (fun z => ((Boundary.n z.1.1+Boundary.m z.1.1,
    2*Boundary.m z.1.1,z.1.2),z.2))
def work (x : Input) := 12*Boundary.m x+9

-- Sketch: Two explicit bounded output fills read their
-- corresponding edge and primal entries.
theorem plan_cost (x : Input) : plan.cost x=work x := by
  change (2*Boundary.m x+1+(2*(2*Boundary.m x)+3))+
    (2*Boundary.m x+1+(2*(2*Boundary.m x)+3))+1=_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound (fun x => (plan_cost x).le)

instance : Growth work := by unfold work Boundary.m; infer_instance

build_word compiled from solves

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
open BlockFlow.Impl.BuildWords.BuilderFrame (range_map_ofFn)

-- Sketch: The two half-edge blocks have the prescribed
-- original endpoint and midpoint numbering.
theorem source_edges :
    edgeRows (BuilderRows.sourceInput P b S c q)=
      List.ofFn (fun e : Fin (P.redEdges+P.redEdges) =>
        ((P.graphInput b).tail e |>.val,(P.graphInput b).head e |>.val)) := by
  unfold edgeRows
  rw [show 2*Boundary.m (BuilderRows.sourceInput P b S c q)=P.redEdges+P.redEdges by change 2*P.redEdges=_; omega]
  apply range_map_ofFn
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro e
    unfold endpoints
    simp only [show Boundary.m (BuilderRows.sourceInput P b S c q)=P.redEdges by rfl,
      show Boundary.n (BuilderRows.sourceInput P b S c q)=P.n by rfl,
      Fin.val_castAdd,if_pos e.isLt]
    unfold BuilderRows.sourceInput Boundary.sourceInput Boundary.sourceEnv ArcRowsWords.sourceInput
      NaturalIncidence.Endpoint.finiteInput BlockFlow.MaxFlow.Input.graphInput splitGraph
    simp only [Coordinates.read,List.getElem?_ofFn,dif_pos e.isLt,Option.getD_some,Fin.eta,
      Fin.addCases_left,Fin.val_castAdd,Fin.val_natAdd]
    rfl
  · intro e
    unfold endpoints
    simp only [show Boundary.m (BuilderRows.sourceInput P b S c q)=P.redEdges by rfl,
      show Boundary.n (BuilderRows.sourceInput P b S c q)=P.n by rfl,
      Fin.val_natAdd,if_neg (by omega : ¬P.redEdges+e.val<P.redEdges),Nat.add_sub_cancel_left]
    unfold BuilderRows.sourceInput Boundary.sourceInput Boundary.sourceEnv ArcRowsWords.sourceInput
      NaturalIncidence.Endpoint.finiteInput BlockFlow.MaxFlow.Input.graphInput splitGraph
    simp only [Coordinates.read,List.getElem?_ofFn,dif_pos e.isLt,Option.getD_some,Fin.eta,
      Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
    rfl

-- Sketch: The split weight rows are the old two primal
-- coordinate intervals, with their common scale retained.
theorem source_nums :
    nums (BuilderRows.sourceInput P b S c q)=List.ofFn q.splitNum := by
  unfold nums
  rw [show 2*Boundary.m (BuilderRows.sourceInput P b S c q)=P.redEdges+P.redEdges by change 2*P.redEdges=_; omega]
  apply range_map_ofFn
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro e
    have hf := congrArg (fun p : Engine.RationalWords.Words => p.1.1) (BuilderRows.source_primal_flow P b S c q e)
    change _=q.splitNum (Fin.castAdd P.redEdges e)
    rw [show q.splitNum (Fin.castAdd P.redEdges e)=q.flow[e.val] by simp [PointData.splitNum,e.isLt]]
    exact hf
  · intro e
    have hf := congrArg (fun p : Engine.RationalWords.Words => p.1.1) (BuilderRows.source_primal_slack P b S c q e)
    change _=q.splitNum (Fin.natAdd P.redEdges e)
    rw [show q.splitNum (Fin.natAdd P.redEdges e)=q.slack[e.val] by
      simp [PointData.splitNum,show ¬P.redEdges+e.val<P.redEdges by omega]]
    exact hf

end BlockFlow.Impl.Finite.Outer.StageWords.Split
