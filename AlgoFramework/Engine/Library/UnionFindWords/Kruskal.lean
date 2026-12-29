import Engine.Library.UnionFindWords.Correct
import Engine.Library.NaturalIncidenceEndpoint
import Engine.CallRange
import MachineKit.Retain

/-! A physical ordered Kruskal scan. The original endpoint and
order arrays are immutable; the initialized union table and mask
have fixed lengths. Each ordered index invokes the reusable two-root
walk and performs one selected-mask write after a successful join. -/
namespace Engine.Library.UnionFindWords.Kruskal
open Engine Engine.Library MachineKit.Control

abbrev Graph := NaturalIncidence.Endpoint.Input
abbrev Input := Graph × List Nat
abbrev State := Table × List Nat
abbrev Env := Input × Nat
abbrev Output := Graph × List Nat

def n (x : Input) := x.1.1
def m (x : Input) := x.1.2.1
def limit (x : Input) := (n x).log2+1
def startState (x : Input) : State := (start (n x),List.replicate (m x) 0)
def startFrame (x : Input) : Env × State := ((x,limit x),startState x)

def limitStage : Algorithm (fun x : Input => (x,limit x)) :=
  ((Engine.Library.log2.first Input).prepare (fun x => (n x,x))).map
    (fun z => (z.2,z.1+1))

def tableStage : Algorithm (fun x : Env => (start (n x.1),x)) :=
  (startPlan.first Env).prepare (fun x => (n x.1,x))
def maskStage : Algorithm (fun x : Table × Env => (x,List.replicate (m x.2.1) 0)) :=
  Algorithm.appendRowsNat (fun x : Table × Env => m x.2.1) (fun _ => 0)
def startPlanFull : Algorithm startFrame :=
  ((limitStage.thenDo tableStage).thenDo maskStage).map
    (fun z => (z.1.2,z.1.1,z.2))

abbrev Visit := Env × State × Nat
abbrev Saved := List Nat × Nat
def edgeId (z : Visit) : Nat := Coordinates.read z.1.1.2 z.2.2
def joinInput (z : Visit) : JoinInput :=
  (z.1.2,n z.1.1,z.2.1.1,NaturalIncidence.Endpoint.edge z.1.1.1 (edgeId z))
def finish (z : JoinOutput × Saved) : State :=
  (z.1.1,if z.1.2=1 then z.2.1.set z.2.2 1 else z.2.1)
def step (p : Env) (s : State) (i : Nat) : State :=
  finish (join (joinInput (p,s,i)),s.2,edgeId (p,s,i))
def stepPlan : Algorithm (fun z : Visit => step z.1 z.2.1 z.2.2) :=
  ((joinPlan.first Saved).prepare (fun z : Visit => (joinInput z,z.2.1.2,edgeId z))).map finish
def stepFee (p : Env) (_ : Nat) : Nat := 2*p.2+10

theorem stepPlan_cost (z : Visit) : stepPlan.cost z  ≤  stepFee z.1 z.2.2 := by
  have hj := joinPlan_cost (joinInput z)
  change 1+joinPlan.cost (joinInput z)+1 ≤ _
  change joinPlan.cost (joinInput z) ≤ 2*z.1.2+8 at hj
  unfold stepFee
  omega

def visitCount (p : Env) : Nat := p.1.2.length
def scanPlan : Algorithm (fun z : Env × State =>
    (z.1,(List.range (visitCount z.1)).foldl (step z.1) z.2)) :=
  Algorithm.rangeCallsBounded visitCount step stepPlan stepFee stepPlan_cost

def selected (x : Input) : State :=
  (List.range x.2.length).foldl (step (x,limit x)) (startState x)
def output (x : Input) : Output := (x.1,(selected x).2)
def plan : Algorithm output :=
  (startPlanFull.thenDo scanPlan).map (fun z => (z.1.1.1,z.2.2))

def work (x : Input) : Nat :=
  4*n x+m x+2*limit x+20+(2*limit x+13)*x.2.length

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hs : startPlanFull.cost x ≤ 4*n x+m x+2*limit x+15 := by
    change (1+(2*(n x).log2+3)+1)+(1+UnionFindWords.startPlan.cost (n x))+
      (m x+1)+1 ≤ _
    rw [startPlan_cost]
    unfold limit
    omega
  have hc : scanPlan.cost (startFrame x)=x.2.length*(2*limit x+13)+3 := by
    unfold scanPlan Algorithm.rangeCallsBounded Algorithm.bound stepFee visitCount startFrame
    simp [List.map_const',List.sum_replicate]
  change startPlanFull.cost x+scanPlan.cost (startFrame x)+1 ≤ _
  rw [hc]
  unfold work
  rw [Nat.mul_comm x.2.length]
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by unfold work limit n m; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 3000000 in
-- Compile the initialized union scan and both bounded parent reads.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.UnionFindWords.Kruskal
