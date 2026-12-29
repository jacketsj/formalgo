import Engine.Library.ForestWords.Plan
import Engine.RationalGuardWord
import Engine.RationalNegation
import Engine.IndexedController
import Engine.ExpansionControl

/-! Canonical rational postorder routing on raw endpoint and parent
arrays. Each nonroot transfers the child residual by one guarded
addition, clears that child and writes the signed edge correction.
The original graph and represented postorder remain available for
the caller. Every live rational update has a public magnitude cap. -/
namespace Engine.Library.RationalForestRoute
open Engine Engine.RationalWords MachineKit.Control

abbrev Graph := ArcRowsWords.Input
abbrev Postorder := List Nat × List Nat
abbrev Static := Graph × Postorder
/-- Endpoint and postorder arrays, arithmetic cap, demand words. -/
abbrev Input := Static × Nat × List Words
abbrev Env := Static × Nat
abbrev Acc := Nat × List Words × List Words
abbrev State := Engine.IndexedController.State Env Acc
abbrev Output := Static × Nat × List Words

def startFrame (x : Input) : Env × Acc :=
  ((x.1,x.2.1),1,x.2.2,List.replicate x.1.1.2.1 zero)
def startPlan : Algorithm startFrame :=
  (Algorithm.appendRows (fun x : Input => x.1.1.2.1) (fun _ => zero)).map
    (fun z => ((z.1.1,z.1.2.1),1,z.1.2.2,z.2))

def vertex (z : State) : Nat := Coordinates.read z.1.1.1.2.2 z.2
def parentCode (z : State) : Nat := Coordinates.read z.1.1.1.2.1 (vertex z)
def arc (z : State) : Nat := parentCode z-1
def edge (z : State) : Nat := ArcRowsWords.edgeId (arc z)
def head (z : State) : Nat :=
  let ep := NaturalIncidence.Endpoint.edge z.1.1.1.1 (edge z)
  if arc z%2=0 then ep.2 else ep.1
def childValue (z : State) : Words := Coordinates.read z.1.2.2.1 (vertex z)
def request (z : State) : Guard.Input :=
  (z.1.1.2,1,Coordinates.read z.1.2.2.1 (head z),childValue z)

def accept (z : State) (r : Service.Reply) : Acc :=
  let s := z.1.2
  let q := childValue z
  (min s.1 r.1,(s.2.1.set (head z) r.2.1).set (vertex z) zero,
    s.2.2.set (edge z) (if arc z%2=0 then negateWord q else q))

def step (p : Env) (s : Acc) (i : Nat) : Acc :=
  let z := ((p,s),i)
  if parentCode z=0 then s else accept z (Guard.run (request z))
def frameNext (z : State) : State := Engine.IndexedController.next step z
def activeNext (z : State) : State := ((z.1.1,accept z (Guard.run (request z))),z.2+1)
def activeFinish (z : Service.Reply × State) : State :=
  ((z.2.1.1,accept z.2 z.1),z.2.2+1)
def activePlan : Algorithm activeNext :=
  ((Guard.plan.first State).prepare (fun z : State => (request z,z))).map activeFinish
def nextPlan : Algorithm frameNext :=
  (Algorithm.branch (fun z : State => parentCode z=0)
    (Algorithm.act (fun z => (z.1,z.2+1))) activePlan).congr (by
      intro z
      unfold frameNext Engine.IndexedController.next step activeNext
      by_cases h : parentCode z=0 <;> simp [h])

def price (z : State) : Nat := Guard.work (z.1.1.2,0,zero,zero)+3

theorem nextPlan_cost (z : State) : nextPlan.cost z  ≤  price z := by
  have h := Guard.plan_cost (request z)
  change Guard.plan.cost (request z)  ≤  Guard.work (z.1.1.2,0,zero,zero) at h
  change 1+max 1 (1+Guard.plan.cost (request z)+1)  ≤  _
  unfold price
  omega

def body : Kernel State State := Kernel.call frameNext price
theorem expansion : Kernel.Expansion body nextPlan.kernel 1 where
  run x y k h := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,j,hz,rfl,hj⟩ := nextPlan.correct x
    exact ⟨j,hz,by have := nextPlan_cost x; omega⟩

def count (p : Env) := p.1.2.2.length
def finish (z : Env × Acc) : Output := (z.1.1,z.2.1,z.2.2.2)
def scan (z : Env × Acc) : Acc := (List.range (count z.1)).foldl (step z.1) z.2
def controller := Engine.IndexedController.controller id count step price finish
def scanWork (z : Env × Acc) : Nat := count z.1*(Guard.work (z.1.2,0,zero,zero)+5)+3
theorem scanSolves : controller.Solves (fun x y => y=finish (x.1,scan x)) scanWork := by
  apply (Engine.IndexedController.solves id count step price finish).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price scanWork
  simp [List.map_const',List.sum_replicate,Nat.add_assoc]
def output (x : Input) : Output := finish ((startFrame x).1,scan (startFrame x))
def plan : Algorithm output := startPlan.thenDo ⟨controller,scanWork,scanSolves⟩
def work (x : Input) : Nat :=
  3*x.1.1.2.1+x.1.2.2.length*(Guard.work (x.2.1,0,zero,zero)+5)+8

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change x.1.1.2.1+1+(2*x.1.1.2.1+3)+1+
    (x.1.2.2.length*(Guard.work (x.2.1,0,zero,zero)+5)+3)  ≤  _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost
instance : Growth work := by
  unfold work Guard.work Guard.cap
  simp only [Prod.fst]
  infer_instance

end Engine.Library.RationalForestRoute
