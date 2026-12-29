import Engine.RationalScatterFoldWord

/-! Guarded rational prefix scan with explicit reset entries.
A single mutable prefix table is allocated once. One guarded
summation per event reads the previous accumulator, writes the new
prefix at its actual position, and preserves the failure flag. -/

namespace Engine.RationalWords.ResetPrefixScan
open Engine MachineKit.Control

/-- Reset flag zero chooses a fresh accumulator; other values continue
the preceding segment. Every event then adds its represented word. -/
abbrev Event := Nat × Words
abbrev Input := Nat × Nat × List Event
abbrev Acc := Nat × Words × List Words
abbrev State := Engine.IndexedController.State Input Acc
abbrev Saved := (Input × Acc) × Nat
abbrev Output := Nat × List Words

def initial (x : Input) : Acc := (1,zero,List.replicate x.2.1 zero)

def request (z : State) : Guard.Input :=
  let e := Coordinates.read z.1.1.2.2 z.2
  (z.1.1.1,1,if e.1=0 then zero else z.1.2.2.1,e.2)

def accept (a : Acc) (i : Nat) (r : Service.Reply) : Acc :=
  (min a.1 r.1,r.2.1,a.2.2.set i r.2.1)

def step (p : Input) (a : Acc) (i : Nat) : Acc :=
  accept a i (Guard.run (request ((p,a),i)))

def frameNext (z : State) : State := Engine.IndexedController.next step z

def prepare (z : State) : Guard.Input × Saved := (request z,z.1,z.2)

def finish (z : Service.Reply × Saved) : State :=
  ((z.2.1.1,accept z.2.1.2 z.2.2 z.1),z.2.2+1)

def nextPlan : Algorithm frameNext :=
  ((Guard.plan.first Saved).prepare prepare).map finish

def price (z : State) : Nat := Guard.work (z.1.1.1,0,zero,zero)+2

theorem nextPlan_cost (z : State) : nextPlan.cost z ≤ price z := by
  have h := Guard.plan_cost (request z)
  change 1+Guard.plan.cost (request z)+1 ≤ _
  change Guard.plan.cost (request z)≤Guard.work (z.1.1.1,0,zero,zero) at h
  unfold price
  omega

def body : Kernel State State := Kernel.call frameNext price
theorem expansion : Kernel.Expansion body nextPlan.kernel 1 where
  run x y k h := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,j,hz,rfl,hj⟩ := nextPlan.correct x
    exact ⟨j,hz,by have := nextPlan_cost x; omega⟩

def scan (x : Input × Acc) : Acc := (List.range x.1.2.1).foldl (step x.1) x.2

def controller : Kernel (Input × Acc) Acc :=
  Engine.IndexedController.controller id (fun p => p.2.1) step price Prod.snd

def scanWork (x : Input × Acc) : Nat := x.1.2.1*(Guard.work (x.1.1,0,zero,zero)+4)+3

theorem scanSolves : controller.Solves (fun x y => y=scan x) scanWork := by
  apply (Engine.IndexedController.solves id (fun p : Input => p.2.1) step price Prod.snd).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price scanWork
  simp only [id_eq,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.add_assoc]
  exact le_rfl

def allocatePlan : Algorithm (fun x : Input => (x,initial x)) :=
  (Algorithm.appendRows (fun x : Input => x.2.1) (fun _ => zero)).map (fun z => (z.1,1,zero,z.2))

def output (x : Input) : Output :=
  let a := scan (x,initial x)
  (a.1,a.2.2)

def plan : Algorithm output :=
  (allocatePlan.thenDo ⟨controller,scanWork,scanSolves⟩).map (fun a => (a.1,a.2.2))

def work (x : Input) : Nat := x.2.1*(Guard.work (x.1,0,zero,zero)+7)+9

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change x.2.1+1+(2*x.2.1+3)+1+(x.2.1*(Guard.work (x.1,0,zero,zero)+4)+3)+1 ≤ _
  unfold work
  ring_nf
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

end Engine.RationalWords.ResetPrefixScan
