import Engine.RationalFloorGuard
import Engine.RationalScatterFoldWord

/-! # Retained guarded grid-floor scan

One in-place floor per coordinate, with shared public grid and
rational cap. The explicit indexed controller avoids relying on
inference for the changing quotient and reduction intermediates
inside a larger graph region.
-/

namespace Engine.RationalWords.FloorFold

abbrev Env := Nat × Nat × Nat
abbrev Input := Env × ScatterFold.Acc
abbrev State := Engine.IndexedController.State Env ScatterFold.Acc

def request (x : State) : FloorGuard.Input :=
  (x.1.1.1,x.1.1.2.1,ScatterFold.read x.1.2.2 x.2)

def step (p : Env) (s : ScatterFold.Acc) (i : Nat) : ScatterFold.Acc :=
  let y := FloorGuard.run (request ((p,s),i))
  (min s.1 y.1,s.2.set i y.2)

def next (x : State) : State := Engine.IndexedController.next step x

def prepare (x : State) : FloorGuard.Input × State := (request x,x)

def finish (z : FloorGuard.Output × State) : State :=
  ((z.2.1.1,min z.2.1.2.1 z.1.1,z.2.1.2.2.set z.2.2 z.1.2),z.2.2+1)

def nextPlan : Algorithm next :=
  ((FloorGuard.plan.first State).prepare prepare).map finish

def price (x : State) : Nat := FloorGuard.work (x.1.1.1,x.1.1.2.1,zero)+2

theorem nextPlan_cost (x : State) : nextPlan.cost x ≤ price x := by
  have h := FloorGuard.plan_cost (request x)
  change 1+FloorGuard.plan.cost (request x)+1 ≤ _
  change FloorGuard.plan.cost (request x) ≤ FloorGuard.work (x.1.1.1,x.1.1.2.1,zero) at h
  unfold price
  omega

def body : Kernel State State := Kernel.call next price

theorem expansion : Kernel.Expansion body nextPlan.kernel 1 where
  run x y k hx := by
    obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨z,j,hz,rfl,hj⟩ := nextPlan.correct x
    exact ⟨j,hz,by have := nextPlan_cost x; omega⟩

def size (p : Env) : Nat := p.2.2

def output (x : Input) : Input :=
  (x.1,(List.range (size x.1)).foldl (step x.1) x.2)

def controller : Kernel Input Input :=
  Engine.IndexedController.controller id size step price id

def work (x : Input) : Nat := size x.1*(FloorGuard.work (x.1.1,x.1.2.1,zero)+4)+3

theorem solves : controller.Solves (fun x y => y = output x) work := by
  apply (Engine.IndexedController.solves id size step price id).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price work
  simp only [id_eq,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.add_assoc]
  exact le_rfl

end Engine.RationalWords.FloorFold
