import Engine.RationalGuardWord
import Engine.IndexedController
import Engine.Coordinates

/-! Bounded canonical rational register programs. Each instruction
selects an elementary arithmetic tag, destination register and two
source registers. The program table is immutable and each register
update is a single indexed write following a guarded exact call.
A failed scalar call leaves a bounded zero in the destination and
clears the accumulated success flag. This permits fixed-depth local
formulas to reuse one certified controller. -/

namespace Engine.RationalWords.Registers

abbrev Instruction := Nat × Nat × Nat × Nat
abbrev Param := Nat × Nat × List Instruction
abbrev Acc := Nat × List Words
abbrev Input := Param × Acc
abbrev State := Engine.IndexedController.State Param Acc
abbrev Saved := Param × Acc × Nat × Nat

def instruction (p : Param) (i : Nat) : Instruction := Engine.Coordinates.read p.2.2 i

def request (p : Param) (s : Acc) (i : Nat) : Guard.Input :=
  let t := instruction p i
  (p.1,t.1,Engine.Coordinates.read s.2 t.2.2.1,Engine.Coordinates.read s.2 t.2.2.2)

def step (p : Param) (s : Acc) (i : Nat) : Acc :=
  let y := Guard.run (request p s i)
  (min s.1 y.1,s.2.set (instruction p i).2.1 y.2.1)

def prepare (z : State) : Guard.Input × Saved :=
  (request z.1.1 z.1.2 z.2,z.1.1,z.1.2,(instruction z.1.1 z.2).2.1,z.2)

def finish (z : Service.Reply × Saved) : State :=
  ((z.2.1,min z.2.2.1.1 z.1.1,z.2.2.1.2.set z.2.2.2.1 z.1.2.1),z.2.2.2.2+1)

def price (z : State) : Nat := Guard.work (z.1.1.1,0,zero,zero)+2

def nextPlan : Algorithm (Engine.IndexedController.next step) :=
  ((Guard.plan.first Saved).prepare prepare).map finish

theorem nextPlan_cost (z : State) : nextPlan.cost z ≤ price z := by
  have h := Guard.plan_cost (request z.1.1 z.1.2 z.2)
  change 1 + Guard.plan.cost (request z.1.1 z.1.2 z.2) + 1 ≤ price z
  change Guard.plan.cost (request z.1.1 z.1.2 z.2) ≤ Guard.work (z.1.1.1,0,zero,zero) at h
  unfold price
  omega

def body : Kernel State State := Kernel.call (Engine.IndexedController.next step) price

theorem expansion : Kernel.Expansion body nextPlan.kernel 1 where
  run x y k h := by
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,j,hz,rfl,hj⟩ := nextPlan.correct x
    exact ⟨j,hz,by have := nextPlan_cost x; omega⟩

def output (x : Input) : Input := (x.1, (List.range x.1.2.1).foldl (step x.1) x.2)
def controller : Kernel Input Input :=
  Engine.IndexedController.controller id (fun p => p.2.1) step price id

def work (x : Input) : Nat := x.1.2.1 * (Guard.work (x.1.1,0,zero,zero)+4)+3

theorem solves : controller.Solves (fun x y => y = output x) work := by
  apply (Engine.IndexedController.solves id (fun p : Param => p.2.1) step price id).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price work
  simp only [id_eq,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.add_assoc]
  exact le_rfl

/-- One exact instruction update under its operand and result bounds.
All other stored registers are unchanged. -/
theorem step_exact (p : Param) (s : Acc) (i : Nat)
    (ha : Guard.within p.1 (request p s i).2.2.1)
    (hb : Guard.within p.1 (request p s i).2.2.2)
    (hy : Guard.within p.1 (Service.reply (request p s i).2).2.1) :
    step p s i = (min s.1 (Service.reply (request p s i).2).1,
      s.2.set (instruction p i).2.1 (Service.reply (request p s i).2).2.1) := by
  unfold step
  rw [Guard.run_exact ha hb hy]

end Engine.RationalWords.Registers
