import Engine.RationalGuardWord
import Engine.IndexedController
import Engine.Coordinates

/-! # Sparse rational updates to a retained mutable table

Each input position chooses one target row, a scalar operation
tag, and an operand from shared read-only storage. Only that row
is read and replaced by the guarded scalar service. Repeated
targets, including graph loops, see the last stored value.
-/

namespace Engine.RationalWords.ScatterFold

abbrev Update := Nat × Nat × Words
abbrev Env (P : Type) := Nat × P
abbrev Acc := Nat × List Words
abbrev Input (P : Type) := Env P × Acc
abbrev State (P : Type) := Engine.IndexedController.State (Env P) Acc
abbrev Saved (P : Type) := (Env P × Acc) × Nat × Nat

variable {P : Type}

def read (xs : List Words) (i : Nat) : Words := (xs[i]?).getD zero

def request (term : P → Nat → Update) (x : State P) : Guard.Input :=
  let u := term x.1.1.2 x.2
  (x.1.1.1,u.2.1,read x.1.2.2 u.1,u.2.2)

def accept (s : Acc) (i : Nat) (r : Service.Reply) : Acc :=
  (min s.1 r.1,s.2.set i r.2.1)

def step (term : P → Nat → Update) (p : Env P) (s : Acc) (i : Nat) : Acc :=
  accept s (term p.2 i).1 (Guard.run (request term ((p,s),i)))

def frameNext (term : P → Nat → Update) (x : State P) : State P :=
  Engine.IndexedController.next (step term) x

def price (x : State P) : Nat := Guard.work (x.1.1.1,0,zero,zero)+2

def prepare (term : P → Nat → Update) (x : State P) : Guard.Input × Saved P :=
  (request term x,x.1,(term x.1.1.2 x.2).1,x.2)

def finish (z : Service.Reply × Saved P) : State P :=
  ((z.2.1.1,accept z.2.1.2 z.2.2.1 z.1),z.2.2.2+1)

/-- Retain the graph and accumulator exactly once while the
scalar region receives the selected operands and row index. -/
def nextPlan (term : P → Nat → Update) : Algorithm (frameNext term) :=
  ((Guard.plan.first (Saved P)).prepare (prepare term)).map finish

-- Sketch: Preparing and accepting the guarded result cost one
-- action each; the guard's charge is independent of the row index.
theorem nextPlan_cost (term : P → Nat → Update) (x : State P) :
    (nextPlan term).cost x ≤ price x := by
  have h := Guard.plan_cost (request term x)
  change 1+Guard.plan.cost (request term x)+1 ≤ _
  change Guard.plan.cost (request term x) ≤ Guard.work (x.1.1.1,0,zero,zero) at h
  unfold price
  omega

def body (term : P → Nat → Update) : Kernel (State P) (State P) :=
  Kernel.call (frameNext term) price

-- Sketch: Expand the one controller call with the verified
-- guard and two framing actions.
theorem expansion (term : P → Nat → Update) :
    Kernel.Expansion (body term) (nextPlan term).kernel 1 where
  run x y k hk := by
    obtain ⟨rfl,rfl⟩ := hk
    obtain ⟨z,j,hz,rfl,hj⟩ := (nextPlan term).correct x
    exact ⟨j,hz,by have := nextPlan_cost term x; omega⟩

def length (size : P → Nat) (p : Env P) : Nat := size p.2

def output (size : P → Nat) (term : P → Nat → Update) (x : Input P) : Input P :=
  (x.1,(List.range (size x.1.2)).foldl (step term x.1) x.2)

def controller (size : P → Nat) (term : P → Nat → Update) :
    Kernel (Input P) (Input P) :=
  Engine.IndexedController.controller id (length size) (step term) price id

def work (size : P → Nat) (x : Input P) : Nat :=
  size x.1.2*(Guard.work (x.1.1,0,zero,zero)+4)+3

-- Sketch: Every position costs one guarded request and fixed
-- overhead, independent of the size of the mutable table.
theorem solves (size : P → Nat) (term : P → Nat → Update) :
    (controller size term).Solves (fun x y => y = output size term x) (work size) := by
  apply (Engine.IndexedController.solves id (length size) (step term) price id).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price work length
  simp only [id_eq,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul,Nat.add_assoc]
  exact le_rfl

theorem step_flag_le (term : P → Nat → Update) (p : Env P) (s : Acc) (i : Nat) :
    (step term p s i).1 ≤ s.1 := min_le_left _ _

theorem step_length (term : P → Nat → Update) (p : Env P) (s : Acc) (i : Nat) :
    (step term p s i).2.length = s.2.length := by
  simp [step,accept]

-- Sketch: The guard is transparent whenever the actual operands
-- and the expected result fit the common public cap.
theorem step_exact (term : P → Nat → Update) (p : Env P) (s : Acc) (i : Nat)
    (h₁ : Guard.within p.1 (read s.2 (term p.2 i).1))
    (h₂ : Guard.within p.1 (term p.2 i).2.2)
    (h₃ : Guard.within p.1 (Service.reply (request term ((p,s),i)).2).2.1) :
    step term p s i = accept s (term p.2 i).1
      (Service.reply (request term ((p,s),i)).2) := by
  unfold step
  rw [Guard.run_exact h₁ h₂ h₃]

end Engine.RationalWords.ScatterFold
