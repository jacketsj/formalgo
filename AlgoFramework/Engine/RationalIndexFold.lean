import Engine.RationalGuardWord
import Engine.IndexedController

/-! A bounded exact rational accumulator over a read-only indexed view.
The view can select an operation tag and fetch a rational word from
shared storage at each index. Each update invokes the guarded scalar
service. The accumulator's failure flag is retained across all steps.
No list of rational operands or duplicate immutable array is required. -/

namespace Engine.RationalWords.IndexFold
open Engine.IndexedController MachineKit.Control

abbrev Env (P : Type) := Nat × P
abbrev Acc := Nat × Words
abbrev Input (P : Type) := Env P × Acc
abbrev State (P : Type) := Engine.IndexedController.State (Env P) Acc
abbrev Saved (P : Type) := Env P × Nat × Nat

variable {P : Type}

def request (term : P → Nat → Nat × Words) (x : State P) : Guard.Input :=
  let t := term x.1.1.2 x.2
  (x.1.1.1, t.1, x.1.2.2, t.2)

def step (term : P → Nat → Nat × Words) (p : Env P) (s : Acc) (i : Nat) : Acc :=
  let y := Guard.run (request term ((p,s),i))
  (min s.1 y.1, y.2.1)

def frameNext (term : P → Nat → Nat × Words) (x : State P) : State P :=
  Engine.IndexedController.next (step term) x

def price (x : State P) : Nat := Guard.work (x.1.1.1, 0, zero, zero) + 2

def prepare (term : P → Nat → Nat × Words) (x : State P) : Guard.Input × Saved P :=
  (request term x, x.1.1, x.1.2.1, x.2)

def finish (x : Service.Reply × Saved P) : State P :=
  ((x.2.1, min x.2.2.1 x.1.1, x.1.2.1), x.2.2.2 + 1)

/-- The request reads only an indexed term. The retained environment
appears once in the intermediate frame and is restored at exit. -/
def nextPlan (term : P → Nat → Nat × Words) : Algorithm (frameNext term) :=
  ((Guard.plan.first (Saved P)).prepare (prepare term)).map finish

theorem nextPlan_cost (term : P → Nat → Nat × Words) (x : State P) :
    (nextPlan term).cost x ≤ price x := by
  have h := Guard.plan_cost (request term x)
  change 1 + Guard.plan.cost (request term x) + 1 ≤ _
  change 1 + Guard.plan.cost (request term x) + 1 ≤
    24 * ((Guard.cap x.1.1.1).log2 + 1) + 71 + 2
  change Guard.plan.cost (request term x) ≤ 24 * ((Guard.cap x.1.1.1).log2 + 1) + 71 at h
  omega

def body (term : P → Nat → Nat × Words) : Kernel (State P) (State P) :=
  Kernel.call (frameNext term) price

theorem expansion (term : P → Nat → Nat × Words) :
    Kernel.Expansion (body term) (nextPlan term).kernel 1 where
  run x y k hk := by
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨z,j,hz,rfl,hj⟩ := (nextPlan term).correct x
    exact ⟨j,hz,by have := nextPlan_cost term x; omega⟩

def length (size : P → Nat) (p : Env P) := size p.2

def output (size : P → Nat) (term : P → Nat → Nat × Words) (x : Input P) : Acc :=
  (List.range (size x.1.2)).foldl (step term x.1) x.2

def controller (size : P → Nat) (term : P → Nat → Nat × Words) : Kernel (Input P) Acc :=
  Engine.IndexedController.controller id (length size) (step term) price Prod.snd

def work (size : P → Nat) (x : Input P) : Nat :=
  size x.1.2 * (Guard.work (x.1.1, 0, zero, zero) + 4) + 3

theorem solves (size : P → Nat) (term : P → Nat → Nat × Words) :
    (controller size term).Solves (fun x y => y = output size term x) (work size) := by
  apply (Engine.IndexedController.solves id (length size) (step term) price Prod.snd).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge
    price work length
  simp only [id_eq, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.add_assoc]
  exact le_rfl

/-- A retained traversal returns the same environment for use by the
next row or outer controller. The immutable view is never cloned. -/
def keepController (size : P → Nat) (term : P → Nat → Nat × Words) : Kernel (Input P) (Input P) :=
  Engine.IndexedController.controller id (length size) (step term) price id

theorem keepSolves (size : P → Nat) (term : P → Nat → Nat × Words) :
    (keepController size term).Solves (fun x y => y = (x.1, output size term x)) (work size) := by
  apply (Engine.IndexedController.solves id (length size) (step term) price id).bound
  intro x
  unfold Engine.IndexedController.work Engine.IndexedController.charge price work length
  simp only [id_eq, List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.add_assoc]
  exact le_rfl

theorem step_within (term : P → Nat → Nat × Words) (p : Env P) (s : Acc) (i : Nat) :
    Guard.within p.1 (step term p s i).2 := Guard.run_within _

theorem step_flag_le (term : P → Nat → Nat × Words) (p : Env P) (s : Acc) (i : Nat) :
    (step term p s i).1 ≤ s.1 := min_le_left _ _

/-- Exact one-step update for a verified source operand and result.
A previous failure can never become a successful flag. -/
theorem step_exact (term : P → Nat → Nat × Words) (p : Env P) (s : Acc) (i : Nat)
    (ha : Guard.within p.1 s.2) (hb : Guard.within p.1 (term p.2 i).2)
    (hy : Guard.within p.1 (Service.reply ((term p.2 i).1, s.2, (term p.2 i).2)).2.1) :
    step term p s i =
      (min s.1 (Service.reply ((term p.2 i).1, s.2, (term p.2 i).2)).1,
        (Service.reply ((term p.2 i).1, s.2, (term p.2 i).2)).2.1) := by
  change Guard.within (request term ((p,s),i)).1 (request term ((p,s),i)).2.2.1 at ha
  rw [step, Guard.run_exact ha hb hy]
  rfl

/-- A caller proves bounds on each exact source prefix and term, then
supplies the local exact reply. The guarded physical traversal returns
that same final prefix with a successful flag. -/
theorem output_exact (size : P → Nat) (term : P → Nat → Nat × Words) (x : Input P)
    (ref : Nat → Words) (hinit : x.2 = (1, ref 0))
    (hprefix : ∀ i ≤ size x.1.2, Guard.within x.1.1 (ref i))
    (hterm : ∀ i < size x.1.2, Guard.within x.1.1 (term x.1.2 i).2)
    (hreply : ∀ i < size x.1.2, Service.reply ((term x.1.2 i).1, ref i, (term x.1.2 i).2) =
      Service.scalar (ref (i + 1))) : output size term x = (1, ref (size x.1.2)) := by
  have loop (i : Nat) (hi : i ≤ size x.1.2) :
      (List.range i).foldl (step term x.1) x.2 = (1, ref i) := by
    induction i with
    | zero => simpa using hinit
    | succ i ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      have hl : i < size x.1.2 := by omega
      have hb := hprefix i hl.le
      have hr := hreply i hl
      have hy : Guard.within x.1.1
          (Service.reply ((term x.1.2 i).1,ref i,(term x.1.2 i).2)).2.1 := by
        rw [hr]
        exact hprefix (i + 1) hi
      rw [step_exact term x.1 (1, ref i) i hb (hterm i hl) hy]
      rw [hr]
      simp [Service.scalar]
  exact loop _ le_rfl

end Engine.RationalWords.IndexFold
