import Engine.Procedure
import Engine.Library.StoredProgram

/-! # From local procedures to a persistent device

All operations in one service use the same persistent store. The device
keeps the logical state and a fixed amount of private workspace per static
call site. A nested call can return an arbitrary represented result. -/

namespace Engine.Stored.Program
open BinaryStore

variable {α A B C X Y Z : Type} {s : Stored α A X} {t : Stored α B Y}
  {u : Stored α C Z} {f : A → Charged B}

/-- Extensional equality of action and price suffices for replacement. -/
def congr (p : Program s t f) {g : A → Charged B} (h : ∀ a, f a = g a) :
    Program s t g where
  code := p.code
  factor := p.factor
  ok := fun {x a} hx => by rw [← h]; exact p.ok hx

/-- Evaluate the actual argument, then call a procedure. -/
def prepare {arg : C → A} (p : Program s t f) (input : Write u s arg) :
    Program u t (fun a => f (arg a)) :=
  ((action input).thenDo p).congr (fun _ => Charged.free_thenDo _ _)

section Decision

variable {F G : Type} {frame : Stored α F G}
  [Inhabited A] [Inhabited B] [Inhabited F] [Inhabited X] [Inhabited Y] [Inhabited G]

def ranked (q : Ranked A F B) (step : DecisionCode s s frame t q.step)
    (resume : Write (frame.prod t) t (fun x => q.resume x.1 x.2)) :
    Program s t q.call :=
  recurse step resume q.solves

end Decision

section Tree

variable {F G : Type} {frame : Stored α F G}
  [Inhabited A] [Inhabited B] [Inhabited F] [Inhabited X] [Inhabited Y] [Inhabited G]

def structural (q : TreeRecursion α A F B)
    (step : DecisionCode (s.prod (tree α)) (s.prod (tree α)) frame t q.step)
    (resume : Write (frame.prod t) t (fun x => q.resume x.1 x.2)) :
    Program (s.prod (tree α)) t (fun x => q.call x.1 x.2) :=
  recurse step resume q.solves

end Tree

section Device

variable {S I O W : Type} {state : Stored α S W} {op : I × S → Charged (S × O)}
  (p : Program ((plain α I).prod state) (state.prod (plain α O)) op)

private def enter (z : ((Store α × W) × p.code.Scratch) × I) :
    ((Store α × I × W) × Nat) × p.code.Scratch :=
  (((z.1.1.1,z.2,z.1.1.2),0),z.1.2)

private def leave (z : ((Store α × W × O) × Nat) × p.code.Scratch) :
    ((Store α × W) × p.code.Scratch) × O :=
  (((z.1.1.1,z.1.1.2.1),z.2),z.1.1.2.2)

/-- Use a single initialized representation over a whole conversation. -/
def device (seed : Store α × W) : Device I O where
  State := (Store α × W) × p.code.Scratch
  start := (seed,p.code.start)
  call := ((p.code.run Nat).prepare p.enter).map p.leave

theorem implements {seed : Store α × W} {initial : S} (init : StateRep state seed initial) :
    Device.Implements initial (fun i s => (op (i,s)).value) (fun i s => (op (i,s)).cost)
      (p.device seed) := by
  let rep (x : (p.device seed).State) (a : S) := StateRep state x.1 a ∧ x.2 = p.code.start
  refine ⟨p.factor + 2, rep, ⟨init, rfl⟩, ?_⟩
  rintro i ⟨x,w⟩ a ⟨hx,eq⟩
  change w = p.code.start at eq
  subst w
  have input : StateRep ((plain α I).prod state) (x.1,i,x.2) (i,a) := ⟨hx.1,rfl,hx.2⟩
  have run := (p.ok input (0 : Nat)).prepare p.enter (x := ((x,p.code.start),i))
  refine (run.map p.leave (fun _ hy =>
    ⟨⟨⟨hy.1.1.1,hy.1.1.2.1⟩,hy.2.2⟩,hy.1.1.2.2⟩)).weaken (fun _ hy => hy) ?_
  change 1 + p.factor * ((op (i,a)).cost + 1) + 1 ≤ (p.factor + 2) * ((op (i,a)).cost + 1)
  rw [Nat.add_mul]
  omega

theorem fromEmpty {op : I × BinaryTree α → Charged (BinaryTree α × O)}
    (q : Program ((plain α I).prod (tree α)) ((tree α).prod (plain α O)) op) :
    Device.Implements BinaryTree.nil (fun i s => (op (i,s)).value)
      (fun i s => (op (i,s)).cost) (q.device ([],0)) :=
  q.implements ⟨WellFormed.empty, Rep.empty []⟩

end Device
end Engine.Stored.Program
