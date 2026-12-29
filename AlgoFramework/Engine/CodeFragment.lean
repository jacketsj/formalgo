import Formalgo.Core.Algorithm
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! A compositional instruction fragment with a distinguished exit. The
fragment contains only a finite control graph and the original machine
instructions. It can be sequenced with another fragment or used as a loop
body. The run relation is defined using the target's instruction semantics,
so a failed address check cannot silently become a successful instruction.
-/

namespace Engine

open Formalgo

structure CodeFragment (I : Type) where
  PC : Type
  finite : Fintype PC
  entry : Option PC
  instruction : PC → I
  next : PC → Bool → Option PC

namespace CodeFragment

variable {I A V : Type}

/-- Execute a fragment from a given control point, stopping at its exit.
Every transition consumes one machine instruction. -/
inductive Trace (f : CodeFragment I) (sem : Semantics I Bool (Tape A V)) :
    Option f.PC → Tape A V → Tape A V → Nat → Prop
  | exit (t : Tape A V) : Trace f sem none t t 0
  | step {pc : f.PC} {t mid out : Tape A V} {b : Bool} {k : Nat}
      (h : sem.exec (f.instruction pc) t = (some b, mid))
      (tail : Trace f sem (f.next pc b) mid out k) :
      Trace f sem (some pc) t out (k + 1)

def Runs (f : CodeFragment I) (sem : Semantics I Bool (Tape A V))
    (t u : Tape A V) (k : Nat) : Prop := f.Trace sem f.entry t u k

/-- The distinguished exit becomes one halt instruction. -/
def program (f : CodeFragment I) (halt : I) :
    @Program (Option f.PC) I Bool (letI := f.finite; inferInstance) _ := by
  letI := f.finite
  exact {
    init := f.entry
    instruction := fun pc => match pc with | none => halt | some pc => f.instruction pc
    next := fun pc b => match pc with | none => none | some pc => f.next pc b }

/-- A fragment trace is already an execution of its final machine program,
with one additional step for the halt instruction. -/
theorem Trace.halts {f : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u : Tape A V} {pc : Option f.PC} {k : Nat}
    (h : f.Trace sem pc t u k) (halt : I) (hh : ∀ s, sem.exec halt s = (none, s)) :
    letI := f.finite
    (f.program halt).run sem (k + 1) ⟨pc, t⟩ = .halted ⟨none, u⟩ := by
  letI := f.finite
  induction h with
  | exit t => simp [Program.run, Program.step, program, hh]
  | @step pc t mid out b k hs tail ih =>
    rw [Program.run]
    simp only [Program.step, program, hs]
    exact ih

/-- The empty fragment immediately transfers control to its continuation. -/
def skip (I : Type) : CodeFragment I where
  PC := Empty
  finite := inferInstance
  entry := none
  instruction := Empty.elim
  next pc _ := pc.elim

def single (i : I) : CodeFragment I where
  PC := Unit
  finite := inferInstance
  entry := some ()
  instruction _ := i
  next _ _ := none

theorem runs_skip (sem : Semantics I Bool (Tape A V)) (t : Tape A V) : (skip I).Runs sem t t 0 :=
  Trace.exit _

theorem runs_single {sem : Semantics I Bool (Tape A V)} {i : I} {t u : Tape A V} {b : Bool}
    (h : sem.exec i t = (some b, u)) : (single i).Runs sem t u 1 :=
  Trace.step h (Trace.exit _)

private def left (f g : CodeFragment I) (pc : Option f.PC) : Option (f.PC ⊕ g.PC) :=
  match pc with
  | none => g.entry.map Sum.inr
  | some pc => some (.inl pc)

/-- Sequential composition uses disjoint finite control-point types. -/
def thenDo (f g : CodeFragment I) : CodeFragment I where
  PC := f.PC ⊕ g.PC
  finite := letI := f.finite; letI := g.finite; inferInstance
  entry := left f g f.entry
  instruction := Sum.elim f.instruction g.instruction
  next pc b := match pc with
    | .inl pc => left f g (f.next pc b)
    | .inr pc => (g.next pc b).map Sum.inr

private theorem seq_right {f g : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {pc : Option g.PC} {t u : Tape A V} {k : Nat} (h : g.Trace sem pc t u k) :
    (f.thenDo g).Trace sem (pc.map Sum.inr) t u k := by
  induction h with
  | exit t => exact .exit t
  | step hs _ ih => exact .step hs ih

private theorem seq_left {f g : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {pc : Option f.PC} {t u v : Tape A V} {k l : Nat}
    (h : f.Trace sem pc t u k) (hg : g.Runs sem u v l) :
    (f.thenDo g).Trace sem (left f g pc) t v (k + l) := by
  induction h with
  | exit t =>
    rw [Nat.zero_add]
    exact seq_right (f := f) hg
  | @step pc t mid out b k hs tail ih =>
    rw [Nat.add_right_comm k 1 l]
    exact Trace.step hs (ih hg)

theorem Runs.thenDo {f g : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u v : Tape A V} {k l : Nat} (h : f.Runs sem t u k) (hg : g.Runs sem u v l) :
    (f.thenDo g).Runs sem t v (k + l) := seq_left h hg

/-- A test instruction controls the branch and transfers to the corresponding
fragment. The branch may use the test's updated tape. -/
def choose (test : I) (yes no : CodeFragment I) : CodeFragment I where
  PC := Unit ⊕ (yes.PC ⊕ no.PC)
  finite := letI := yes.finite; letI := no.finite; inferInstance
  entry := some (.inl ())
  instruction := Sum.elim (fun _ => test) (Sum.elim yes.instruction no.instruction)
  next pc b := match pc with
    | .inl _ => if b then yes.entry.map (Sum.inr ∘ Sum.inl) else no.entry.map (Sum.inr ∘ Sum.inr)
    | .inr (.inl pc) => (yes.next pc b).map (Sum.inr ∘ Sum.inl)
    | .inr (.inr pc) => (no.next pc b).map (Sum.inr ∘ Sum.inr)

private theorem choose_yes {test : I} {yes no : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {pc : Option yes.PC} {t u : Tape A V} {k : Nat} (h : yes.Trace sem pc t u k) :
    (choose test yes no).Trace sem (pc.map (Sum.inr ∘ Sum.inl)) t u k := by
  induction h with
  | exit t => exact .exit t
  | step hs _ ih => exact .step hs ih

private theorem choose_no {test : I} {yes no : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {pc : Option no.PC} {t u : Tape A V} {k : Nat} (h : no.Trace sem pc t u k) :
    (choose test yes no).Trace sem (pc.map (Sum.inr ∘ Sum.inr)) t u k := by
  induction h with
  | exit t => exact .exit t
  | step hs _ ih => exact .step hs ih

/-- Successful true test followed by its selected branch. -/
theorem Runs.choose_true {test : I} {yes no : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u v : Tape A V} {k : Nat} (ht : sem.exec test t = (some true, u))
    (h : yes.Runs sem u v k) : (choose test yes no).Runs sem t v (k + 1) :=
  Trace.step ht (choose_yes h)

/-- Successful false test followed by its selected branch. -/
theorem Runs.choose_false {test : I} {yes no : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u v : Tape A V} {k : Nat} (ht : sem.exec test t = (some false, u))
    (h : no.Runs sem u v k) : (choose test yes no).Runs sem t v (k + 1) :=
  Trace.step ht (choose_no h)

private def back (f : CodeFragment I) (pc : Option f.PC) : Option (Unit ⊕ f.PC) :=
  match pc with | none => some (.inl ()) | some pc => some (.inr pc)

/-- Repeat while the test returns true. Each body exit transfers back to the
test, while a false test transfers to the fragment exit. -/
def loop (test : I) (body : CodeFragment I) : CodeFragment I where
  PC := Unit ⊕ body.PC
  finite := letI := body.finite; inferInstance
  entry := some (.inl ())
  instruction := Sum.elim (fun _ => test) body.instruction
  next pc b := match pc with
    | .inl _ => if b then back body body.entry else none
    | .inr pc => back body (body.next pc b)

private theorem loop_body {test : I} {body : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {pc : Option body.PC} {t u v : Tape A V} {k l : Nat}
    (h : body.Trace sem pc t u k) (tail : (loop test body).Runs sem u v l) :
    (loop test body).Trace sem (back body pc) t v (k + l) := by
  induction h with
  | exit t => rw [Nat.zero_add]; exact tail
  | @step pc t mid out b k hs rest ih =>
    rw [Nat.add_right_comm k 1 l]
    exact Trace.step hs (ih tail)

/-- The final failed test is charged once. -/
theorem loop_stop {test : I} {body : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u : Tape A V} (h : sem.exec test t = (some false, u)) :
    (loop test body).Runs sem t u 1 := Trace.step h (Trace.exit _)

/-- One successful iteration followed by a run of the remaining loop. -/
theorem loop_step {test : I} {body : CodeFragment I} {sem : Semantics I Bool (Tape A V)}
    {t u v w : Tape A V} {k l : Nat} (h : sem.exec test t = (some true, u))
    (hb : body.Runs sem u v k) (tail : (loop test body).Runs sem v w l) :
    (loop test body).Runs sem t w (k + l + 1) := Trace.step h (loop_body hb tail)

end CodeFragment
end Engine
