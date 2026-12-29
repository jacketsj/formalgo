import Engine.MethodCompiler
import Engine.MethodFoldCompiler
import MachineKit.QuoteProgram
import Engine.Portable

/-! A structured-input, dependent-service right fold compiled by the
framework without an application-specific representation proof. -/
namespace MethodFoldTest
open Engine

inductive Question where
  | mul (a b : Nat)
  | add (a b : Nat)

def value : Question → Nat
  | .mul a b => a * b
  | .add a b => a + b

abbrev Reply (q : Question) := {z : Nat // z = value q}

def serve (q : Question) : Plan (Reply q) := .event 1 ⟨value q, rfl⟩

abbrev Input := List Nat × Nat × Nat

def elements (x : Input) : List Nat := x.1

def element (x : Input) (a : Nat) : Method Reply Nat := do
  let r ← Method.ask (.mul x.2.1 a)
  pure r.val

def combine (_ : Input) (a s : Nat) : Method Reply Nat := do
  let r ← Method.ask (.add a s)
  pure r.val

def seed (x : Input) : Method Reply Nat := pure x.2.2

theorem correct : Method.Solves
    (fun x => Method.foldMaprM (element x) (combine x) (seed x) (elements x))
    (fun x result => result = x.1.foldr (fun a s => x.2.1 * a + s) x.2.2) := by
  intro x
  suffices ∀ xs : List Nat, (Method.foldMaprM (element x) (combine x) (seed x) xs).Ensures
    (fun result => result = xs.foldr (fun a s => x.2.1 * a + s) x.2.2) from this x.1
  intro xs
  induction xs with
  | nil => exact rfl
  | cons a rest ih =>
    simp only [Method.foldMaprM, element, combine, Method.ensures_bind, Method.ensures_ask,
      Method.ensures_pure, List.foldr_cons]
    intro b
    exact ih.weaken (fun r hr c => by rw [c.property, b.property, hr]; rfl)

build_all compiled from correct using serve
#machine_check compiled.word
#machine_check compiled.integer
#machine_check compiled.real

end MethodFoldTest
