import Engine.MethodFunctionCompiler
import MachineTests.MethodListFold
import MachineKit.WordDispatch

/-! Natural division is a supported TD word RAM arithmetic operation.
The word-only dispatcher publishes it without changing the common
portable backend's division-free requirement. -/
namespace WordDispatchTest
open Engine

theorem quotient : Method.FunctionSolves (fun x : Nat × Nat => x.1 / x.2)
    (fun x r => r = x.1 / x.2) := fun _ => rfl

build_word scalarDivision from quotient
#machine_check scalarDivision

/-- error: exact real target needs a division-free implementation -/
#guard_msgs in
set_option MachineKit.nativeDivision true in
build_all portableDivision from quotient

structure Input where
  n : Nat
  values : Fin n → Nat
  divisor : Nat
  order : List (Fin n)
  seed : Nat

inductive Request where
  | divide (a b : Nat)

def answer : Request → Nat
  | .divide a b => a / b

abbrev Reply (q : Request) := {a : Nat // a = answer q}
def serve (q : Request) : Plan (Reply q) := .event 1 ⟨answer q, rfl⟩

def element (x : Input) (i : Fin x.n) : Method Reply Nat := do
  let r ← Method.ask (.divide (x.values i) x.divisor)
  pure r.val

def combine (a s : Nat) : Method Reply Nat := pure (a + s)

theorem fold_correct : Method.Solves
    (fun x : Input => Method.foldMaprM (element x) combine (pure x.seed) x.order)
    (fun x r => r = x.order.foldr (fun i s => x.values i / x.divisor + s) x.seed) := by
  intro x
  suffices ∀ xs : List (Fin x.n),
    (Method.foldMaprM (element x) combine (pure x.seed) xs).Ensures
      (fun r => r = xs.foldr (fun i s => x.values i / x.divisor + s) x.seed) by exact this x.order
  intro xs
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [Method.foldMaprM, element, combine, Method.ensures_bind, Method.ensures_ask,
      Method.ensures_pure, List.foldr_cons]
    intro b
    exact ih.weaken (fun r hr => by rw [b.property, hr]; rfl)

build_word indexedDivision from lower_method% (Method.Solves.foldMaprFunction fold_correct serve)
#machine_check indexedDivision

-- A prior coordinate-family method exercises explicit domain codes on
-- both boundaries of the word-only machine theorem.
build_word indexedOutput from lower_method%
  (Method.Solves.function MethodListFoldTest.correct (Provider.stateless MethodListFoldTest.serve))
#machine_check indexedOutput

end WordDispatchTest
