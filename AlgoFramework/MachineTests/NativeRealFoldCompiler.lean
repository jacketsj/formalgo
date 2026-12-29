import Engine.NativeRealFoldCompiler

/-! The native backend starts from the same high-level Method theorem as
the portable backend. The service closes to real division and subtraction;
the compiler identifies the real coordinate families and carries the
original postcondition through to a real machine theorem. -/
namespace NativeRealCompilerTest
open Engine

structure Input where
  n : Nat
  values : Fin n → ℝ
  divisors : Fin n → ℝ
  order : List (Fin n)
  initial : ℝ
  unused : List ℕ

inductive Request where
  | div (a b : ℝ)
  | sub (a b : ℝ)

noncomputable def answer : Request → ℝ
  | .div a b => a / b
  | .sub a b => a - b

abbrev Reply (q : Request) := {v : ℝ // v = answer q}

noncomputable def serve (q : Request) : Plan (Reply q) := .event 1 ⟨answer q, rfl⟩

def element (x : Input) (i : Fin x.n) : Method Reply ℝ := do
  let r ← Method.ask (.div (x.values i) (x.divisors i))
  pure r.val

def combine (a s : ℝ) : Method Reply ℝ := do
  let r ← Method.ask (.sub a s)
  pure r.val

theorem correct : Method.Solves
    (fun x : Input => Method.foldMaprM (element x) combine (pure x.initial) x.order)
    (fun x r => r = x.order.foldr (fun i s => x.values i / x.divisors i - s) x.initial) := by
  intro x
  suffices ∀ xs : List (Fin x.n),
      (Method.foldMaprM (element x) combine (pure x.initial) xs).Ensures
        (fun r => r = xs.foldr (fun i s => x.values i / x.divisors i - s) x.initial)
      from this x.order
  intro xs
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [Method.foldMaprM, element, combine, Method.ensures_bind, Method.ensures_ask,
      Method.ensures_pure, List.foldr_cons]
    intro b
    exact ih.weaken (fun r hr c => by rw [c.property, b.property, hr]; rfl)

build_native_real compiled from lower_method% (Method.Solves.foldMaprFunction correct serve)
#machine_check compiled

-- Empty dimension, zero divisor, repeated indices and arbitrary order are
-- allowed by the theorem; division is Lean's total field division.
noncomputable def sample : Input :=
  ⟨2, fun i => if i.val = 0 then 3 else 5, fun i => if i.val = 0 then 0 else 2, [1, 0, 1], 0, [7]⟩

example : sample.order.foldr (fun i s => sample.values i / sample.divisors i - s)
    sample.initial = 5 := by
  change (5 : ℝ) / 2 - (3 / 0 - (5 / 2 - 0)) = 5
  norm_num

end NativeRealCompilerTest
