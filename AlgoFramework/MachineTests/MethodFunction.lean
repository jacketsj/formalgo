import Engine.MethodFunctionCompiler

/-! Exercise the indexed input frontend on a runtime dimension, a finite
coordinate function, and a noncommutative accumulator update. -/
namespace IndexedMethodTest
open Engine

structure Input where
  n : Nat
  weights : Fin n → Nat
  order : List (Fin n)
  seed : Nat

inductive Question where
  | mul (a b : Nat)
  | sub (a b : Nat)

def value : Question → Nat
  | .mul a b => a * b
  | .sub a b => a - b

abbrev Reply (q : Question) := {z : Nat // z = value q}

def serve (q : Question) : Plan (Reply q) := .event 1 ⟨value q, rfl⟩

def element (x : Input) (i : Fin x.n) : Method Reply Nat := do
  let r ← Method.ask (.mul 2 (x.weights i))
  pure r.val

def combine (a s : Nat) : Method Reply Nat := do
  let r ← Method.ask (.sub a s)
  pure r.val

theorem correct : Method.Solves
    (fun x : Input => Method.foldMaprM (element x) combine (pure x.seed) x.order)
    (fun x r => r = x.order.foldr (fun i s => 2 * x.weights i - s) x.seed) := by
  intro x
  suffices ∀ xs : List (Fin x.n),
      (Method.foldMaprM (element x) combine (pure x.seed) xs).Ensures
        (fun r => r = xs.foldr (fun i s => 2 * x.weights i - s) x.seed) from this x.order
  intro xs
  induction xs with
  | nil => exact rfl
  | cons a rest ih =>
    simp only [Method.foldMaprM, element, combine, Method.ensures_bind, Method.ensures_ask,
      Method.ensures_pure, List.foldr_cons]
    intro b
    exact ih.weaken (fun r hr c => by rw [c.property, b.property, hr]; rfl)

build_all compiled from lower_method% (Method.Solves.foldMaprFunction correct serve)
#machine_check compiled.word
#machine_check compiled.integer
#machine_check compiled.real

-- These witnesses exercise the empty dimension and a pair of different
-- traversal orders. Saturating subtraction makes direction observable.
def empty : Input := ⟨0, Fin.elim0, [], 17⟩

def forward : Input := ⟨2, fun i => if i.val = 0 then 4 else 1, [0, 1], 0⟩

def backward : Input := ⟨2, fun i => if i.val = 0 then 4 else 1, [1, 0], 0⟩

example : empty.order.foldr (fun i s => 2 * empty.weights i - s) empty.seed = 17 := rfl
example : forward.order.foldr (fun i s => 2 * forward.weights i - s) forward.seed = 6 := rfl
example : backward.order.foldr (fun i s => 2 * backward.weights i - s) backward.seed = 0 := rfl

-- The whole zero-sized collection has a total domain even though no
-- element of Fin 0 exists. The coordinate list and the index list both
-- have empty encodings.
example (xs : List (Fin 0)) : ((Inclusion.index 0).list.domain).encode xs = [] := by
  cases xs with
  | nil => rfl
  | cons i _ => exact Fin.elim0 i

example (f : Fin 0 → Nat) : (Domain.coords 0 Nat).encode f = [] := rfl

-- A fixed zero dimension also compiles. This requires no Inhabited (Fin 0).
theorem zero_correct : Method.Solves
    (fun x : List (Fin 0) × Nat => Method.foldMaprM
      (fun i => pure i.val) combine (pure x.2) x.1)
    (fun x r => r = x.2) := by
  rintro ⟨xs, seed⟩
  cases xs with
  | nil => exact rfl
  | cons i _ => exact Fin.elim0 i

build_all compiledZero from lower_method% (Method.Solves.foldMaprFunction zero_correct serve)
#machine_check compiledZero.word

end IndexedMethodTest
