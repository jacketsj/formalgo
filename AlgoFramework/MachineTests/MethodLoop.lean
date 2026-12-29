import Engine.MethodLoopCompiler

/-! A bounded method loop whose step calls a second, data-dependent method
traversal. The compiler closes both loops through the same unit-state provider. -/
namespace MethodLoopTest
open Engine

def Reply (q : Nat × Nat) := {x : Nat // x = q.1 - q.2}

def serve (q : Nat × Nat) : Plan (Reply q) := .event 1 ⟨q.1 - q.2,rfl⟩

def combine (a s : Nat) : Method Reply Nat := do
  let r ← Method.ask (a,s)
  pure r.val

def pass (xs : List Nat) (s : Nat) : Method Reply Nat :=
  Method.foldMaprM pure combine (pure s) xs

abbrev Input := List Nat × Nat × Nat

def code (x : Input) : Method Reply Nat :=
  Method.iterateM (pass x.1) x.2.1 x.2.2

theorem pass_ok (xs : List Nat) (s : Nat) :
    (pass xs s).Ensures (fun r => r = xs.foldr (· - ·) s) := by
  unfold pass
  induction xs with
  | nil => exact rfl
  | cons a rest ih =>
    simp only [Method.foldMaprM, Method.ensures_bind, Method.ensures_pure,
      combine, Method.ensures_ask, List.foldr_cons]
    exact ih.weaken (fun r hr c => by rw [c.property, hr])

theorem correct : Method.Solves code
    (fun x r => r = Nat.iterate (fun s => x.1.foldr (· - ·) s) x.2.1 x.2.2) := by
  intro x
  unfold code
  suffices ∀ n s, (Method.iterateM (pass x.1) n s).Ensures
    (fun r => r = Nat.iterate (fun s => x.1.foldr (· - ·) s) n s) from this x.2.1 x.2.2
  intro n
  induction n with
  | zero => intro s; exact rfl
  | succ n ih =>
    intro s
    rw [Method.iterateM, Method.ensures_bind, Function.iterate_succ_apply]
    exact (pass_ok x.1 s).weaken (fun z hz => hz.symm ▸ ih _)

build_all compiled from lower_method% (Method.Solves.function correct (Provider.stateless serve))
#machine_check compiled.word
#machine_check compiled.integer
#machine_check compiled.real

end MethodLoopTest
