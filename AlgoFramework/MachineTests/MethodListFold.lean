import Engine.MethodListFoldCompiler

/-! Compile a finite-coordinate result constructed by a monadic left fold.
Repeated keys update the current cell; the original predicate is retained
through the output-domain certificate. -/
namespace MethodListFoldTest
open Engine

def Reply (q : Nat × Nat) := {x : Nat // x = q.1 + q.2}
def serve (q : Nat × Nat) : Plan (Reply q) := .event 1 ⟨q.1 + q.2,rfl⟩

abbrev Input := List (Fin 3) × (Fin 3 → Nat)

def step (x : Input) (s : Fin 3 → Nat) (i : Fin 3) : Method Reply (Fin 3 → Nat) := do
  let v ← Method.ask (s i, x.2 i)
  pure (Function.update s i v.val)

def code (x : Input) : Method Reply (Fin 3 → Nat) :=
  x.1.foldlM (step x) (fun _ => 0)

theorem correct : Method.Solves code (fun x r =>
    r = x.1.foldl (fun s i => Function.update s i (s i + x.2 i)) (fun _ => 0)) := by
  intro x
  unfold code
  suffices ∀ (xs : List (Fin 3)) (s : Fin 3 → Nat),
    (xs.foldlM (step x) s).Ensures (fun r =>
      r = xs.foldl (fun s i => Function.update s i (s i + x.2 i)) s) from this x.1 _
  intro xs
  induction xs with
  | nil => intro s; exact rfl
  | cons i rest ih =>
    intro s
    simp only [List.foldlM_cons, List.foldl_cons, step, Method.ensures_bind, Method.ensures_ask,
      Method.ensures_pure]
    intro v
    rw [v.property]
    exact ih _

build_all compiled from lower_method% (Method.Solves.function correct (Provider.stateless serve))
#machine_check compiled.word
#machine_check compiled.integer
#machine_check compiled.real

end MethodListFoldTest
