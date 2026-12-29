import Engine.Visit
import Engine.TraverseCompiler

namespace Ancestors
open Engine.Access

def start : Request := fun _ i x => do
  if x = 0 then pure i else
    write i x
    pure 0

def step : Request := fun _ i _ => do
  let tag ← read i
  if tag = 0 then pure 0 else
    write i 0
    pure (i / 2)

def finish : Request := fun _ i _ => pure i

def p : Traversal := ⟨start, step, finish⟩

theorem preserves (n x fuel i k : ℕ) (a : Array ℕ) (h : i < k) :
    let out := (walk step n x fuel i).run a
    out.2[k]?.getD 0 = a[k]?.getD 0 := by
  have inv := walk_preserves (f := step) (n := n) (x := x)
    (fun j b => j < k ∧ b[k]?.getD 0 = a[k]?.getD 0) (by
      intro j b hj hinv
      visit_step [step]) fuel i a ⟨h, rfl⟩
  exact inv.2

example : (p.request 4 2 1).run #[0, 0, 0, 0] = (0, #[0, 0, 1, 0]) := by decide

derive_machine fast for p.linearSpec
end Ancestors
