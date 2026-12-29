import Engine.TraverseCompiler
import Engine.Visit

namespace Applications.Release
open Engine.Access

def releaseStart : Request := fun _ i x => if x = 0 then pure i else do
  write i x
  pure 0

def releaseStep : Request := fun _ i _ => do
  let v ← read i
  if v = 0 then pure 0 else do
    write i 0
    pure (i - 1)

def releaseFinish : Request := fun _ i _ => pure i

def p : Traversal := ⟨releaseStart, releaseStep, releaseFinish⟩

theorem release_preserves (n x fuel j k : ℕ) (a : Array ℕ) (h : j < k) :
    cell ((walk releaseStep n x fuel j).run a).2 k = cell a k := by
  have inv := walk_preserves (f := releaseStep) (n := n) (x := x)
    (fun i b => i < k ∧ cell b k = cell a k) (by
      intro i b hi ⟨hik, heq⟩
      visit_step [releaseStep]) fuel j a ⟨h, rfl⟩
  exact inv.2

derive_machine fast for p.linearSpec

example : run p.request (5, [(3, 1), (2, 1), (3, 0), (3, 0)]) = [0, 0, 0, 0] := by decide

end Applications.Release
