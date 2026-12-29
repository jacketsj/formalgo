import Engine.TraverseCompiler
import Engine.Decrease
import Engine.Weight

namespace Drain
open Engine.Access

def start : Request := fun _ i x => if x = 0 then pure i else do
  write i x
  pure 0

def step : Request := fun _ i _ => do
  let j ← Engine.Access.read i
  write i 0
  pure j

def finish : Request := fun _ i _ => pure i

def p : Traversal := ⟨start, step, finish⟩

private def weight (x : ℕ) : ℕ := if x = 0 then 0 else 1
private def potential := totalWeight weight

theorem linear : p.Linear := by
  apply Traversal.byDecrease p potential 1
  · intro n
    simp [potential, weight]
  · intro n i x a
    change potential ((start n i x).run a).2 ≤ potential a + 1
    unfold start
    split
    · simp only [pure_end]
      omega
    · simp only [write_bind, pure_end]
      have hw := weight_write weight a i x
      by_cases hi : i < a.size
      · simp [hi, weight] at hw
        unfold potential
        split at hw <;> omega
      · simp [potential, Array.setIfInBounds, hi]
  · intro n i x a _
    change potential ((step n i x).run a).2 ≤ potential a ∧
      (((step n i x).run a).1 ≠ 0 → potential ((step n i x).run a).2 < potential a)
    access_step [step]
    have hw := weight_write weight a i 0
    by_cases hi : i < a.size
    · by_cases hc : cell a i = 0 <;> simp [hi, weight, hc] at hw <;>
        simp [potential, hc] <;> omega
    · have hc : cell a i = 0 := by simp [cell, hi]
      simp [potential, Array.setIfInBounds, hi, hc]
  · intro n i x a
    change potential ((finish n i x).run a).2 ≤ potential a + 1
    simp only [finish, pure_end]
    omega

derive_machine fast for linear.spec

example : run p.request (3, [(1, 2), (2, 1), (1, 0), (1, 0), (2, 0)]) =
    [0, 0, 0, 0, 0] := by decide

end Drain
