import Engine.Leftist
import Engine.Worklist
import Mathlib.Data.Nat.Log

namespace Engine.Priority.Leftist

universe u v
variable {A : Type u} {S : Type v} (key : A → ℕ)

def meter : Worklist.Meter (queue key) where
  push := pushCount key
  pop := popCount key
  push_eq := fun _ _ => rfl
  pop_eq := fun _ => rfl

/-- Every generated item is paid for by a drop in the potential.
A leftist queue then supplies the comparison bound for the whole execution. -/
theorem worklist (expand : S → A → S × List A) (potential : S → ℕ)
    (pays : ∀ s x, (expand s x).2.length + potential (expand s x).1 ≤ potential s)
    (fuel : ℕ) (s : S) (seed : List A) :
    let m := seed.length + potential s
    let r := Worklist.run (meter key) expand fuel s seed
    r.pushes ≤ m ∧ r.pops ≤ m ∧ r.charge ≤ (1 + 3 * Nat.log 2 (m+1)) * m := by
  let m := seed.length + potential s
  have eq : 1 + 3 * Nat.log 2 (m+1) = 1 + (m+1).log2 + 2 * (m+1).log2 := by
    rw [Nat.log2_eq_log_two]
    omega
  dsimp only
  rw [show 1 + 3 * Nat.log 2 (seed.length + potential s + 1) = _ from eq]
  refine Worklist.run_bound (meter key) expand potential m _ _ pays ?_ ?_ fuel s seed le_rfl
  · intro x q hq hlen
    exact Nat.le_trans (push_comparisons key x q hq)
      (Nat.add_le_add_left (Queue.log2_succ_le hlen) 1)
  · intro q x r c hq hlen hp
    exact Nat.le_trans (pop_comparisons key hq hp)
      (Nat.mul_le_mul_left 2 (Queue.log2_succ_le hlen))

end Engine.Priority.Leftist
