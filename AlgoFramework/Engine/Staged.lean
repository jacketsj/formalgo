import Engine.History

/-! Staged iteration. A logical step may first compute an intermediate
result which several later observations need. Its initial contents do
not affect the mathematical state. -/
namespace Engine.History

variable {S A : Type*} (produce : S → A) (consume : S → A → S)

/-- Alternate computing an intermediate result and using it. -/
def stagedStep (z : Nat × S × A) : Nat × S × A :=
  if z.1 = 0 then (1, z.2.1, produce z.2.1)
  else (0, consume z.2.1 z.2.2, z.2.2)

def staged (init : S) (scratch : A) (T : Nat) : S :=
  (atStep (stagedStep produce consume) (0, init, scratch) (T * 2)).2.1

/-- Fold both halves back into a single update for all correctness proofs. -/
theorem staged_eq (init : S) (scratch : A) (T : Nat) :
    staged produce consume init scratch T =
    atStep (fun s => consume s (produce s)) init T := by
  let z := fun t => atStep (stagedStep produce consume) (0, init, scratch) (t * 2)
  have h (n : Nat) :
      (z n).1 = 0 ∧ (z n).2.1 = atStep (fun s => consume s (produce s)) init n := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have hstep : z (n+1) = stagedStep produce consume (stagedStep produce consume (z n)) := by
        simp only [z, Nat.succ_mul, atStep_succ]
      rw [hstep, atStep_succ]
      simp [stagedStep, ih.1, ih.2]
  exact (h T).2

end Engine.History
