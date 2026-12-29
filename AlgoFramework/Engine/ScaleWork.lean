import Engine.LoopSubstitution

/-! Charge a step by the number of powers of two it crosses. It suffices
to enclose each charged interval between the old and new values of a
nonincreasing measure. The measure need not be the one used to count steps. -/

namespace Engine

/-- Width in binary scales. A reversed interval contributes no work. -/
def levels (upper lower : Nat) : Nat := upper.log2 - lower.log2

theorem levels_mono {a b c d : Nat} (hi : a ≤ c) (lo : d ≤ b) :
    levels a b ≤ levels c d := by
  have mono : ∀ {x y : Nat}, x ≤ y → x.log2 ≤ y.log2 := by
    intro x y h
    by_cases hx : x = 0
    · simp [hx]
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hx) h)
  have h₁ := mono hi
  have h₂ := mono lo
  unfold levels
  omega

namespace Kernel.RunsIn

variable {A S B : Type} {init : A → S} {g : S → Prop} {next : S → S}
    {answer : S → B} {goal : A → B → Prop} {work : A → Nat}

/-- A proof counting updates lifts to one paying for the scales crossed
by each update. The three inequalities involve only the original states. -/
theorem scales (h : (recurrence init g (act next) answer).RunsIn goal work)
    (upper lower measure : S → Nat)
    (step : ∀ s, g s → upper s ≤ measure s ∧ measure (next s) ≤ lower s ∧
      measure (next s) ≤ measure s) :
    (recurrence init g (call next (fun s => levels (upper s) (lower s))) answer).RunsIn
      goal (fun x => work x + (measure (init x)).log2) :=
  h.repriceRecurrence_log2 _ measure 0 (fun s hg => (step s hg).2.2) fun s hg => by
    rw [Nat.zero_add]
    exact levels_mono (step s hg).1 (step s hg).2.1

end Kernel.RunsIn
end Engine
