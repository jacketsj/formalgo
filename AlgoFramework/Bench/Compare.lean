import Engine.Compile

namespace Compare
open Engine Formalgo

abbrev myIteration : Iteration (ℕ × ℕ) ℕ where
  test := fun x => if x.1 < x.2 then 1 else 0
  next := fun x => (x.2, x.1)
  result := fun x => x.1

def myGoal : IOSpec (ℕ × ℕ) ℕ := ⟨fun x y => y = max x.1 x.2⟩

theorem correct : myIteration.Solves myGoal (fun _ => 1) := by
  intro ⟨a, b⟩
  by_cases h : a < b
  · refine ⟨(b, a), 1, .step ?_ (.done ?_), by simp, ?_⟩
    · simp [h]
    · simp [Nat.not_lt_of_ge (Nat.le_of_lt h)]
    · simp [myGoal, max_eq_right (Nat.le_of_lt h)]
  · refine ⟨(a, b), 0, .done ?_, by simp, ?_⟩
    · simp [h]
    · simp [myGoal, max_eq_left (Nat.le_of_not_gt h)]

derive_machine fast from correct
#machine_check fast
end Compare
