import Engine.Library.EulerWords.Plan

/-! The orientation table retains its original allocation
on every raw traversal prefix, regardless of its enabled mask. -/

namespace Engine.Library.EulerWords
open Engine

-- Sketch: A fresh orientation is one indexed replacement
-- and every other branch retains the same array.
theorem advance_marks_length (x : Input) (s : State) :
    (marks (advance x s)).length=(marks s).length := by
  unfold advance
  split
  · try dsimp only []
    split
    · try dsimp only []
      split
      · change ((marks s).set _ _).length=(marks s).length
        exact List.length_set
      · rfl
    · rfl
  · rfl

-- Sketch: The original fixed allocation is retained throughout
-- the actual public tick iteration.
theorem output_length (x : Input) : (output x).length=ForestWords.edges x := by
  have h (k : ℕ) : (marks ((advance x)^[k] (start x))).length=ForestWords.edges x := by
    induction k with
    | zero => simp [marks,start]
    | succ k ih => rw [Function.iterate_succ_apply',advance_marks_length]; exact ih
  exact h (ticks x)

end Engine.Library.EulerWords
