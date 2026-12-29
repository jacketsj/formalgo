import Engine.Library.ForestWords.Plan

/-! The physical DFS table allocations are preserved on every
raw execution, even for malformed endpoint or incidence data.
This supplies unconditional downstream work bounds. -/

namespace Engine.Library.ForestWords

-- Sketch: Every completion-buffer push replaces one allocated
-- cell, while all other traversal branches retain its array.
theorem advance_done_length (x : Input) (s : State) :
    (done (advance x s)).2.length=(done s).2.length := by
  unfold advance
  split
  · try dsimp only []
    split
    · try dsimp only []
      split <;> rfl
    · rfl
  · try dsimp only []
    split
    · try dsimp only []
      split <;> rfl
    · change ((done s).2.set (done s).1 _).length=(done s).2.length
      exact List.length_set

-- Sketch: Every possible parent patch preserves the originally
-- allocated vertex array.
theorem advance_parent_length (x : Input) (s : State) :
    (parents (advance x s)).length=(parents s).length := by
  unfold advance
  split
  · try dsimp only []
    split
    · try dsimp only []
      split <;> rfl
    · rfl
  · try dsimp only []
    split
    · try dsimp only []
      split
      · change ((parents s).set _ _).length=(parents s).length
        exact List.length_set
      · rfl
    · rfl

-- Sketch: Induct over actual iteration prefixes using the local
-- fixed-allocation property.
theorem output_length (x : Input) :
    (output x).1.length=vertices x ∧ (output x).2.length=vertices x := by
  have h (k : ℕ) :
      (parents ((advance x)^[k] (start x))).length=vertices x ∧
      (done ((advance x)^[k] (start x))).2.length=vertices x := by
    induction k with
    | zero => simp [start,parents,done,BoundedStack.empty]
    | succ k ih =>
      rw [Function.iterate_succ_apply',advance_parent_length,advance_done_length]
      exact ih
  exact h (ticks x)

-- Sketch: The retained endpoint count is the requested
-- physical allocation count of the prepared graph.
theorem graphOutput_length (x : GraphInput) :
    (graphOutput x).1.length=x.1.1 ∧ (graphOutput x).2.length=x.1.1 :=
  output_length (x,ArcRowsWords.output x.1)

end Engine.Library.ForestWords
