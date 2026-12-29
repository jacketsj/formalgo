import BlockFlow.Impl.CMGSelector.SelectWordMachine

/-! Both physical selector branches have a right-cut cursor
of at most the public number of active entries. This is an
all-path structural bound, independent of guarded scalar
success or the actual sign of the energy. -/

namespace BlockFlow.Impl.CMGSelector.SelectWords

open Engine

-- Sketch: Every classified active row increments a cursor
-- at most once while retaining its fixed allocation.
theorem cursor_bound (z : ThresholdAssemble.Env) :
    let o := (ThresholdAssemble.assembled z).2
    o.2.1.1 ≤ ThresholdAssemble.count z ∧ o.2.2.1 ≤ ThresholdAssemble.count z ∧
    o.2.1.2.length=ThresholdAssemble.count z ∧ o.2.2.2.length=ThresholdAssemble.count z := by
  have aux (j : Nat) :
      let s := (List.range j).foldl (ThresholdAssemble.step z) (ThresholdAssemble.seed z)
      s.2.1.1 ≤ j ∧ s.2.2.1 ≤ j ∧ s.2.1.2.length=ThresholdAssemble.count z ∧ s.2.2.2.length=ThresholdAssemble.count z := by
    induction j with
    | zero => simp [ThresholdAssemble.seed]
    | succ j ih =>
      dsimp only at ih ⊢
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      let s := (List.range j).foldl (ThresholdAssemble.step z) (ThresholdAssemble.seed z)
      change s.2.1.1 ≤ j ∧ s.2.2.1 ≤ j ∧ _ at ih
      change (ThresholdAssemble.step z s j).2.1.1 ≤ j+1 ∧ (ThresholdAssemble.step z s j).2.2.1 ≤ j+1 ∧ _
      unfold ThresholdAssemble.step
      dsimp only
      split_ifs <;> unfold ThresholdAssemble.append <;> (try simp only [List.length_set]) <;> refine ⟨?_,?_,ih.2.2.1,ih.2.2.2⟩ <;> omega
  exact aux _

-- Sketch: The zero-energy branch emits exactly the whole
-- active list on the right. The positive branch's two
-- classified cursors satisfy the active count envelope.
theorem shape (x : Input) : (output x).2.2.2.1 ≤ x.2.2.1 ∧ (output x).2.2.2.1 ≤ (output x).2.2.2.2.length := by
  let z := PrefixWords.output x
  change (FinishWords.output z).2.2.2.1 ≤ x.2.2.1 ∧ (FinishWords.output z).2.2.2.1 ≤ (FinishWords.output z).2.2.2.2.length
  unfold FinishWords.output
  split
  · exact ⟨le_rfl,by simp [FinishWords.zeroCut,z]⟩
  · let a := (FinishWords.assemblePrepare (FinishWords.threshold (FinishWords.parameter z))).1
    let u := ThresholdAssemble.env (ThresholdAssemble.summed a)
    have h := cursor_bound u
    have he : ThresholdAssemble.count u=x.2.2.1 := rfl
    change (ThresholdAssemble.assembled u).2.2.2.1 ≤ x.2.2.1 ∧ (ThresholdAssemble.assembled u).2.2.2.1 ≤ (ThresholdAssemble.assembled u).2.2.2.2.length
    exact ⟨h.2.1.trans_eq he,h.2.1.trans_eq h.2.2.2.symm⟩

end BlockFlow.Impl.CMGSelector.SelectWords
