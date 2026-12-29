import Engine.Library.ShortcutReversePipeline

/-! All-path output length of the actual sparse matching
pipeline. The greedy scan emits at most one row per occupied
handle; its fixed allocation is bounded by the original
record and pairing allowances even on malformed inputs. -/

namespace Engine.Library.ShortcutPipeline

open Engine Engine.Library ShortcutStoreWords ShortcutControlWords

theorem prune_shape (x : ShortcutPruneWords.Input) :
    let z := (ShortcutPruneWords.output x).2
    z.2.1≤z.2.2.length ∧ z.2.2.length=used (ShortcutPruneWords.store x) := by
  have aux (j : Nat) : let z := (List.range j).foldl (ShortcutPruneWords.step x) (ShortcutPruneWords.seed x)
      z.2.1≤j ∧ z.2.2.length=used (ShortcutPruneWords.store x) := by
    induction j with
    | zero => exact ⟨le_rfl,by simp [ShortcutPruneWords.seed]⟩
    | succ j ih =>
      dsimp only at ih ⊢
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold ShortcutPruneWords.step
      dsimp only
      split
      · exact ⟨Nat.succ_le_succ ih.1,by rw [List.length_set]; exact ih.2⟩
      · exact ⟨ih.1.trans (Nat.le_succ _),ih.2⟩
  obtain ⟨h₁,h₂⟩ := aux (used (ShortcutPruneWords.store x))
  exact ⟨h₁.trans_eq h₂.symm,h₂⟩

-- Sketch: Initialization fits its fixed arena and every
-- controller step preserves that allocation. The final
-- pruning controller has the same occupied length bound.
theorem reverseOutput_shape (x : Input) :
    let z := reverseOutput x
    z.2.1≤z.2.2.1.length ∧ z.2.2.1.length≤capacity x := by
  let a := dimensionsResult x
  let b := initialResult a
  let c := seedResult b
  let d := reverseControlled c
  have hinit := init_size (initialPrepare a).1
  have hs : used (store c.1)≤(slots (store c.1)).length := by
    change used b.1.2≤(slots b.1.2).length
    change _≤(slots (ShortcutInitWords.output (initialPrepare a).1).2).length
    rw [hinit.2]
    exact hinit.1.trans (by unfold ShortcutInitWords.capacity; omega)
  obtain ⟨_,hl,hu⟩ := reverse_result_shape c.1 hs
  have hshape := prune_shape (prunePrepare d).1
  change (reverseOutput x).2.1≤(reverseOutput x).2.2.1.length ∧ (reverseOutput x).2.2.1.length≤capacity x
  refine ⟨hshape.1,?_⟩
  change (ShortcutPruneWords.output (prunePrepare d).1).2.2.2.length≤capacity x
  rw [hshape.2]
  change used (store (reverseResult c.1))≤capacity x
  exact hu.trans_eq (hl.trans hinit.2)

end Engine.Library.ShortcutPipeline
