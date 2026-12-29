import Engine.Library.ShortcutInitData
import BlockFlow.Impl.Shortcut.StoreWordsInsert
import BlockFlow.Gen.Shortcut.Filter

/-! The physical reverse candidate scan initializes exactly
`ArcStore.insertAll (clean es) empty`. The inactive part of
the slot arena is reserved once and remains unchanged. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords Engine.Library.ShortcutInitWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

-- Sketch: After j reverse visits the occupied prefix holds
-- the cleaned suffix of length j from the logical candidate
-- sequence. Its used count is at most j and its reserved
-- capacity is unchanged, so the next live insertion fits.
theorem init_rep (x : Input) (D : Nat) (idx : V ↪ Fin k) (hk : k = 3*n x) (es : List (Arc V))
    (he : es.length = count x) (hre : ∀ i (hi : i < es.length),
      if amount (candidate x i) = 0 then ¬ es[i].Valid else es[i].Valid ∧ ArcRep D idx (candidate x i) es[i]) :
    Rep D idx (output x).2 (ArcStore.insertAll (clean es) ArcStore.empty) ∧
      used (output x).2 ≤ count x ∧ (slots (output x).2).length = capacity x := by
  let scan (j : Nat) := (List.range j).foldl (step x) (seed x)
  have hal (j : Nat) (hj : j ≤ count x) :
      Rep D idx (scan j) (ArcStore.insertAll (clean (es.drop (count x-j))) ArcStore.empty) ∧
        used (scan j) ≤ j ∧ (slots (scan j)).length = capacity x := by
    induction j with
    | zero =>
      have he' : es.drop (count x-0) = [] := by simp [← he]
      change Rep D idx (seed x) (ArcStore.insertAll (clean (es.drop (count x-0))) ArcStore.empty) ∧ _
      rw [he']
      refine ⟨?_,Nat.le_refl _,by simp [scan,seed,empty,slots]⟩
      change Rep D idx (empty (3*n x) (capacity x)) ArcStore.empty
      rw [← hk]
      exact empty_rep _ _ _
    | succ j ih =>
      obtain ⟨hrep,hused,hlen⟩ := ih (by omega)
      let i := count x-1-j
      have hi : i < es.length := by unfold i; omega
      have hd : es.drop (count x-(j+1)) = es[i] :: es.drop (count x-j) := by
        rw [show count x-(j+1)=i by unfold i; omega,List.drop_eq_getElem_cons hi,show i+1=count x-j by unfold i; omega]
      have hstep : scan (j+1) = step x (scan j) j := by unfold scan; rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hstep,hd]
      rw [show step x (scan j) j = (if amount (candidate x i)=0 then scan j else Engine.Library.ShortcutStoreWords.insert (scan j) (candidate x i)) by rfl]
      have hr := hre i hi
      by_cases hz : amount (candidate x i) = 0
      · rw [if_pos hz] at hr ⊢
        rw [clean_cons_invalid hr]
        exact ⟨hrep,hused.trans (by omega),hlen⟩
      · rw [if_neg hz] at hr ⊢
        rw [clean_cons_valid hr.1]
        have hcap : used (scan j) < (slots (scan j)).length := by rw [hlen]; unfold capacity; omega
        refine ⟨insert_rep hrep hr.2 hcap,(insert_used _ _).trans (by omega),(insert_lengths _ _).1.trans hlen⟩
  change Rep D idx (scan (count x)) _ ∧ used (scan (count x)) ≤ _ ∧ (slots (scan (count x))).length = _
  simpa only [Nat.sub_self,List.drop_zero] using hal (count x) le_rfl

end BlockFlow.Impl.Shortcut.StoreWords
