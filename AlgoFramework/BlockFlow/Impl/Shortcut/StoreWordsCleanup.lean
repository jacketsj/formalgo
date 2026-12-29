import BlockFlow.Impl.Shortcut.StoreWordsTrim
import Mathlib.Logic.Function.Iterate

/-! Consecutive physical stale-head removals implement the
exact logical dead-prefix trim. Every charged removal
observes a real allocated dead pointer, and no live head is
dropped. The physical countdown may interleave these with
its phase test without changing the store representation. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

-- Sketch: A nonempty represented stack has a first handle
-- equal to its logical entry plus one, within the occupied
-- cursor, with the remaining stack below its immutable link.
theorem chain_cons {s : Store} {dir : Bool} {h i : Nat} {xs : List Nat} (hc : Chain s dir h (i::xs)) :
    h = i+1 ∧ i < used s := by cases hc with | cons i xs hi ht => exact ⟨rfl,hi⟩

-- Sketch: Replacing the same stack twice equals retaining
-- its last replacement. All other store fields are shared.
theorem replace_twice (t : ArcStore V) (dir : Bool) (v : V) (xs ys : List Nat) :
    (t.replaceAdj dir v xs).replaceAdj dir v ys = t.replaceAdj dir v ys := by
  cases t
  simp only [ArcStore.replaceAdj,ArcStore.mk.injEq,true_and,and_true]
  funext d w
  by_cases hd : d=dir
  · subst d
    by_cases hw : w=v <;> simp [Function.update_apply,hw]
  · simp [Function.update_of_ne hd]

theorem trim_replace (t : ArcStore V) (dir : Bool) (v : V) (xs : List Nat) :
    (t.replaceAdj dir v xs).trimAdj dir v = t.replaceAdj dir v (trimDead t.slots xs).1 := by
  unfold ArcStore.trimAdj
  rw [ArcStore.replaceAdj_here]
  exact replace_twice t dir v xs _

-- Sketch: Each removed logical head has a represented
-- dead physical flag and nonzero handle. Use the one-head
-- transport lemma, then induct on the remaining list.
-- A live head and an empty list both stop immediately.
theorem cleanup_prefix {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} (h : Rep D idx s t)
    (dir : Bool) (v : V) :
    let p := fun s => skip s dir (idx v).val
    let j := t.skipped dir v
    Rep D idx (p^[j] s) (t.trimAdj dir v) ∧
    (∀ i < j, 0 < endpointHead (p^[i] s) dir (idx v).val ∧
      (slot (p^[i] s) (endpointHead (p^[i] s) dir (idx v).val)).1 = 0) := by
  let p := fun s => skip s dir (idx v).val
  let xs := t.adj dir v
  have hs (xs : List Nat) (s : Store) (t : ArcStore V) (h : Rep D idx s t) (he : t.adj dir v = xs) :
      Rep D idx (p^[(trimDead t.slots xs).2] s) (t.trimAdj dir v) ∧
      (∀ i < (trimDead t.slots xs).2, 0 < endpointHead (p^[i] s) dir (idx v).val ∧
      (slot (p^[i] s) (endpointHead (p^[i] s) dir (idx v).val)).1 = 0) := by
    induction xs generalizing s t with
    | nil =>
      have he' : t.trimAdj dir v = t := by
        unfold ArcStore.trimAdj
        rw [he]
        change t.replaceAdj dir v [] = t
        cases t
        simp only [ArcStore.replaceAdj,ArcStore.mk.injEq,true_and,and_true]
        funext d w
        by_cases hd : d=dir
        · subst d; by_cases hw : w=v
          · subst w; simpa [Function.update_apply] using he.symm
          · simp [Function.update_apply,hw]
        · simp [Function.update_of_ne hd]
      simp only [trimDead,Function.iterate_zero,id_eq,he']
      exact ⟨h,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | cons i xs ih =>
      have hc := h.adj dir v
      rw [he] at hc
      obtain ⟨hhead,hi⟩ := chain_cons hc
      by_cases hz : t.slots.get i = none
      · let s' := p s
        let t' := t.replaceAdj dir v xs
        have hr : Rep D idx s' t' := skip_rep h dir v he
        obtain ⟨hrest,hsk⟩ := ih s' t' hr (ArcStore.replaceAdj_here _ _ _ _)
        have hd : (slot s (i+1)).1=0 := h.dead (h.cursor ▸ hi) hz
        rw [trimDead,hz]
        rw [Function.iterate_succ_apply]
        have heq : (t.replaceAdj dir v xs).trimAdj dir v = t.trimAdj dir v := by
          rw [trim_replace]
          unfold ArcStore.trimAdj
          rw [he,trimDead,hz]
        refine ⟨?_,?_⟩
        · rw [← heq]; exact hrest
        · intro j hj
          cases j with
          | zero => simp only [Function.iterate_zero,id_eq,hhead]; exact ⟨Nat.succ_pos _,hd⟩
          | succ j =>
            rw [Function.iterate_succ_apply]
            exact hsk j (by change j+1 < (trimDead t.slots xs).2+1 at hj; exact Nat.lt_of_succ_lt_succ hj)
      · obtain ⟨a,ha⟩ := Option.ne_none_iff_exists.mp hz
        rw [trimDead,← ha]
        have he' : t.trimAdj dir v = t := by
          unfold ArcStore.trimAdj
          rw [he,trimDead,← ha]
          change t.replaceAdj dir v (i::xs) = t
          rw [← he]
          cases t
          simp only [ArcStore.replaceAdj,ArcStore.mk.injEq,true_and,and_true]
          funext d w
          by_cases hd : d=dir
          · subst d; by_cases hw : w=v <;> simp [Function.update_apply,hw]
          · simp [Function.update_of_ne hd]
        simp only [Function.iterate_zero,id_eq,he']
        exact ⟨h,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  exact hs xs s t h rfl

end BlockFlow.Impl.Shortcut.StoreWords
