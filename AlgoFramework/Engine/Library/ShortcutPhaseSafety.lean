import Engine.Library.ShortcutReverseBounds

/-! The physical countdown's success and failure flags
justify early exit. A failed local or select guard repeats
the same failure without changing its store or heap. The
remaining active count never increases, and success is
possible only after it reaches zero. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library.ShortcutStoreWords

def badPair (x : State) : Prop :=
  let s := store x
  let i := inHead s (vertex x)
  let j := outHead s (vertex x)
  degree s (vertex x) ≠ 0 ∧ (i=0 ∨ ((slot s i).1≠0 ∧ (j=0 ∨ ((slot s j).1≠0 ∧
    ¬ (used s+2≤(slots s).length ∧ notificationCount x+2≤(touched x).length)))))

def bad (x : State) : Prop := (phase x=1 ∧ x.1.2.1=0) ∨ (phase x=2 ∧ badPair x)

-- Sketch: A failed selection has no heap root. A failed
-- local pairing has a missing required head or insufficient
-- reserved rows, after passing the previous live checks.
-- Each case sets the failure flag and changes only fuel.
theorem bad_step (x : State) (h : bad x) : reverseStep x = phaseChange x 2 (phase x) := by
  rcases h with ⟨hp,hroot⟩ | ⟨hp,hbad⟩
  · simp [reverseStep,reversePushNeeded,needPop,plainStep,hp,hroot]
  · rw [reverse_phase12 x (Or.inr hp)]
    unfold step needPush needPop plainStep
    simp only [hp,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (2:Nat)≠3 by decide,false_and,false_or,if_false,if_true]
    unfold badPair at hbad
    dsimp only at hbad
    unfold pairStep
    dsimp only
    rw [if_neg hbad.1]
    rcases hbad.2 with hi | ⟨hli,hrest⟩
    · rw [if_pos hi]
    · by_cases hi : inHead (store x) (vertex x)=0
      · rw [if_pos hi]
      · rw [if_neg hi,if_neg hli]
        rcases hrest with hj | ⟨hlj,hcap⟩
        · rw [if_pos hj]
        · by_cases hj : outHead (store x) (vertex x)=0
          · rw [if_pos hj]
          · rw [if_neg hj,if_neg hlj,if_neg hcap]

theorem bad_preserve (x : State) (h : bad x) : bad (reverseStep x) ∧ flag (reverseStep x)=2 := by
  rw [bad_step x h]
  exact ⟨h,rfl⟩

-- Sketch: A newly created failure comes only from the
-- missing-root branch or one of the three failed local
-- guard checks. Failure conditions are evaluated on the
-- unchanged store and active state.
theorem failure_created (x : State) (hx : flag x≠2) (h : flag (reverseStep x)=2) : bad x := by
  unfold reverseStep at h
  split at h
  · exact (hx h).elim
  · rename_i hn
    split at h
    · exact (hx h).elim
    · rename_i hn'
      unfold plainStep at h
      split at h
      · change (if remaining x=0 then 1 else 0)=2 at h
        split at h <;> contradiction
      · split at h
        · rename_i hp
          exact Or.inl ⟨hp,by
            by_contra hroot
            exact hn' ⟨hp,hroot⟩⟩
        · split at h
          · rename_i hp
            unfold pairStep at h
            dsimp only at h
            split at h
            · contradiction
            · rename_i hdeg
              refine Or.inr ⟨hp,hdeg,?_⟩
              split at h
              · rename_i hi; exact Or.inl hi
              · split at h
                · contradiction
                · rename_i hli
                  refine Or.inr ⟨hli,?_⟩
                  split at h
                  · rename_i hj; exact Or.inl hj
                  · split at h
                    · contradiction
                    · rename_i hlj
                      split at h
                      · contradiction
                      · rename_i hcap; exact Or.inr ⟨hlj,hcap⟩
          · split at h
            · contradiction
            · change (if remaining x=0 then 1 else 0)=2 at h
              split at h <;> contradiction

-- Sketch: A controller started at flag zero never reaches
-- an unrepresented failure flag. A previous failure is
-- stable and every newly created one satisfies `bad`.
theorem bad_if_flag2 (x : State) (h0 : flag x=0) (j : Nat) :
    flag (reverseStep^[j] x)=2 → bad (reverseStep^[j] x) := by
  induction j with
  | zero => intro he; rw [Function.iterate_zero,id_eq,h0] at he; contradiction
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro he
    by_cases hp : flag (reverseStep^[j] x)=2
    · exact (bad_preserve _ (ih hp)).1
    · exact (bad_preserve _ (failure_created _ hp he)).1

-- Sketch: A failed state keeps its failure on every later
-- microstep, including arbitrary padding beyond its fuel.
theorem failure_stays (x : State) (hb : bad x) (hf : flag x=2) (j : Nat) :
    flag (reverseStep^[j] x)=2 := by
  induction j generalizing x with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hb',hf'⟩ := bad_preserve x hb
    exact ih _ hb' hf'

-- Sketch: The controller changes the remaining count
-- solely on the degree-zero completion branch. Every other
-- action preserves it exactly.
theorem remaining_noninc (x : State) : remaining (reverseStep x)≤remaining x := by
  unfold reverseStep; split; exact le_rfl
  split; exact le_rfl
  unfold plainStep; split_ifs <;> try exact le_rfl
  unfold pairStep; dsimp only; split_ifs <;> try exact le_rfl
  exact Nat.sub_le _ _

theorem remaining_iterate (x : State) (j : Nat) : remaining (reverseStep^[j] x)≤remaining x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (remaining_noninc _).trans ih

-- Sketch: The flag is a preserved old one, zero, one, or
-- two. A newly set success flag one occurs only when the
-- remaining count is zero; a kept flag one has the same
-- remaining count as before.
theorem flag_step (x : State) (h : flag x≤2) (hs : flag x=1 → remaining x=0) :
    flag (reverseStep x)≤2 ∧ (flag (reverseStep x)=1 → remaining (reverseStep x)=0) := by
  unfold reverseStep
  split; exact ⟨h,hs⟩
  split; exact ⟨h,hs⟩
  unfold plainStep
  split_ifs
  all_goals try (unfold pairStep; dsimp only; split_ifs)
  all_goals simp [flag,remaining,phaseChange,plain,counts] at *
  all_goals assumption

theorem flag_iterate (x : State) (h0 : flag x=0) (j : Nat) :
    flag (reverseStep^[j] x)≤2 ∧ (flag (reverseStep^[j] x)=1 → remaining (reverseStep^[j] x)=0) := by
  induction j with
  | zero => rw [Function.iterate_zero,id_eq,h0]; omega
  | succ j ih => rw [Function.iterate_succ_apply']; exact flag_step _ ih.1 ih.2

-- Sketch: On a path between nonterminal states with a
-- positive final remaining count, no prefix can be already
-- successful. A failure would be stable and contradict the
-- final zero flag. Thus each prefix is eligible for the
-- physical countdown's next call.
theorem positive_prefix (x : State) (h0 : flag x=0) {N : Nat} (hN : flag (reverseStep^[N] x)=0)
    (hpos : 0<remaining (reverseStep^[N] x)) (i : Nat) (hi : i≤N) : flag (reverseStep^[i] x)=0 := by
  have he : reverseStep^[N] x = reverseStep^[N-i] (reverseStep^[i] x) := by rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi]
  obtain ⟨hflag,hs⟩ := flag_iterate x h0 i
  by_contra hn
  have hbad : flag (reverseStep^[i] x)=1 ∨ flag (reverseStep^[i] x)=2 := by omega
  rcases hbad with hone | htwo
  · have hzero := hs hone
    have hh := remaining_iterate (reverseStep^[i] x) (N-i)
    rw [← he,hzero] at hh
    omega
  · have hb := bad_if_flag2 x h0 i htwo
    have hh := failure_stays _ hb htwo (N-i)
    rw [← he,hN] at hh
    contradiction

end Engine.Library.ShortcutControlWords
