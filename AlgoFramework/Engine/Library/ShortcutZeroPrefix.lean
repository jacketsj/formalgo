import Engine.Library.ShortcutPhaseSafety

/-! A successful execution with a zero flag at every strict
prefix is exactly the fuel-bounded physical countdown. In
seed and notification phases the cursor advances without
early exit, even for inactive endpoint notifications. -/

namespace Engine.Library.ShortcutControlWords

open Engine

def ZeroPrefix (x : State) (N : Nat) : Prop := ∀ j < N, flag (reverseStep^[j] x) = 0

theorem ZeroPrefix.empty (x : State) : ZeroPrefix x 0 := by intro j hj; omega

theorem ZeroPrefix.one {x : State} (hf : flag x = 0) : ZeroPrefix x 1 := by
  intro j hj
  have h : j = 0 := by omega
  subst j
  exact hf

-- Sketch: Split the strict prefix index at the first
-- segment's length and use composition of iterates.
theorem ZeroPrefix.append {x : State} {a b : Nat} (h : ZeroPrefix x a)
    (g : ZeroPrefix (reverseStep^[a] x) b) : ZeroPrefix x (a+b) := by
  intro j hj
  by_cases ha : j < a
  · exact h j ha
  · rw [show j = j-a+a by omega,Function.iterate_add_apply]
    exact g (j-a) (by omega)

-- Sketch: A bounded iterate with no earlier terminal
-- prefix runs exactly N steps, even with extra fuel.
theorem countdown_prefix {x : State} {N k : Nat} (h : ZeroPrefix x N)
    (hf : flag (reverseStep^[N] x) ≠ 0) (hk : N ≤ k) :
    Countdown.run flag reverseStep k x = reverseStep^[N] x := by
  induction N generalizing x k with
  | zero =>
    change flag x ≠ 0 at hf
    cases k with
    | zero => rfl
    | succ k => simp [Countdown.run,hf]
  | succ N ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h0 : flag x = 0 := h 0 (by omega)
      rw [Countdown.run,if_pos h0,Function.iterate_succ_apply]
      apply ih
      · intro j hj
        rw [← Function.iterate_succ_apply]
        exact h (j+1) (by omega)
      · rwa [← Function.iterate_succ_apply]
      · omega

theorem reverse_exact {x : State} {N : Nat} (h : ZeroPrefix x N)
    (hf : flag (reverseStep^[N] x) ≠ 0) (hk : N ≤ fuel x) :
    reverseResult x = reverseStep^[N] x := countdown_prefix h hf hk

-- Sketch: Each valid seed push keeps phase zero and the
-- flag, increments its cursor and preserves vertex count.
theorem seed_prefix (x : State) (hp : phase x = 0) (hf : flag x = 0)
    (j : Nat) (hj : j ≤ vertices x-seedCursor x) :
    phase (reverseStep^[j] x) = 0 ∧ flag (reverseStep^[j] x) = 0 ∧
    seedCursor (reverseStep^[j] x) = seedCursor x+j ∧ vertices (reverseStep^[j] x) = vertices x := by
  induction j with
  | zero => exact ⟨hp,hf,by simp,rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hc : seedCursor (reverseStep^[j] x) < vertices (reverseStep^[j] x) := by rw [h₃,h₄]; omega
    have hpush : reversePushNeeded (reverseStep^[j] x) := Or.inl ⟨h₁,hc⟩
    rw [reverseStep,if_pos hpush]
    refine ⟨h₁,h₂,?_,h₄⟩
    change (if phase (reverseStep^[j] x)=0 then seedCursor (reverseStep^[j] x)+1 else seedCursor (reverseStep^[j] x)) = _
    rw [if_pos h₁,h₃,Nat.add_assoc]

-- Sketch: Both a live notification push and an inactive
-- skip preserve the zero flag and notification count and
-- consume precisely one cursor index.
theorem notify_prefix (x : State) (hp : phase x = 3) (hf : flag x = 0)
    (j : Nat) (hj : j ≤ notificationCount x-notificationCursor x) :
    phase (reverseStep^[j] x) = 3 ∧ flag (reverseStep^[j] x) = 0 ∧
    notificationCursor (reverseStep^[j] x) = notificationCursor x+j ∧
    notificationCount (reverseStep^[j] x) = notificationCount x := by
  induction j with
  | zero => exact ⟨hp,hf,by simp,rfl⟩
  | succ j ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    let y := reverseStep^[j] x
    have hc : notificationCursor y < notificationCount y := by rw [h₃,h₄]; omega
    by_cases ha : activeAt y (reverseNotification y)
    · have hpush : reversePushNeeded y := Or.inr ⟨h₁,hc,ha⟩
      rw [reverseStep,if_pos hpush]
      refine ⟨h₁,h₂,?_,h₄⟩
      change (if phase y=3 then notificationCursor y+1 else notificationCursor y) = _
      rw [if_pos h₁,h₃,Nat.add_assoc]
    · have he : reverseStep y = plain y 0 3 (vertex y) (remaining y) (notificationCount y) (notificationCursor y+1) (pairs y) (skipped y) (store y) (active y) (touched y) := by
        have hp : phase y=3 := h₁
        simp [reverseStep,reversePushNeeded,needPop,plainStep,hp,hc,ha]
      change phase (reverseStep y)=3 ∧ flag (reverseStep y)=0 ∧ _
      rw [he]
      exact ⟨rfl,rfl,by change notificationCursor y+1=_; rw [h₃,Nat.add_assoc],h₄⟩

end Engine.Library.ShortcutControlWords
