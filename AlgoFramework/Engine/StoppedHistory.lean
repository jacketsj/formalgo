import Engine.History
import Engine.Orbit

/-! A fixed-horizon history can stutter after its stopping guard becomes
false. Its genuine transitions form a finite while-loop path. -/

namespace Engine.History

variable {S : Type}

/-- Iterate a guarded transition, keeping the state fixed after stopping. -/
def runWhile (more : S → Prop) [DecidablePred more] (next : S → S) (init : S) (T : Nat) : S :=
  atStep (fun s => if more s then next s else s) init T

variable (more : S → Prop) [DecidablePred more] (next : S → S) (init : S) (T : Nat)

private theorem runWhile_succ : runWhile more next init (T + 1) =
    if more (runWhile more next init T) then next (runWhile more next init T)
    else runWhile more next init T :=
  atStep_succ _ _ _

omit [DecidablePred more] in
private theorem one_step {s : S} (h : more s) :
    (Dynamics.whileDo more next).Steps s (next s) 1 := by
  have move : (Dynamics.whileDo more next).step s (next s) := ⟨h, rfl⟩
  exact Dynamics.Path.cons (fee := fun _ _ => 1) move (.nil _)

/-- Erase stuttering steps from the fixed-horizon history. -/
theorem runWhile_path :
    ∃ k ≤ T, (Dynamics.whileDo more next).Steps init (runWhile more next init T) k ∧
      (k = T ∨ ¬ more (runWhile more next init T)) := by
  induction T with
  | zero => exact ⟨0, le_rfl, .nil _, Or.inl rfl⟩
  | succ T ih =>
    obtain ⟨k, hk, path, done⟩ := ih
    rw [runWhile_succ]
    by_cases hg : more (runWhile more next init T)
    · have he := done.resolve_right (fun stopped => stopped hg)
      subst k
      rw [if_pos hg]
      exact ⟨T + 1, le_rfl, path.append (one_step more next hg), Or.inl rfl⟩
    · rw [if_neg hg]
      exact ⟨k, by omega, path, Or.inr hg⟩

/-- A bound on all genuine paths implies that the history has stopped
by the prescribed horizon. -/
theorem runWhile_budget
    (budget : ∀ ⦃s k⦄, (Dynamics.whileDo more next).Steps init s k → k ≤ T) :
    ∃ k ≤ T, (Dynamics.whileDo more next).Steps init (runWhile more next init T) k ∧
      ¬ more (runWhile more next init T) := by
  obtain ⟨k, hk, path, done⟩ := runWhile_path more next init T
  refine ⟨k, hk, path, ?_⟩
  intro active
  have he := done.resolve_right (fun stopped => stopped active)
  have h := budget (path.append (one_step more next active))
  omega

/-- A time-indexed invariant and a terminal condition at the deadline
suffice to establish the stopped history's final condition. -/
theorem runWhile_deadline (P : Nat → S → Prop) (initial : P 0 init)
    (step : ∀ k < T, ∀ s, P k s → more s → P (k + 1) (next s))
    (finish : ∀ s, P T s → ¬ more s) :
    ¬ more (runWhile more next init T) ∧ ∃ k ≤ T, P k (runWhile more next init T) := by
  let a := Dynamics.whileDo more next
  have tracked : a.Tracks (fun _ : Unit => init) (fun _ k s => k ≤ T ∧ P k s) := by
    apply a.track
    · exact fun _ => ⟨Nat.zero_le _, initial⟩
    · rintro _ k s _ ⟨hk, hp⟩ ⟨active, rfl⟩
      have hlt : k < T := by
        apply lt_of_le_of_ne hk
        intro he
        exact finish s (he ▸ hp) active
      exact ⟨Nat.succ_le_of_lt hlt, step k hlt s hp active⟩
  obtain ⟨k, hk, path, done⟩ := runWhile_path more next init T
  have hp := (tracked (i := ()) path).2
  refine ⟨?_, k, hk, hp⟩
  rcases done with rfl | stopped
  · exact finish _ hp
  · exact stopped

end Engine.History
