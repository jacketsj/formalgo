import BlockFlow.Ipm.Nonlinear.Tape.Installed.Run
import BlockFlow.Gen.BinaryReplayCursor

/-! # Scheduled accuracy on all raw tape paths

The remaining refinement count and accuracy parameter are maintained
even when a sampled cut family or a numerical trial lacks the
mathematical success certificate. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable

open Engine Driver Loop Gen BinaryReplay

variable {I : BlockInstance}

/-- Only the accuracy schedule and the valid countdown are needed
for the arithmetic funding bounds. -/
def GammaInv (a : Schedule I) : State I → Prop
  | .active _ r s => r ≤ a.refinements ∧ s.Γ = a.gamma r
  | .finished _ => True

theorem initial_inv (d : Problem I) : GammaInv d.schedule (Work.initial d).val := by
  change d.schedule.refinements ≤ d.schedule.refinements ∧
    (9 : ℝ) * I.m = d.schedule.gamma d.schedule.refinements
  exact ⟨le_rfl,d.schedule.gamma_initial.symm⟩

-- Sketch: Every returned numerical iterate uses the same prescribed
-- contraction of the inflated accuracy budget.
theorem rawTrialM_gamma (d : Problem I) (a : Nat) {s : IpmState I}
    (h : Raw.Ready d s) (cs : Raw.Cuts I) :
    (Tape.rawTrialM d a h cs).Ensures (fun o => ∀ t, o = some t → t.Γ = s.Γ/2) := by
  unfold Tape.rawTrialM
  dsimp only
  rw [Method.ensures_map]
  apply Method.any_reply
  intro o
  cases o with
  | none => simp
  | some z =>
    intro t ht
    have he := Option.some.inj ht
    subst t
    change 5*s.Γ/10 = s.Γ/2
    ring

theorem fundedTrialM_gamma (d : Problem I) (a : Nat) {s : IpmState I}
    (h : Raw.Ready d s) (cs : Raw.Cuts I) :
    (Tape.fundedTrialM d a h cs).Ensures (fun o => ∀ t, o = some t → t.Γ = s.Γ/2) := by
  unfold Tape.fundedTrialM
  split
  · exact rawTrialM_gamma d a h cs
  · simp

theorem refineM_gamma {d : Problem I} {a : Nat}
    (src : Tape.Installed.CutSource d a) (s : IpmState I) :
    (Tape.Installed.refineM src s).Ensures (fun o => ∀ t, o = some t → t.Γ = s.Γ/2) := by
  unfold Tape.Installed.refineM
  split
  · rw [Method.ensures_bind]
    exact Method.any_reply _ _ (fun cs => fundedTrialM_gamma d a _ cs)
  · simp

-- Sketch: A continued stage resets the countdown and budget. A
-- return or failed certificate guard requires no accuracy parameter.
theorem stage_preserves (d : Problem I) (p : Phase) (s : IpmState I) :
    ∀ t, Raw.stage d p s = some t → GammaInv d.schedule t := by
  intro t ht
  cases p <;> simp only [Raw.stage] at ht
  · split at ht <;> cases ht <;> simp [GammaInv,enterStage,Schedule.gamma_initial]
  · split at ht
    · split at ht <;> cases ht <;> simp [GammaInv,enterStage,Schedule.gamma_initial]
    · simp at ht

-- Sketch: The countdown decreases only after a returned iterate.
-- All other continuing branches reset it or return the same state.
theorem stepM_preserves {d : Problem I} {a : Nat}
    (src : Tape.Installed.CutSource d a) (s : State I) (hs : GammaInv d.schedule s) :
    (Tape.Installed.stepM src s).Ensures (fun o => ∀ t, o = some t → GammaInv d.schedule t) := by
  cases s with
  | finished out => simp [Tape.Installed.stepM,GammaInv]
  | active p r s =>
    cases r with
    | zero =>
      exact (Method.ensures_pure _ _).mpr (stage_preserves d p s)
    | succ r =>
      rw [Tape.Installed.stepM,Method.ensures_map]
      refine (refineM_gamma src s).weaken ?_
      intro o ho t ht
      cases o with
      | none => simp at ht
      | some u =>
        cases ht
        exact ⟨Nat.le_of_succ_le hs.1,(ho u rfl).trans
          (hs.2.symm ▸ (d.schedule.gamma_refine r hs.1).symm)⟩

theorem runM_preserves {d : Problem I} {a : Nat}
    (src : Tape.Installed.CutSource d a) (n : Nat) (s : State I)
    (hs : GammaInv d.schedule s) :
    (Tape.Installed.runM src n s).Ensures (fun o => ∀ t, o = some t → GammaInv d.schedule t) := by
  induction n generalizing s with
  | zero => simpa [Tape.Installed.runM] using hs
  | succ n ih =>
    rw [Tape.Installed.runM,Method.ensures_bind]
    refine (stepM_preserves src s hs).weaken ?_
    intro o ho
    cases o with
    | none => simp
    | some u => exact ih u (ho u rfl)

theorem tape_preserves {d : Problem I} {a : Nat}
    (src : Tape.Installed.CutSource d a) (n : Nat) (xs : List (Fin 2))
    (t : State I) (ht : play (Tape.Installed.runM src n (Work.initial d).val) xs = some t) :
    GammaInv d.schedule t :=
  sound (runM_preserves src n _ (initial_inv d)) xs t ht

/-- The same property for the actual cursor-based tape execution. -/
theorem run_cursor_preserves {d : Problem I} {a : Nat}
    (src : Tape.Installed.CutSource d a) (n : Nat) (s t : State I)
    (hs : GammaInv d.schedule s) (xs : List Nat) (i : Nat)
    (ht : (run xs (Tape.Installed.runM src n s) i).1 = some t) :
    GammaInv d.schedule t := by
  rw [run_value] at ht
  exact sound (runM_preserves src n s hs) _ t ht

-- Sketch: The chosen schedule gives the uniform lower and upper
-- bounds without assuming any other IPM invariant on the path.
theorem point_gamma_bounds (d : Problem I) {p : Phase} {r : Nat} {s : IpmState I}
    (hs : GammaInv d.schedule (.active p r s)) :
    1 / dyadicScale d.R ^ 169 ≤ (Raw.point d s).Γ ∧
      (Raw.point d s).Γ ≤ 50 * I.m := by
  have h := chosen_gamma_bounds (f0 := d.f0) (L := d.L) d.data.two_le d.edges r
  change 1 / dyadicScale d.R ^ 169 ≤ 5*s.Γ ∧ 5*s.Γ ≤ 50*I.m
  rw [hs.2]
  have hlo : 0 ≤ 1 / dyadicScale d.R ^ 169 := by unfold dyadicScale; positivity
  exact ⟨by linarith [h.1],by linarith [h.2,d.edges]⟩

end BlockFlow.Ipm.Nonlinear.Reachable
