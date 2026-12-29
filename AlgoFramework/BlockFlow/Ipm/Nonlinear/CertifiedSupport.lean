import BlockFlow.Ipm.Driver.RandomRun

/-!
# Preservation of the exit acceptance test

Paper §6. Finishing a legal driver run requires a passing certificate
test. Its original invariant retains the weaker objective guarantee;
here we recover the stronger, directly checkable predicate from
every supported execution, for arbitrary legal driver services.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- The acceptance test is recorded upon finishing. -/
def StatePasses (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ) : State I → Prop
  | .active _ _ _ => True
  | .finished out => Passes gC ε δ out

-- Sketch: A move ending in a finished state has the acceptance
-- witness among its constructor hypotheses.
theorem move_passes {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ : ℝ} {s t : State I} (hm : Move a gC ε δ s t) : StatePasses gC ε δ t := by
  cases hm <;> first | trivial | assumption

-- Sketch: A finished state is absorbing. Stage-end moves carry
-- the certificate condition, while a refinement returns an active state.
theorem advance_passes {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk)
    (s t : ValidState a gC ε δ) (hs : StatePasses gC ε δ s.val)
    (ht : some t ∈ (advance bounds facts actions s).support) :
    StatePasses gC ε δ t.val := by
  obtain ⟨s, hInv⟩ := s
  cases s with
  | finished out =>
    rw [advance, PMF.mem_support_pure_iff] at ht
    cases ht
    exact hs
  | active p r s =>
    cases r with
    | zero =>
      rw [advance, PMF.mem_support_pure_iff] at ht
      cases ht
      exact move_passes (actions.stageEnd p s hInv).property
    | succ r =>
      rw [advance, PMF.mem_support_map_iff] at ht
      obtain ⟨out, _, hout⟩ := ht
      cases out with
      | none => cases hout
      | some out =>
        cases hout
        trivial

-- Sketch: A supported run factors through a supported first transition
-- and the remaining run. Induct on its action count.
theorem runActions_passes {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk)
    (n : ℕ) (s t : ValidState a gC ε δ) (hs : StatePasses gC ε δ s.val)
    (ht : some t ∈ (runActions bounds facts actions n s).support) :
    StatePasses gC ε δ t.val := by
  induction n generalizing s with
  | zero =>
    rw [runActions, PMF.mem_support_pure_iff] at ht
    cases ht
    exact hs
  | succ n ih =>
    rw [runActions, PMF.mem_support_bind_iff] at ht
    obtain ⟨o, ho, ht⟩ := ht
    cases o with
    | none => simp at ht
    | some u => exact ih u (advance_passes bounds facts actions s u hs ho) ht

-- Sketch: A supported output is decoded from a finished state.
theorem runLaw_passes {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk)
    (s : ValidState a gC ε δ) (hs : StatePasses gC ε δ s.val) {out : ExitResult I}
    (ho : some out ∈ (runLaw bounds facts actions s).support) :
    Passes gC ε δ out := by
  rw [runLaw, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, hout⟩ := ho
  cases o with
  | none => cases hout
  | some t =>
    have ht := runActions_passes bounds facts actions (rank a s.val) s t hs ho
    rcases t with ⟨z, hz⟩
    cases z with
    | active p r state => cases hout
    | finished sol =>
      change some sol = some out at hout
      cases hout
      exact ht

-- Sketch: The initial state is active, so its certificate invariant holds.
theorem startLaw_passes {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) {out : ExitResult I}
    (ho : some out ∈ (startLaw bounds facts actions).support) :
    Passes gC ε δ out :=
  runLaw_passes bounds facts actions ⟨initialState a X0, initial_inv bounds facts⟩ trivial ho

end BlockFlow.Ipm.Driver
