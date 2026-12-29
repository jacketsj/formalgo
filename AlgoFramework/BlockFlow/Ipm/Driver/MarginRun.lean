import BlockFlow.Ipm.Driver.MarginActions
import BlockFlow.Ipm.Driver.Retry
import BlockFlow.Ipm.Driver.RandomRun

/-!
# L6: preservation of the exit margin under adaptive execution

A refinement only reaches another active state. The selected stage-end
action preserves the strengthened output invariant, and a finished state
is absorbing. This support property can be added to the established
run-law probability bound without altering the randomized refinement.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- Every supported transition of the strengthened actions preserves
the margin invariant. -/
-- Sketch: Check the three branches of advance, using the stage-end
-- witness and the pure/map support identities.
theorem advance_margin {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ θ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (service : MarginService a gC ε δ ξ θ)
    (s t : ValidState a gC ε δ) (hs : StateMargin θ s.val)
    (ht : some t ∈ (advance bounds facts (actions.withMargin bounds service) s).support) :
    StateMargin θ t.val := by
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
      exact actions.withMargin_stageEnd bounds service hInv
    | succ r =>
      rw [advance, PMF.mem_support_map_iff] at ht
      obtain ⟨out, _, hout⟩ := ht
      cases out with
      | none => cases hout
      | some out =>
        cases hout
        trivial

/-- The margin invariant holds throughout every supported finite run. -/
-- Sketch: Induct on the action budget, inspect the first supported
-- transition via support_bind, then apply advance_margin and the tail invariant.
theorem runActions_margin {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ θ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (service : MarginService a gC ε δ ξ θ)
    (n : ℕ) (s t : ValidState a gC ε δ) (hs : StateMargin θ s.val)
    (ht : some t ∈ (runActions bounds facts (actions.withMargin bounds service) n s).support) :
    StateMargin θ t.val := by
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
    | some u =>
      exact ih u (advance_margin bounds facts actions service s u hs ho) ht

/-- Any supported returned output has the desired margin. -/
-- Sketch: Its preimage is a finished state of the supported run.
theorem runLaw_margin {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ θ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (service : MarginService a gC ε δ ξ θ)
    (s : ValidState a gC ε δ) (hs : StateMargin θ s.val) {out : ExitResult I}
    (ho : some out ∈ (runLaw bounds facts (actions.withMargin bounds service) s).support) :
    Margin θ out := by
  rw [runLaw, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, hout⟩ := ho
  cases o with
  | none => cases hout
  | some t =>
    have ht := runActions_margin bounds facts actions service (rank a s.val) s t hs ho
    rcases t with ⟨z, hz⟩
    cases z with
    | active p r state => cases hout
    | finished sol =>
      change some sol = some out at hout
      cases hout
      exact ht

/-- The full strengthened run has the original probability bound,
with the margin added to the successful output specification. -/
-- Sketch: Apply startLaw_almost to the strengthened actions and intersect
-- its good event with the margin property of every supported output.
theorem startLaw_margin_almost {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ θ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (service : MarginService a gC ε δ ξ θ) :
    Almost (startLaw bounds facts (actions.withMargin bounds service))
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol ∧ Margin θ sol)
      ((actionLimit a : ℝ≥0∞) * risk) := by
  refine (startLaw_almost bounds facts (actions.withMargin bounds service)).monoOn ?_
  intro out hs hgood
  obtain ⟨sol, rfl, hsol⟩ := hgood
  exact ⟨sol, rfl, hsol,
    runLaw_margin bounds facts actions service ⟨initialState a X0, initial_inv bounds facts⟩
      trivial hs⟩

end BlockFlow.Ipm.Driver
