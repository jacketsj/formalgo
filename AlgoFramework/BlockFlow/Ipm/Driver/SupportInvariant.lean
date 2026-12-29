import BlockFlow.Ipm.Driver.RandomRun
import BlockFlow.Ipm.Driver.Retry

/-!
# Additional support invariants of adaptive driver laws

Any state predicate that holds on active states and is
preserved by the selected stage-end service holds throughout
the supported run. It can carry an additional property
of the chosen deterministic exit, such as the common-grid
representation, without changing the mathematical driver
invariant or its randomized refinement failure bound.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- A supported step preserves any additional state predicate
holding on active states and selected stage-end outputs. -/
-- Sketch: The active-to-active refinement trivially satisfies
-- the predicate, the stage-end action uses its specified property,
-- and a finished state is absorbing.
theorem advance_preserves {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (P : State I → Prop)
    (ha : ∀ p r s, P (.active p r s))
    (hend : ∀ p s hs, P (actions.stageEnd p s hs).val)
    (s t : ValidState a gC ε δ) (hs : P s.val)
    (ht : some t ∈ (advance bounds facts actions s).support) : P t.val := by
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
      exact hend p s hInv
    | succ r =>
      rw [advance, PMF.mem_support_map_iff] at ht
      obtain ⟨out, _, hout⟩ := ht
      cases out with
      | none => cases hout
      | some out =>
        cases hout
        exact ha _ _ _

/-- Every finite supported run retains the additional predicate. -/
-- Sketch: Induct over the action budget, inspect the first
-- supported step and apply the induction hypothesis to the tail.
theorem runActions_preserves {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (P : State I → Prop)
    (ha : ∀ p r s, P (.active p r s))
    (hend : ∀ p s hs, P (actions.stageEnd p s hs).val)
    (n : ℕ) (s t : ValidState a gC ε δ) (hs : P s.val)
    (ht : some t ∈ (runActions bounds facts actions n s).support) : P t.val := by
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
      exact ih u (advance_preserves bounds facts actions P ha hend s u hs ho) ht

/-- Every returned output in the law's support inherits the
additional property of the finished state. -/
-- Sketch: The supported preimage of a returned output is a
-- finished state of the supported run.
theorem runLaw_preserves {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (P : State I → Prop)
    (ha : ∀ p r s, P (.active p r s))
    (hend : ∀ p s hs, P (actions.stageEnd p s hs).val)
    (s : ValidState a gC ε δ) (hs : P s.val) {out : ExitResult I}
    (ho : some out ∈ (runLaw bounds facts actions s).support) : P (.finished out) := by
  rw [runLaw, PMF.mem_support_map_iff] at ho
  obtain ⟨o, ho, hout⟩ := ho
  cases o with
  | none => cases hout
  | some t =>
    have ht := runActions_preserves bounds facts actions P ha hend (rank a s.val) s t hs ho
    rcases t with ⟨z, hz⟩
    cases z with
    | active p r state => cases hout
    | finished sol =>
      change some sol = some out at hout
      cases hout
      exact ht

/-- The initial driver law succeeds with its original failure
bound, now including the preserved predicate of any finished
state. -/
-- Sketch: Intersect the established success event with the
-- additional property of every supported result.
theorem startLaw_preserves_almost {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (P : State I → Prop)
    (ha : ∀ p r s, P (.active p r s))
    (hend : ∀ p s hs, P (actions.stageEnd p s hs).val) :
    Almost (startLaw bounds facts actions)
      (fun out => ∃ sol, out = some sol ∧ Solved ε δ sol ∧ P (.finished sol))
      ((actionLimit a : ℝ≥0∞) * risk) := by
  refine (startLaw_almost bounds facts actions).monoOn ?_
  intro out hs hgood
  obtain ⟨sol, rfl, hsol⟩ := hgood
  exact ⟨sol, rfl, hsol,
    runLaw_preserves bounds facts actions P ha hend
      ⟨initialState a X0, initial_inv bounds facts⟩ (ha _ _ _) hs⟩

end BlockFlow.Ipm.Driver
