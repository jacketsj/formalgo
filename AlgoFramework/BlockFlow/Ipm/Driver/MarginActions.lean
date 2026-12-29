import BlockFlow.Ipm.Driver.ExitMargin
import BlockFlow.Ipm.Driver.RandomStep

/-!
# L6: stage-end actions with guaranteed output margin

Paper §6. At the objective-stage exit test the same balance witness
supplies both the certificate and a margin. We restrict the allowed
stage-end choice using that stronger service. The ordinary driver's
legal moves and refinement law remain applicable.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- A stronger exit service provides a certified flow with margin θ. -/
def MarginService (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (ε δ ξ θ : ℝ) : Prop :=
  ∀ (k : ℕ) (s : IpmState I), k ≤ a.doublings →
    s.st = a.stage (.objective k) → IpmInv I gC ε s → s.Γ ≤ ξ ^ 2 →
    ∃ out : ExitResult I, ExitOK gC δ s.st.tau out ∧ Margin θ out

/-- The margin is required upon finishing. -/
def StateMargin (θ : ℝ) : State I → Prop
  | .active _ _ _ => True
  | .finished out => Margin θ out

/-- At every stage end there is a legal move preserving StateMargin. -/
-- Sketch: The penalty-stage choices are unchanged. At an objective
-- stage choose a certified margin witness; the passing test returns it,
-- and a failed test licenses doubling unless the scale is capped.
theorem final_progress_margin {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ θ : ℝ} (bounds : ScheduleBounds a ε δ ξ)
    (service : MarginService a gC ε δ ξ θ)
    {p : Phase} {s : IpmState I} (hs : ActiveInv a gC ε p 0 s) :
    ∃ t, Move a gC ε δ (.active p 0 s) t ∧ StateMargin θ t := by
  cases p with
  | penalty k =>
    have hk : k ≤ a.halvings := hs.valid
    by_cases hlt : k < a.halvings
    · exact ⟨_, .halve _ hlt _, trivial⟩
    · have heq : k = a.halvings := by omega
      subst k
      exact ⟨_, .drop _, trivial⟩
  | objective k =>
    have hk : k ≤ a.doublings := hs.valid
    obtain ⟨out, hout, hmargin⟩ :=
      service k s hk hs.stage_eq hs.ipm (final_accuracy bounds hs)
    by_cases hpass : Passes gC ε δ out
    · exact ⟨_, .finish _ _ _ hout hpass, hmargin⟩
    · have hlt : k < a.doublings := by
        by_contra hn
        have heq : k = a.doublings := by omega
        have hcap : 8 * I.m ≤ s.st.tau * δ := by
          rw [hs.stage_eq, heq]
          exact bounds.cap_scale
        exact hpass (passes_at_cap bounds.eps_pos.le bounds.eps_le_one bounds.delta_pos
          hs.ipm.1.tau_pos hout hcap)
      exact ⟨_, .double _ hlt _ _ hout hpass, trivial⟩

/-- Use the same refinement distribution and substitute the strong
stage-end service in the driver actions. -/
noncomputable def DriverActions.withMargin {a : Schedule I}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ ξ θ : ℝ} {risk : ℝ≥0∞}
    (actions : DriverActions a gC ε δ risk) (bounds : ScheduleBounds a ε δ ξ)
    (service : MarginService a gC ε δ ξ θ) : DriverActions a gC ε δ risk where
  refine := actions.refine
  refine_almost := actions.refine_almost
  stageEnd _ _ hs :=
    ⟨Classical.choose (final_progress_margin bounds service hs),
      (Classical.choose_spec (final_progress_margin bounds service hs)).1⟩

/-- The selected stage-end action preserves the margin invariant. -/
-- Sketch: Extract the second property of the chosen witness.
theorem DriverActions.withMargin_stageEnd {a : Schedule I}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ ξ θ : ℝ} {risk : ℝ≥0∞}
    (actions : DriverActions a gC ε δ risk) (bounds : ScheduleBounds a ε δ ξ)
    (service : MarginService a gC ε δ ξ θ) {p : Phase} {s : IpmState I}
    (hs : ActiveInv a gC ε p 0 s) :
    StateMargin θ ((actions.withMargin bounds service).stageEnd p s hs).val :=
  (Classical.choose_spec (final_progress_margin bounds service hs)).2

/-- The numerical linear exit supplies the stronger service. -/
-- Sketch: The chosen schedule's exit has the uniform margin by A3e1.
theorem chosen_marginService {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0)
    (hcurv : Gen.Curvature.CurvatureBound L I.totalCost)
    (w : Fin I.J → ℝ) (hlin : ∀ z, Gen.Curvature.costGrad I.totalCost z = w)
    (hm : 1 ≤ (I.m : ℝ)) (hδ : 0 < δ) (h : DataBounds I f0 L ε δ R) :
    MarginService (chosenSchedule I f0 L R) (Gen.Curvature.costGrad I.totalCost)
      ε δ (precision R) (exitMargin R) := by
  intro k s hk hs hinv hΓ
  exact chosen_linear_exit_margin hf0 hcurv w hlin hm hδ h k hk s hs hinv hΓ

end BlockFlow.Ipm.Driver
