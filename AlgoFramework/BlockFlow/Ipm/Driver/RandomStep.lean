import BlockFlow.Algo.Ipm
import Engine.Randomized

/-!
# L6: randomized step services for the IPM driver

Paper §6, last paragraph. Each successful L5 call returns a
RefineOK state; failure is represented by none. A stage-end
service supplies a legal deterministic Move, which exists by
final_progress. These contracts permit state-dependent distributions
and any provider satisfying the stage-facts contract.

The runner retains the invariant in its state type, so no error
event can produce a state that violates it.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop Engine
open scoped ENNReal

variable {I : BlockInstance}

/-- A refinement either fails or supplies a certified L5 result. -/
abbrev RefinementReply (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ) (s : IpmState I) :=
  Option {t : IpmState I // RefineOK gC ε s t}

/-- A law of each refinement reply and a deterministic choice of valid
stage-end action. The uniform probability bound is conditional on the
current running state. -/
structure DriverActions (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (ε δ : ℝ) (risk : ℝ≥0∞) where
  refine : ∀ (p : Phase) (r : ℕ) (s : IpmState I),
    ActiveInv a gC ε p (r + 1) s → PMF (RefinementReply gC ε s)
  refine_almost : ∀ p r s hs, Almost (refine p r s hs) (fun out => out ≠ none) risk
  stageEnd : ∀ (p : Phase) (s : IpmState I), ActiveInv a gC ε p 0 s →
    {t : State I // Move a gC ε δ (.active p 0 s) t}

/-- Randomized refinement calls with any valid deterministic stage-end
choices derived from StageFacts. This is an existence-level provider
for the mathematical driver. -/
noncomputable def DriverActions.ofRefinement {a : Schedule I}
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ ξ : ℝ} {X0 : I.Coord → ℝ}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    {risk : ℝ≥0∞}
    (refine : ∀ (p : Phase) (r : ℕ) (s : IpmState I),
      ActiveInv a gC ε p (r + 1) s → PMF (RefinementReply gC ε s))
    (halmost : ∀ p r s hs, Almost (refine p r s hs) (fun out => out ≠ none) risk) :
    DriverActions a gC ε δ risk where
  refine := refine
  refine_almost := halmost
  stageEnd _p _s hs := ⟨Classical.choose (final_progress bounds facts hs),
    Classical.choose_spec (final_progress bounds facts hs)⟩

/-- Live mathematical driver states carry their proved invariant. -/
abbrev ValidState (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ) :=
  {s : State I // Inv a gC ε δ s}

/-- One step, using the appropriate service and transporting the invariant
along its legal transition. A returned state absorbs further steps. -/
noncomputable def advance {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) :
    ValidState a gC ε δ → PMF (Option (ValidState a gC ε δ))
  | ⟨.finished out, h⟩ => PMF.pure (some ⟨.finished out, h⟩)
  | ⟨.active p 0 s, hs⟩ =>
    let t := actions.stageEnd p s hs
    PMF.pure (some ⟨t.val, inv_step bounds facts hs t.property⟩)
  | ⟨.active p (r + 1) s, hs⟩ => (actions.refine p r s hs).map (fun
    | none => none
    | some t => some ⟨.active p r t.val,
        inv_step bounds facts hs (.refine p r s t.val t.property)⟩)

-- Sketch: A pure distribution puts all its mass on the prescribed good outcome.
private theorem pure_almost {A : Type*} {P : A → Prop} {x : A} (hx : P x)
    (risk : ℝ≥0∞) : Almost (PMF.pure x) P risk := by
  unfold Almost
  rw [PMF.toOuterMeasure_pure_apply]
  simp [hx]

/-- One driver step succeeds, with rank at most the previous rank minus
one, except with probability at most risk. The subtraction truncates
at zero for an absorbing finished state. -/
-- Sketch: Stage-end actions are legal Moves and cost one rank unit.
-- At a refinement, use the conditional refinement success probability
-- and rank_step on each certified result.
theorem advance_almost {a : Schedule I} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε δ ξ : ℝ} {X0 : I.Coord → ℝ} {risk : ℝ≥0∞}
    (bounds : ScheduleBounds a ε δ ξ) (facts : StageFacts a gC X0 ε δ ξ)
    (actions : DriverActions a gC ε δ risk) (s : ValidState a gC ε δ) :
    Almost (advance bounds facts actions s)
      (fun out => ∃ t : ValidState a gC ε δ, out = some t ∧ rank a t.val ≤ rank a s.val - 1)
      risk := by
  rcases s with ⟨s, hs⟩
  cases s with
  | finished out =>
    apply pure_almost
    exact ⟨⟨.finished out, hs⟩, rfl, by simp [rank]⟩
  | active p r s =>
    cases r with
    | zero =>
      let t := actions.stageEnd p s hs
      have hlt := rank_step t.property
      apply pure_almost
      refine ⟨⟨t.val, inv_step bounds facts hs t.property⟩, rfl, ?_⟩
      change rank a t.val ≤ rank a (.active p 0 s) - 1
      omega
    | succ r =>
      apply Almost.map
      refine (actions.refine_almost p r s hs).monoOn ?_
      intro out _ hgood
      cases out with
      | none => exact False.elim (hgood rfl)
      | some t =>
        have hlt := rank_step (Move.refine (a := a) (δ := δ) p r s t.val t.property)
        refine ⟨⟨.active p r t.val, inv_step bounds facts hs (.refine p r s t.val t.property)⟩,
          rfl, ?_⟩
        change rank a (.active p r t.val) ≤ rank a (.active p (r + 1) s) - 1
        omega

/-- Compose a possibly failing random preparation with its state-dependent
refinement law. This is useful when the cut-family provider has its
own failure probability. -/
-- Sketch: Use Almost.bind on good preparation results (some input), then
-- the conditional refinement guarantee. The two failure risks add.
theorem refinement_with_preparation {A : Type} {gC : (Fin I.J → ℝ) → Fin I.J → ℝ}
    {ε : ℝ} {s : IpmState I} {e₁ e₂ : ℝ≥0∞}
    (draw : PMF (Option A)) (hdraw : Almost draw (fun out => out ≠ none) e₁)
    (next : A → PMF (RefinementReply gC ε s))
    (hnext : ∀ a, Almost (next a) (fun out => out ≠ none) e₂) :
    Almost (draw.bind fun o => match o with | none => PMF.pure none | some a => next a)
      (fun out => out ≠ none) (e₁ + e₂) := by
  apply hdraw.bind
  intro out _ hgood
  cases out with
  | none => exact False.elim (hgood rfl)
  | some a => exact hnext a

end BlockFlow.Ipm.Driver
