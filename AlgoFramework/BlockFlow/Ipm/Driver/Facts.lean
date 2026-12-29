import BlockFlow.Ipm.Driver.Schedule
import BlockFlow.Ipm.Driver.Certificate

/-!
# L6: stage and refinement contracts of the IPM driver

Paper §2 (refinement) and §6 (starting, stage changes, precision and
exit). The driver uses the concrete invariant from LoopState. Stage
start and exit facts are supplied by a provider, so a provider for
nonlinear costs can replace the linear-cost StageStart and Exit lemmas.

The schedule bounds concern only the choice of the three iteration
caps. The stage facts concern the mathematical operations at that
schedule. The refinement relation is the success contract of one L5
call, including the stronger cost bound used at stage changes.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop

variable {I : BlockInstance}

/-- Enter a new stage, resetting the error budget to 9m. -/
noncomputable def enterStage (a : Schedule I) (p : Phase)
    (X : I.Coord → ℝ) (y : I.Row → ℝ) : IpmState I :=
  ⟨X, y, a.stage p, 9 * I.m⟩

/-- The supplied starting point and zero prices at the first stage. -/
noncomputable def startPoint (a : Schedule I) (X0 : I.Coord → ℝ) : IpmState I :=
  enterStage a (.penalty 0) X0 (fun _ => 0)

/-- Objective-phase scales reached by the algorithm satisfy this bound,
since the previous certificate test failed. -/
def ScaleBound (a : Schedule I) (ε : ℝ) : Phase → Prop
  | .penalty _ => True
  | .objective k => (a.stage (.objective k)).tau * I.OPT ≤ 16 * I.m / ε

/-- Numerical requirements on the chosen stage and refinement counts. -/
structure ScheduleBounds (a : Schedule I) (ε δ ξ : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_le_one : ε ≤ 1
  delta_pos : 0 < δ
  precision_pos : 0 < ξ
  refinements_pos : 0 < a.refinements
  accuracy : a.gamma 0 ≤ ξ ^ 2
  base_scale : ScaleBound a ε (.objective 0)
  cap_scale : 8 * I.m ≤ (a.stage (.objective a.doublings)).tau * δ

/-- A successful L5 refinement preserves the stage, halves Γ, and supplies
the stronger cost bound of A3c (after the A3b trim). -/
def RefineOK (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ)
    (s t : IpmState I) : Prop :=
  t.st = s.st ∧ t.Γ = s.Γ / 2 ∧ IpmInv I gC ε t ∧ I.Gval t.st t.X ≤ 40 * I.m / ε

/-- Mathematical stage facts used by the driver. Halving and dropping the
penalty keep prices fixed; doubling the scale doubles the prices.
Exit produces a feasible flow and a certificate within the required gap.
These statements may be established by different cost-specific providers. -/
structure StageFacts (a : Schedule I) (gC : (Fin I.J → ℝ) → Fin I.J → ℝ)
    (X0 : I.Coord → ℝ) (ε δ ξ : ℝ) : Prop where
  start : IpmInv I gC ε (startPoint a X0)
  halve : ∀ (k : ℕ) (s : IpmState I), k < a.halvings →
    s.st = a.stage (.penalty k) → IpmInv I gC ε s → s.Γ ≤ ξ ^ 2 →
    IpmInv I gC ε (enterStage a (.penalty (k + 1)) s.X s.y)
  drop : ∀ s : IpmState I,
    s.st = a.stage (.penalty a.halvings) → IpmInv I gC ε s → s.Γ ≤ ξ ^ 2 →
    IpmInv I gC ε (enterStage a (.objective 0) s.X s.y)
  double : ∀ (k : ℕ) (s : IpmState I), k < a.doublings →
    s.st = a.stage (.objective k) → IpmInv I gC ε s → s.Γ ≤ ξ ^ 2 →
    I.Gval s.st s.X ≤ 40 * I.m / ε →
    IpmInv I gC ε (enterStage a (.objective (k + 1)) s.X (fun r => 2 * s.y r))
  center_cost : ∀ (p : Phase), a.Valid p → ScaleBound a ε p →
    ∀ Xs, Center.IsCenter I (a.stage p) Xs → I.Gval (a.stage p) Xs ≤ 20 * I.m / ε
  exit : ∀ (k : ℕ) (s : IpmState I), k ≤ a.doublings →
    s.st = a.stage (.objective k) → IpmInv I gC ε s → s.Γ ≤ ξ ^ 2 →
    ∃ out : ExitResult I, ExitOK gC δ s.st.tau out

/-- The center existence and price facts required by L5 follow from
the StageOK component of the mathematical invariant. -/
-- Sketch: Existence and KKT prices are the two parts of paper Lemma 2.1.
theorem center_facts {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε : ℝ}
    {s : IpmState I} (hs : IpmInv I gC ε s) :
    (∃ Xs, Center.IsCenter I s.st Xs) ∧
    (∀ Xs, Center.IsCenter I s.st Xs → ∃ ys : I.Row → ℝ,
      ∀ i, I.residual gC s.st Xs ys i = 0) := by
  exact ⟨(Center.exists_unique_center hs.1).exists, fun _ hXs => Center.center_prices hs.1 hXs⟩

end BlockFlow.Ipm.Driver
