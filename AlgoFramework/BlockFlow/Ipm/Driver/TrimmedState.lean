import BlockFlow.Algo.Ipm
import BlockFlow.Ipm.TrimStep

/-!
# L5/L6: the invariant at the input of the saddle solver

Paper Lemma 3.1 and §6. A refinement begins with a trim. This replaces
the point, keeps the stage and prices, and multiplies the error budget
by five. The resulting invariant is precisely the one consumed by
the refinement and saddle-solver bounds (A3c, A3j).
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Loop BlockFlow.Ipm.Trim BlockFlow.Gen.Curvature

variable {I : BlockInstance}

/-- The trim service produces admissible multipliers and the required
bound on the resulting group loads (P4b). -/
def TrimOK (s : IpmState I) (lam : Fin I.J → ℝ) : Prop :=
  Admissible I s.X lam ∧ ∀ j, I.P (I.flowOf (trimmed I s.X lam)) j ≤ 3 * I.loadOf s.X j

/-- State for the saddle refinement after trimming. -/
noncomputable def trimState (s : IpmState I) (lam : Fin I.J → ℝ) : IpmState I :=
  ⟨trimmed I s.X lam, s.y, s.st, 5 * s.Γ⟩

/-- The inflated invariant at the input of the refinement solve. -/
structure TrimmedInv (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ)
    (s : IpmState I) : Prop where
  stage : Center.StageOK I s.st gC
  pos : I.Pos s.X
  gamma_pos : 0 < s.Γ
  gamma_le : s.Γ ≤ 50 * I.m
  progress : ∀ Xs, Center.IsCenter I s.st Xs → I.Jmeas gC s.st Xs s.X ≤ s.Γ
  residual : I.weightedResidual gC s.st s.X s.y ≤ 12 * Real.sqrt (I.m * s.Γ)
  cost : I.Gval s.st s.X ≤ 200 * I.m / ε
  trimmed : ∀ j, I.P (I.flowOf s.X) j ≤ 3 * I.loadOf s.X j

/-- A valid trim of a driver state establishes the inflated refinement invariant. -/
-- Sketch: Apply A3b with Γ≤9m and use the trim service's load bound;
-- the load coordinates themselves are unchanged.
theorem trim_invariant {L ε : ℝ} (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) {s : IpmState I}
    (hs : IpmInv I (costGrad I.totalCost) ε s) (hΓ : s.Γ ≤ 9 * I.m)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam) :
    TrimmedInv (costGrad I.totalCost) ε (trimState s lam) := by
  have h := trim_step hcurv hm rfl s hs hΓ hs.1.tau_pos hs.1.c_nonneg
    (center_facts hs).1 hlam.1
  refine ⟨hs.1, h.1, ?_, ?_, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  · change 0 < 5 * s.Γ
    linarith [hs.2.2.1]
  · change 5 * s.Γ ≤ 50 * I.m
    linarith
  · intro j
    change I.P (I.flowOf (trimmed I s.X lam)) j ≤ 3 * I.loadOf (trimmed I s.X lam) j
    rw [BlockInstance.loadOf, trimmed_load_eq]
    exact hlam.2 j

/-- At an active driver state the trim budget bound follows from the schedule. -/
-- Sketch: Use active_gamma_le and trim_invariant.
theorem active_trim_invariant {a : Schedule I} {L ε : ℝ}
    (hcurv : CurvatureBound L I.totalCost) (hm : 1 ≤ (I.m : ℝ))
    {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv a (costGrad I.totalCost) ε p r s)
    {lam : Fin I.J → ℝ} (hlam : TrimOK s lam) :
    TrimmedInv (costGrad I.totalCost) ε (trimState s lam) :=
  trim_invariant hcurv hm hs.ipm (active_gamma_le hs) hlam

/-- Existence and prices at the trimmed state follow from its unchanged stage. -/
-- Sketch: Apply Lemma 2.1 to the retained StageOK.
theorem trimmed_center_facts {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε : ℝ}
    {s : IpmState I} (hs : TrimmedInv gC ε s) :
    (∃ Xs, Center.IsCenter I s.st Xs) ∧
    (∀ Xs, Center.IsCenter I s.st Xs → ∃ ys : I.Row → ℝ,
      ∀ i, I.residual gC s.st Xs ys i = 0) :=
  ⟨(Center.exists_unique_center hs.stage).exists,
    fun _ hXs => Center.center_prices hs.stage hXs⟩

end BlockFlow.Ipm.Driver
