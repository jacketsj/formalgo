import BlockFlow.Ipm.Center
import BlockFlow.Ipm.Progress

/-!
# A3a: state and invariant of the IPM loop (coordination task C-A3)

State `(X, y, stage, Γ)`. Invariant `IpmInv` (what one refinement step `J_halves` (P8d) consumes
and must re-establish at `Γ/2`):
* the stage is admissible (`StageOK`), `X` is positive (NOT necessarily on the slice: after an
  inexact solve the moved point is only approximately feasible; exact balance P9 restores
  feasibility at the end; P8 never requires `X` on the slice);
* `0 < Γ ≤ 50 m`;
* the weighted residual of `(X, y)` is at most `2√(m Γ)` (factor 2: room for stage starts,
  where halving c adds up to cᵀX/2 ≈ 3m + 1/2 at Γ = 9m) and `G(X) ≤ 200 m / ε`;
* for the (unique, P2) exact center `Xs` of the stage, `J(Xs, X) ≤ Γ` — never computed.

Frozen (manager-written). Definitions only.
-/

namespace BlockFlow.Ipm.Loop

open BlockFlow

variable (I : BlockInstance)

/-- State of the IPM loop. -/
structure IpmState where
  X : I.Coord → ℝ
  y : I.Row → ℝ
  st : I.Stage
  Γ : ℝ

/-- The loop invariant (accuracy parameter `ε` of the paper, `ε = 1` for max flow). -/
def IpmInv (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε : ℝ) (s : IpmState I) : Prop :=
  Center.StageOK I s.st gC ∧ I.Pos s.X ∧ 0 < s.Γ ∧ s.Γ ≤ 50 * I.m ∧
    I.weightedResidual gC s.st s.X s.y ≤ 2 * Real.sqrt (I.m * s.Γ) ∧
    I.Gval s.st s.X ≤ 200 * I.m / ε ∧
    ∀ Xs, Center.IsCenter I s.st Xs → I.Jmeas gC s.st Xs s.X ≤ s.Γ

end BlockFlow.Ipm.Loop
