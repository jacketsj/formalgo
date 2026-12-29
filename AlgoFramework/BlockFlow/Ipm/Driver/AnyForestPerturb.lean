import BlockFlow.Ipm.Driver.ForestPerturb
import BlockFlow.Ipm.ExitBalance

/-!
# Absolute near-center repair on any spanning forest

The original weighted repair uses a maximum spanning forest
to obtain a relative bound in the edge's own slack or flow.
For a sufficiently accurate center with polynomial data
bounds, an absolute bound suffices. A balanced center has
zero residual correction on every forest; comparing a
perturbed blend to that center uses the existing unweighted
forest perturbation theorem.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen.ForestRouting BlockFlow.Ipm.Exit

variable {n m : ℕ}

/-- The zero correction routes a balanced flow's residual
on every forest. -/
-- Sketch: Its residual is the zero demand and its correction
-- vanishes everywhere.
theorem zero_routing_of_balanced (G : Digraph n m) (F : Finset (Fin m))
    {f : Fin m → ℝ} {b : Fin n → ℝ} (hbal : G.inflow f = b) :
    Routes G F (fun v => b v - G.inflow f v) (fun _ => 0) := by
  constructor
  · intro e _
    rfl
  · rw [hbal]
    funext v
    simp [Digraph.inflow]

/-- Every spanning forest can route the residual of any blend
when a balanced reference flow exists. -/
-- Sketch: Perturb the balanced reference, which has zero correction.
theorem repair_exists_of_balanced (G : Digraph n m) {F : Finset (Fin m)}
    (hF : IsForest G F) (hs : Spans G F) {f : Fin m → ℝ} {b : Fin n → ℝ}
    (hf : G.inflow f = b) (g : Fin m → ℝ) :
    ∃ y : Fin m → ℝ, Routes G F (fun v => b v - G.inflow g v) y :=
  repair_exists_perturbed G hF hs (zero_routing_of_balanced G F hf)

/-- Any forest repair of a uniformly near-balanced vector is
within m+1 times the original absolute edge error of the reference. -/
-- Sketch: Apply the fixed-forest perturbation theorem with
-- zero correction on the balanced reference.
theorem repair_close_balanced (G : Digraph n m) {F : Finset (Fin m)}
    (hF : IsForest G F) {f g x : Fin m → ℝ} {b : Fin n → ℝ}
    (hf : G.inflow f = b)
    (hx : Routes G F (fun v => b v - G.inflow g v) x)
    {η : ℝ} (hη : 0 ≤ η) (hfg : ∀ e, |g e - f e| ≤ η) :
    ∀ e, |g e + x e - f e| ≤ ((m : ℝ) + 1) * η := by
  intro e
  simpa using repair_perturbation G hF (zero_routing_of_balanced G F hf) hx hη hfg e

variable {I : BlockInstance}

/-- Under the active-to-center relative bound, the blend's
absolute edge error is bounded by 12ξ times the capacity bound. -/
-- Sketch: Both center flow and slack are at most capacity.
-- Relative closeness makes the active flow at most twice
-- that capacity. Substitute into the blend_close bound.
theorem blend_center_abs_bound {Xs X : I.Coord → ℝ}
    (hslice : I.OnSlice Xs) (hXs : I.Pos Xs) (hX : I.Pos X)
    {ξ B : ℝ} (hξ0 : 0 ≤ ξ) (hξ10 : ξ ≤ 1 / 10)
    (hclose : ∀ i, |X i - Xs i| ≤ 3 * ξ * X i ∧ |X i - Xs i| ≤ 3 * ξ * Xs i)
    (hcap : ∀ e, I.cap e ≤ B) :
    ∀ e, |blend X e - I.flowOf Xs e| ≤ 12 * B * ξ := by
  intro e
  have heq : I.flowOf Xs e + I.slackOf Xs e = I.cap e := by
    simpa [BlockInstance.A, BlockInstance.rhs, BlockInstance.flowOf, BlockInstance.slackOf,
      BlockInstance.cap] using hslice (.inr (.inl e))
  have hfstar : I.flowOf Xs e ≤ B :=
    (le_of_lt (by linarith [show 0 < I.slackOf Xs e from hXs (.inr (.inl e))] :
      I.flowOf Xs e < I.cap e)).trans (hcap e)
  have hactive : I.flowOf X e ≤ 2 * B := by
    have hh := (abs_le.mp (hclose (.inl e)).2).2
    have hmul := mul_le_mul_of_nonneg_right (show 3 * ξ ≤ 1 by linarith)
      (show 0 ≤ I.flowOf Xs e from (hXs (.inl e)).le)
    change I.flowOf X e - I.flowOf Xs e ≤ 3 * ξ * I.flowOf Xs e at hh
    linarith
  have hb := BlockFlow.Ipm.Balance.blend_close
    (hX (.inl e)) (hX (.inr (.inl e))) hξ0 heq
    (hclose (.inl e)).1 (hclose (.inr (.inl e))).1
  change |blend X e - I.flowOf Xs e| ≤ 6 * ξ * min (I.flowOf X e) (I.slackOf X e) at hb
  calc
    _ ≤ 6 * ξ * min (I.flowOf X e) (I.slackOf X e) := hb
    _ ≤ 6 * ξ * (2 * B) :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hactive) (by positivity)
    _ = _ := by ring

end BlockFlow.Ipm.Driver
