import BlockFlow.Rbcd.BlockSolver.Domain

namespace BlockFlow.Rbcd.BlockSolver.Inexact

open Metric
open scoped RealInnerProductSpace

variable {S : SaddleSystem} {i : Fin S.q} {w : Fin S.N → ℝ} {ρ L : ℝ}

def Inside (ρ : ℝ) (x : Space S i) : Prop :=
  ∀ c : Fiber S i, S.lo c.val + ρ < x (.inr c)

noncomputable def guarded (ρ : ℝ) (x : Space S i) :=
  domain S i (x - WithLp.toLp 2 (fun _ => ρ))

-- Sketch: apply separate to the translated point and translate the
-- comparison point by the same amount so the inner product is unchanged.
theorem guarded_separates (ρ : ℝ) (x : Space S i) :
    match guarded ρ x with
    | none => Inside ρ x
    | some a => a ≠ 0 ∧ ∀ z, Inside ρ z → ⟪a,z-x⟫ ≤ 0 := by
  let b : Space S i := WithLp.toLp 2 (fun _ => ρ)
  have he (z : Space S i) : Inside ρ z ↔ Interior S i (z-b) := by
    constructor
    · intro hz c
      have hc := hz c
      change S.lo c.val < z (.inr c) - ρ
      linarith
    · intro hz c
      have hc := hz c
      change S.lo c.val < z (.inr c) - ρ at hc
      linarith
  unfold guarded
  change match domain S i (x-b) with
    | none => Inside ρ x
    | some a => a ≠ 0 ∧ ∀ z, Inside ρ z → ⟪a,z-x⟫ ≤ 0
  have hs := separate S i (x-b)
  cases hd : domain S i (x-b) with
  | none =>
    rw [hd] at hs
    exact (he x).mpr hs
  | some a =>
    rw [hd] at hs
    refine ⟨hs.1, fun z hz => ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hs.2 (z-b) ((he z).mp hz)

-- Sketch: regularity allows moving each restricted solution coordinate
-- downward by twice the margin, including the limiting point.
theorem guarded_ball (h : Regular S i w (2*ρ) L) :
    closedBall (pack S i w) ρ ⊆ {x | Inside ρ x} := by
  intro x hx c
  rw [mem_closedBall, dist_eq_norm] at hx
  have hr : 0 ≤ ρ := by linarith [h.radius_pos]
  let b : Space S i := EuclideanSpace.single (.inr c) ρ
  have hb : ‖b‖ = ρ := by
    simp [b, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hr]
  have hx' : x-b ∈ closedBall (pack S i w) (2*ρ) := by
    rw [mem_closedBall, dist_eq_norm]
    calc
      ‖x-b-pack S i w‖ = ‖x-pack S i w-b‖ := by
        congr 1
        abel
      _ ≤ ‖x-pack S i w‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ 2*ρ := by rw [hb]; linarith
  have hi := interior_ball S i h (x-b) hx' c
  change S.lo c.val < x (.inr c) - b (.inr c) at hi
  simp [b] at hi
  change S.lo c.val + ρ < x (.inr c)
  linarith

end BlockFlow.Rbcd.BlockSolver.Inexact
