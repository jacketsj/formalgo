import BlockFlow.Rbcd.Ellipsoid.Solver.Exact

/-! # Ellipsoid search for a strongly monotone residual

Paper §5.2. The saddle system already exposes monotonicity. Comparing
a failed probe directly with each point in the retained ball avoids
reconstructing a differentiable potential for every restricted block.
-/
namespace BlockFlow.Rbcd.Ellipsoid.Solver

open scoped RealInnerProductSpace
open Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def monotoneRadius (ρ K tol μ : ℝ) :=
  min (separationDistance ρ K tol / 2) (μ * (separationDistance ρ K tol / 2) / K)

-- Sketch: A rejected probe is at least d from u. Each y in the
-- retained ball is within d/2 of u, and ‖g(y)‖ ≤ μd/2. Pair strong
-- monotonicity with x-y to absorb the entire contribution from g(y).
theorem monotone_cut (g : E → E) (u x : E) {ρ K tol μ : ℝ}
    (hK : 0 < K) (hm : 0 < μ) (hzero : g u = 0)
    (hlip : ∀ y ∈ closedBall u ρ, ‖g y - g u‖ ≤ K * ‖y - u‖)
    (hmono : ∀ y ∈ closedBall u ρ, μ * ‖x-y‖^2 ≤ ⟪g x - g y, x-y⟫)
    (htest : tol < ‖g x‖) :
    closedBall u (monotoneRadius ρ K tol μ) ⊆ {z | ⟪g x,z-x⟫ ≤ 0} := by
  intro z hz
  let d := separationDistance ρ K tol
  have hd : d ≤ ‖x-u‖ := distance_of_failed_test g u x hK hzero hlip htest
  rw [mem_closedBall, dist_eq_norm, monotoneRadius, le_min_iff] at hz
  have hdist : d / 2 ≤ ‖x-z‖ := by
    linarith only [hd, hz.1, norm_sub_le_norm_sub_add_norm_sub x z u]
  have hz' : z ∈ closedBall u ρ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith only [hz.1, norm_nonneg (z-u), show d ≤ ρ from min_le_left _ _]
  have hgz : ‖g z‖ ≤ μ * ‖x-z‖ := by
    have h := hlip z hz'
    rw [hzero, sub_zero] at h
    linarith only [h, (le_div_iff₀ hK).mp hz.2, mul_le_mul_of_nonneg_left hdist hm.le]
  have hi := hmono z hz'
  rw [inner_sub_left] at hi
  have hj := real_inner_le_norm (g z) (z-x)
  rw [norm_sub_rev z x, ← neg_sub x z, inner_neg_right] at hj
  change ⟪g x,z-x⟫ ≤ 0
  rw [← neg_sub x z, inner_neg_right]
  linarith only [hi, hj, mul_le_mul_of_nonneg_right hgz (norm_nonneg (x-z))]

structure MonotoneData (p : ProbeData E) where
  D : Set E
  u : E
  ρ : ℝ
  K : ℝ
  μ : ℝ
  hR : 0<p.radius
  htol : 0<p.tolerance
  hρ : 0<ρ
  hK : 0<K
  hμ : 0<μ
  stationary : p.gradient u=0
  local_ball : closedBall u ρ ⊆ D
  lipschitz : ∀ y∈closedBall u ρ, ‖p.gradient y-p.gradient u‖≤K*‖y-u‖
  mono : ∀ x ∈ closedBall p.center p.radius, x ∈ D →
    ∀ z ∈ closedBall u ρ, μ * ‖x-z‖^2 ≤ ⟪p.gradient x - p.gradient z,x-z⟫
  start_ball : closedBall u (monotoneRadius ρ K p.tolerance μ)⊆closedBall p.center p.radius
  domain_cut : ∀ x∈closedBall p.center p.radius,
    match p.domain x with
    | none => x∈D
    | some a => a≠0 ∧ closedBall u (monotoneRadius ρ K p.tolerance μ)⊆{z | ⟪a,z-x⟫≤0}

noncomputable def MonotoneData.r {p : ProbeData E} (h : MonotoneData p) :=
  monotoneRadius h.ρ h.K p.tolerance h.μ

def MonotoneData.good {p : ProbeData E} (h : MonotoneData p) (x : E) : Prop :=
  x∈closedBall p.center p.radius ∧ x∈h.D ∧ ‖p.gradient x‖≤p.tolerance

theorem MonotoneData.r_pos {p : ProbeData E} (h : MonotoneData p) : 0<h.r :=
  by
    have := h.hρ
    have := h.hK
    have := h.htol
    have := h.hμ
    unfold MonotoneData.r monotoneRadius separationDistance
    positivity

-- Sketch: The outside-ball cut is safe by the original starting
-- ball. The domain callback handles the second branch. In the
-- remaining branch the actual gradient test either accepts or
-- uses the explicit retained-radius separation theorem.
theorem MonotoneData.probe_valid {p : ProbeData E} (h : MonotoneData p) (x : E) :
    ProbeSpec h.u h.r h.good x (p.probe x) := by
  unfold ProbeData.probe
  by_cases ho : p.radius<‖x-p.center‖
  · rw [if_pos ho]
    refine ⟨?_,h.start_ball.trans (outside_ball_cut ho.le)⟩
    intro hn
    rw [hn,norm_zero] at ho
    exact (not_lt_of_ge h.hR.le) ho
  · rw [if_neg ho]
    have hx : x∈closedBall p.center p.radius := by
      rw [mem_closedBall,dist_eq_norm]
      exact le_of_not_gt ho
    have hdom := h.domain_cut x hx
    cases he : p.domain x with
    | some a =>
      rw [he] at hdom
      exact hdom
    | none =>
      rw [he] at hdom
      change ProbeSpec h.u h.r h.good x (if ‖p.gradient x‖≤p.tolerance then none else some (p.gradient x))
      by_cases hg : ‖p.gradient x‖≤p.tolerance
      · rw [if_pos hg]
        exact ⟨hx,hdom,hg⟩
      · rw [if_neg hg]
        refine ⟨?_,monotone_cut p.gradient h.u x h.hK h.hμ h.stationary
          h.lipschitz (h.mono x hx hdom) (lt_of_not_ge hg)⟩
        intro hz
        rw [hz,norm_zero] at hg
        exact hg h.htol.le

end BlockFlow.Rbcd.Ellipsoid.Solver
