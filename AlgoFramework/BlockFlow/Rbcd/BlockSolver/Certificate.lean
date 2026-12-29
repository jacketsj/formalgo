import BlockFlow.Rbcd.BlockSolver.Domain
import BlockFlow.Rbcd.OneStep

/-! # Instantiate the monotone ellipsoid certificate on a saddle block -/
namespace BlockFlow.Rbcd.BlockSolver

open Finset Metric Ellipsoid Ellipsoid.Solver

variable (S : SaddleSystem) (i : Fin S.q) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L : ℝ}

noncomputable def retained (R ω ρ L : ℝ) :=
  monotoneRadius (min 1 ρ) (slope S i L) ω (1 / (1+R))

theorem slope_pos (hl : 0 ≤ L) : 0 < slope S i L := by
  have hi : Nonempty (Axis S i) := ⟨.inl false⟩
  unfold slope
  positivity

-- Sketch: The exact response bound places the root one unit inside
-- the starting ball. Transfer the local estimates, then apply strong
-- monotonicity inside that ball and the explicit domain separator.
noncomputable def certificate (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w ρ L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) : MonotoneData (probe S i r v R ω) := by
  have hu := (pack_norm S i w).trans (S.response_small hr hw).1
  have hc : ∀ x ∈ closedBall (pack S i w) (min 1 ρ), ‖x‖ ≤ R := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, le_min_iff] at hx
    linarith only [norm_le_norm_sub_add x (pack S i w), hx.1, hu, hsize]
  have hh : ∀ x ∈ closedBall (pack S i w) (min 1 ρ), x ∈ closedBall (pack S i w) ρ :=
    fun _ hx => closedBall_subset_closedBall (min_le_right _ _) hx
  have hρ := h.radius_pos
  have hsub : closedBall (pack S i w) (retained S i R ω ρ L) ⊆
      closedBall (pack S i w) (min 1 ρ) := by
    apply closedBall_subset_closedBall
    unfold retained monotoneRadius separationDistance
    exact (min_le_left _ _).trans (by
      have h1 : 0 < min 1 ρ := by positivity
      linarith only [h1, min_le_left (min 1 ρ) (ω / slope S i L)])
  refine ⟨Interior S i, pack S i w, min 1 ρ, slope S i L, 1 / (1+R),
    hR, hω, by positivity, slope_pos S i h.lip_nonneg, by positivity,
    stationary S i r v hw, fun x hx => interior_ball S i h x (hh x hx),
    fun x hx => local_lip S i r v h x (hh x hx), ?_, ?_, ?_⟩
  · intro x hx hxi z hz
    change x ∈ closedBall (0 : Space S i) R at hx
    rw [mem_closedBall_zero_iff] at hx
    exact strong S i r v x z hxi (interior_ball S i h z (hh z hz)) hx (hc z hz)
  · intro x hx
    exact mem_closedBall_zero_iff.mpr (hc x (hsub hx))
  · intro x _
    have hs := separate S i x
    simp only [probe]
    cases he : domain S i x with
    | none => rw [he] at hs; exact hs
    | some a =>
      rw [he] at hs
      exact ⟨hs.1, fun z hz => hs.2 z (interior_ball S i h z (hh z (hsub hz)))⟩

end BlockFlow.Rbcd.BlockSolver
