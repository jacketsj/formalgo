import BlockFlow.Rbcd.Ellipsoid.Solver.Inexact.Probe
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedSolve

namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense

open Engine BlockFlow.Spec Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : Nat}

-- Sketch: instantiate roundedSolveM_correct at the perturbed probe,
-- using probe_valid_inexact and the protected half ball.
theorem roundedSolveM_inexact (basis : OrthonormalBasis (Fin n) ℝ E)
    {p : ProbeData E} (h : MonotoneData p)
    (approx : E → E) {ω a b : ℝ} (hω : p.tolerance = ω / 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*p.tolerance ≤ p.tolerance/2)
    (hretain : 4*p.radius*(a + b*p.tolerance) ≤ h.r*p.tolerance)
    (herr : ∀ z ∈ closedBall p.center p.radius, z ∈ h.D →
      ‖approx z - p.gradient z‖ ≤ a + b*‖p.gradient z‖)
    (hd : 2 ≤ n) (domain : DomainCall ℝ n) (grad : GradCall ℝ n)
    (hD : ∀ x, evalExact (domain (coordinates basis x)) = (p.domain x).map (coordinates basis))
    (hG : ∀ x, evalExact (grad (coordinates basis x)) = coordinates basis (approx x))
    (B k : Nat) (hl : ((2:ℝ)^B)⁻¹ ≤ h.r/2) (hu : p.radius ≤ (2:ℝ)^B)
    (hratio : p.radius/(h.r/2) ≤ (2:ℝ)^k) :
    ∃ x, (evalExact (roundedSolveM domain grad (coordinates basis p.center)
      p.radius (ω/2) B k)).1 = some (coordinates basis x) ∧
      x ∈ closedBall p.center p.radius ∧ x ∈ h.D ∧ ‖p.gradient x‖ ≤ ω := by
  let p' : ProbeData E := { p with gradient := approx, tolerance := (3/2 : ℝ)*p.tolerance }
  have hr : 0 < h.r/2 := half_pos h.r_pos
  have ht : 0 ≤ p'.tolerance := by
    dsimp [p']
    exact mul_nonneg (by norm_num) h.htol.le
  have hhalf : closedBall h.u (h.r/2) ⊆ closedBall h.u h.r :=
    closedBall_subset_closedBall (by linarith [h.r_pos])
  have hstart : closedBall h.u (h.r/2) ⊆ closedBall p'.center p'.radius :=
    hhalf.trans h.start_ball
  obtain ⟨x,hx,hgood⟩ := roundedSolveM_correct basis p' hr h.hR ht hd hstart
    (h.probe_valid_inexact approx hω ha hb hsmall hretain herr) domain grad hD hG
    B k hl hu hratio
  have he : p'.tolerance = ω/2 := by
    dsimp [p']
    rw [hω]
    ring
  rw [he] at hx
  exact ⟨x,hx,hgood⟩

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
