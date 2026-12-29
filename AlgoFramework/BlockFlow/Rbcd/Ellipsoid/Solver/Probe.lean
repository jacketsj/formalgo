import BlockFlow.Rbcd.Ellipsoid.Solver.Termination
import BlockFlow.Rbcd.Ellipsoid.Separation

/-! # Actual local objective probe (paper §5.2)

The starting-ball test is performed first, then a domain
separator. Only a point accepted by both tests is submitted
to the gradient test. A failed gradient test uses the gradient
itself as the central-cut normal. The unknown minimizer occurs
only in the analytic certificate, never in the probe algorithm. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver
open scoped RealInnerProductSpace
open Set Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure ProbeData (E : Type) where
  center : E
  radius : ℝ
  tolerance : ℝ
  /-- None enters the domain; some normal requests a domain cut. -/
  domain : E → Option E
  gradient : E → E

/-- The actual decisions, in the order required for a barrier
objective that is only evaluated inside its domain. -/
noncomputable def ProbeData.probe (p : ProbeData E) (x : E) : Option E :=
  if p.radius<‖x-p.center‖ then some (x-p.center)
  else
    match p.domain x with
    | some a => some a
    | none =>
      let g := p.gradient x
      if ‖g‖≤p.tolerance then none else some g

/-- All analytic data are stated on the relevant domain and
the local neighborhood of an unknown stationary minimizer. The
domain separator certificate only concerns centers inside the
starting ball. -/
structure Analytic (p : ProbeData E) where
  D : Set E
  f : E → ℝ
  u : E
  ρ : ℝ
  K : ℝ
  μ : ℝ
  A : ℝ
  hR : 0<p.radius
  htol : 0<p.tolerance
  hρ : 0<ρ
  hK : 0<K
  hμ : 0<μ
  hA : 0<A
  strong : StrongConvexOn D μ f
  u_mem : u∈D
  minimum : ∀ z∈D,f u≤f z
  stationary : p.gradient u=0
  local_ball : closedBall u ρ ⊆ D
  lipschitz : ∀ y∈closedBall u ρ, ‖p.gradient y-p.gradient u‖≤K*‖y-u‖
  upper : ∀ y∈closedBall u ρ, f y-f u≤A*‖y-u‖
  tangent : ∀ x∈D, ∀ y∈D, f x+⟪p.gradient x,y-x⟫≤f y
  start_ball : closedBall u (retainedRadius ρ K p.tolerance μ A)⊆closedBall p.center p.radius
  domain_cut : ∀ x∈closedBall p.center p.radius,
    match p.domain x with
    | none => x∈D
    | some a => a≠0 ∧ closedBall u (retainedRadius ρ K p.tolerance μ A)⊆{z | ⟪a,z-x⟫≤0}

noncomputable def Analytic.r {p : ProbeData E} (h : Analytic p) :=
  retainedRadius h.ρ h.K p.tolerance h.μ h.A

def Analytic.good {p : ProbeData E} (h : Analytic p) (x : E) : Prop :=
  x∈closedBall p.center p.radius ∧ x∈h.D ∧ ‖p.gradient x‖≤p.tolerance

theorem Analytic.r_pos {p : ProbeData E} (h : Analytic p) : 0<h.r :=
  retainedRadius_pos h.hρ h.hK h.htol h.hμ h.hA

-- Sketch: The outside-ball cut is safe by the original starting
-- ball. The domain callback handles the second branch. In the
-- remaining branch the actual gradient test either accepts or
-- uses the explicit retained-radius separation theorem.
theorem probe_valid {p : ProbeData E} (h : Analytic p) (x : E) :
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
        refine ⟨?_,gradient_cut_contains p.gradient h.hρ h.hK h.htol h.hμ h.hA h.strong
          h.u_mem hdom h.minimum h.stationary h.local_ball h.lipschitz h.upper (h.tangent x hdom) (lt_of_not_ge hg)⟩
        intro hz
        rw [hz,norm_zero] at hg
        exact hg h.htol.le

variable [FiniteDimensional ℝ E]

/-- The exact numeric interpretation of the controller interfaces.
The minimizer and analytic bounds supply erased certificates only. -/
noncomputable def provider {p : ProbeData E} (h : Analytic p) : ∀ q, Reply h.u h.r h.good q
  | .probe x => ⟨p.probe x,probe_valid h x⟩
  | .cut s a => ⟨advance s a,rfl⟩

end BlockFlow.Rbcd.Ellipsoid.Solver
