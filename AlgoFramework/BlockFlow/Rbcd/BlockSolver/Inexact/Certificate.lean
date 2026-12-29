import BlockFlow.Rbcd.BlockSolver.Certificate
import BlockFlow.Rbcd.BlockSolver.Inexact.Margin

/-! # Retained-ball certificate for a margin-guarded block probe -/
namespace BlockFlow.Rbcd.BlockSolver.Inexact
open Metric Ellipsoid.Solver
open scoped RealInnerProductSpace

variable (S : SaddleSystem) (i : Fin S.q) {r : Fin S.N→ℝ} {v : Fin S.p→ℝ}
  {w : Fin S.N→ℝ} {R ω ρ L : ℝ}

noncomputable def guardProbe (r : Fin S.N→ℝ) (v : Fin S.p→ℝ)
    (R ω ρ : ℝ) : ProbeData (Space S i) :=
  {probe S i r v R ω with domain := guarded ρ}

-- Sketch: restrict regularity to radius ρ for the original certificate.
-- The stronger regularity retains the guarded ball of radius ρ.
-- Reuse the original monotonicity on the smaller guarded domain.
noncomputable def guardCertificate
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w (2*ρ) L) (hR : 0<R) (hω : 0<ω)
    (hsize : 5*S.bCoef r i+1≤R) :
    MonotoneData (guardProbe S i r v R ω ρ) := by
  have hρ : 0 < ρ := by linarith [h.radius_pos]
  have h' : Regular S i w ρ L :=
    ⟨hρ,h.lip_nonneg,
      fun z hz => h.interior z (fun c => (hz c).trans (by linarith)),
      fun z hdom hz δ hδ => h.lip z hdom (fun c => (hz c).trans (by linarith)) δ hδ⟩
  let c := certificate S i hr hw h' hR hω hsize
  have hD : {x | Inside ρ x} ⊆ c.D := by
    intro x hx j
    have hi := hx j
    change S.lo j.val < x (.inr j)
    linarith
  have hball : closedBall c.u c.ρ ⊆ {x | Inside ρ x} := by
    change closedBall (pack S i w) (min 1 ρ) ⊆ _
    exact (closedBall_subset_closedBall (min_le_right 1 ρ)).trans (guarded_ball h)
  refine ⟨{x | Inside ρ x},c.u,c.ρ,c.K,c.μ,hR,hω,c.hρ,c.hK,c.hμ,c.stationary,hball,
    c.lipschitz,fun x hx hxD z hz => c.mono x hx (hD hxD) z hz,
    c.start_ball,?_⟩
  intro x hx
  simp only [guardProbe,probe,Set.mem_setOf_eq]
  have hg := guarded_separates ρ x
  cases he : guarded ρ x with
  | none => rwa [he] at hg
  | some a =>
    rw [he] at hg
    refine ⟨hg.1,fun z hz => hg.2 z (hball ?_)⟩
    apply closedBall_subset_closedBall _ hz
    unfold monotoneRadius Ellipsoid.separationDistance
    refine (min_le_left _ _).trans ?_
    exact (div_le_div_of_nonneg_right (min_le_left c.ρ (ω/c.K)) (by norm_num : (0:ℝ) ≤ 2)).trans
      (div_le_self c.hρ.le (by norm_num : (1:ℝ) ≤ 2))

-- Sketch: The fields are those of the original certificate on radius ρ.
theorem guardCertificate_data
    (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w (2*ρ) L) (hR : 0<R) (hω : 0<ω)
    (hsize : 5*S.bCoef r i+1≤R) :
    let c := guardCertificate S i hr hw h hR hω hsize
    c.D = {x | Inside ρ x} ∧ c.u = pack S i w ∧
      c.ρ = min 1 ρ ∧ c.K = slope S i L ∧
      c.μ = 1/(1+R) ∧ c.r = retained S i R ω ρ L := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end BlockFlow.Rbcd.BlockSolver.Inexact
