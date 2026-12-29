import BlockFlow.Rbcd.BlockSolver.Inexact
import BlockFlow.Rbcd.BlockSolver.Inexact.Certificate

/-! # The guarded block response with an inexact residual -/
namespace BlockFlow.Rbcd.BlockSolver.Inexact
open Ellipsoid.Solver Dense Gen Spec Engine

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L a b : ℝ} {n : ℕ}

variable (basis : OrthonormalBasis (Fin n) ℝ (Space S i))
    (test : DomainCall ℝ n) (grad : GradCall ℝ n)

-- Sketch: keep the original search clock and use the guarded certificate
-- at one third tolerance. All accepted points have strictly positive margin.
theorem solve_guarded (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w (2*ρ) L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) (hrb : ∀ c, |r c| ≤ R)
    (hD : ∀ x, evalExact (test (coordinates basis x)) =
      (guarded ρ x).map (coordinates basis))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*(ω/3) ≤ (ω/3)/2)
    (hretain : 4*R*(a + b*(ω/3)) ≤ retained S i R (ω/3) ρ L * (ω/3))
    (herr : ∀ x : Space S i, ‖x‖ ≤ R → Inside ρ x →
      ‖decode basis grad x - residual S i r v x‖ ≤ a + b*‖residual S i r v x‖) :
    let B := bits S i R (ω/3) ρ L + 1
    ∃ x, (evalExact (roundedSolveM test grad (coordinates basis 0) R (ω/2) B (B+B))).1 =
      some (coordinates basis x) ∧ S.IsApproxBlockResponse r v i ω (put S i r x) ∧
      ∀ c, |put S i r x c| ≤ R := by
  have htol : 0 < ω/3 := by positivity
  let cert := guardCertificate S i hr hw h hR htol hsize
  obtain ⟨hD',_,_,_,_,hret⟩ := guardCertificate_data S i hr hw h hR htol hsize
  have inside (x : Space S i) (hx : x ∈ cert.D) : Inside ρ x := by
    change x ∈ {y : Space S i | Inside ρ y}
    rw [← hD']
    exact hx
  refine solve_of_certificate basis test grad hr hR hrb (guarded ρ) cert
    (ρ := ρ) (L := L) hret ?_ hD ha hb hsmall hretain ?_
  · intro x hx c
    have hi : Inside ρ x := inside x hx
    linarith only [hi c,h.radius_pos]
  · intro x hx hx'
    exact herr x hx (inside x hx')

end BlockFlow.Rbcd.BlockSolver.Inexact
