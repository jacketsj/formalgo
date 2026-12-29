import BlockFlow.Rbcd.BlockSolver.Certificate
import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedSolve
import BlockFlow.Gen.Dyadic

/-! # A bounded block-response algorithm with finite root precision

The two range estimates are selected from the input constants. The
exact response appears only in the correctness proof. Paper §5.2.
-/
namespace BlockFlow.Rbcd.BlockSolver

open Ellipsoid.Solver Dense Gen Spec Engine

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L : ℝ}

structure Implementation (S : SaddleSystem) (i : Fin S.q)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) where
  n : ℕ
  basis : OrthonormalBasis (Fin n) ℝ (Space S i)
  test : DomainCall ℝ n
  grad : GradCall ℝ n
  test_eq : ∀ x, evalExact (test (coordinates basis x)) =
    (domain S i x).map (coordinates basis)
  grad_eq : ∀ x, evalExact (grad (coordinates basis x)) =
    coordinates basis (residual S i r v x)

noncomputable def bits (S : SaddleSystem) (i : Fin S.q) (R ω ρ L : ℝ) :=
  scaleBits (max R (retained S i R ω ρ L)⁻¹)

-- Sketch: A common dyadic upper bound for R and the inverse retained
-- radius bounds their product by its square.
theorem bounds (S : SaddleSystem) (i : Fin S.q) (hR : 0 < R)
    (hp : 0 < retained S i R ω ρ L) :
    let B := bits S i R ω ρ L
    ((2:ℝ)^B)⁻¹ ≤ retained S i R ω ρ L ∧ R ≤ (2:ℝ)^B ∧
      R / retained S i R ω ρ L ≤ (2:ℝ)^(B+B) := by
  let t := retained S i R ω ρ L
  have hm := le_dyadicScale (max R t⁻¹)
  obtain ⟨hu,hl⟩ := max_le_iff.mp hm
  refine ⟨?_, hu, ?_⟩
  · simpa [bits, dyadicScale, t] using one_div_le_one_div_of_le (inv_pos.mpr hp) hl
  · rw [div_eq_mul_inv, pow_add]
    exact mul_le_mul hu hl (by positivity) (hR.le.trans hu)

namespace Implementation

variable (m : Implementation S i r v)

/-- The search itself only consumes callbacks, radii and tolerances. -/
noncomputable def response (R ω ρ L : ℝ) : Fin S.N → ℝ :=
  let B := bits S i R ω ρ L
  let ans := evalExact (roundedSolveM m.test m.grad (coordinates m.basis 0) R ω B (B+B))
  match ans.1 with
  | none => r
  | some z => put S i r (m.basis.repr.symm (WithLp.toLp 2 z))

-- Sketch: The monotone separator retains a ball throughout the
-- rounded controller. Recover block coordinates by basis inversion.
theorem correct (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w ρ L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) (hrb : ∀ c, |r c| ≤ R) :
    S.IsApproxBlockResponse r v i ω (m.response R ω ρ L) ∧
      ∀ c, |m.response R ω ρ L c| ≤ R := by
  let cert := certificate S i hr hw h hR hω hsize
  have hn : Module.finrank ℝ (Space S i) = m.n := by
    simpa using Module.finrank_eq_card_basis m.basis.toBasis
  have hd : 2 ≤ m.n := by rw [← hn, dimension]; omega
  let B := bits S i R ω ρ L
  obtain ⟨hl,hu,hb⟩ := bounds S i hR (ω := ω) (ρ := ρ) (L := L) cert.r_pos
  obtain ⟨x,he,hx⟩ := roundedSolveM_correct m.basis (probe S i r v R ω)
    cert.r_pos cert.hR cert.htol.le hd cert.start_ball cert.probe_valid
    m.test m.grad m.test_eq m.grad_eq B (B+B) hl hu hb
  have hm : m.response R ω ρ L = put S i r x := by
    unfold response
    simp only [probe] at he
    dsimp only
    rw [he]
    change put S i r (m.basis.repr.symm (m.basis.repr x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hm]
  refine ⟨accepted S i r v hr x hx.2.1 hx.2.2, ?_⟩
  have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.1
  intro c
  unfold put
  split
  · exact (abs_coord _ _).trans hx'
  · exact hrb c

end Implementation
end BlockFlow.Rbcd.BlockSolver
