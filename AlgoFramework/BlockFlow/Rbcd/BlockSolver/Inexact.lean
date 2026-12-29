import BlockFlow.Rbcd.BlockSolver.Rounded
import BlockFlow.Rbcd.Ellipsoid.Solver.Inexact.Solve

/-! # A block response using an approximate residual callback -/
namespace BlockFlow.Rbcd.BlockSolver.Inexact
open Ellipsoid.Solver Dense Gen Spec Engine

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {w : Fin S.N → ℝ} {R ω ρ L a b : ℝ} {n : ℕ}

variable (basis : OrthonormalBasis (Fin n) ℝ (Space S i))
    (test : DomainCall ℝ n) (grad : GradCall ℝ n)

noncomputable def decode (x : Space S i) : Space S i :=
  basis.repr.symm (WithLp.toLp 2 (evalExact (grad (coordinates basis x))))

noncomputable def response (r : Fin S.N → ℝ) (R ω ρ L : ℝ) : Fin S.N → ℝ :=
  let B := bits S i R (ω/3) ρ L + 1
  let ans := evalExact (roundedSolveM test grad (coordinates basis 0) R (ω/2) B (B+B))
  match ans.1 with
  | none => r
  | some z => put S i r (basis.repr.symm (WithLp.toLp 2 z))

/-- The domain separator can be strengthened independently of the
residual callback. Expose success of the actual call so clients can
distinguish a returned vector from the exhaustion branch. -/
theorem solve_of_certificate (hr : S.Dom r) (hR : 0 < R) (hrb : ∀ c, |r c| ≤ R)
    (sep : Space S i → Option (Space S i))
    (cert : MonotoneData {probe S i r v R (ω/3) with domain := sep})
    (hradius : cert.r = retained S i R (ω/3) ρ L)
    (hinterior : ∀ x ∈ cert.D, Interior S i x)
    (hD : ∀ x, evalExact (test (coordinates basis x)) =
      (sep x).map (coordinates basis))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*(ω/3) ≤ (ω/3)/2)
    (hretain : 4*R*(a + b*(ω/3)) ≤ retained S i R (ω/3) ρ L * (ω/3))
    (herr : ∀ x : Space S i, ‖x‖ ≤ R → x ∈ cert.D →
      ‖decode basis grad x - residual S i r v x‖ ≤ a + b*‖residual S i r v x‖) :
    let B := bits S i R (ω/3) ρ L + 1
    ∃ x, (evalExact (roundedSolveM test grad (coordinates basis 0) R (ω/2) B (B+B))).1 =
      some (coordinates basis x) ∧ S.IsApproxBlockResponse r v i ω (put S i r x) ∧
      ∀ c, |put S i r x c| ≤ R := by
  intro B
  rw [← hradius] at hretain
  have hn : Module.finrank ℝ (Space S i) = n := by
    simpa using Module.finrank_eq_card_basis basis.toBasis
  have hd : 2 ≤ n := by rw [← hn,dimension]; omega
  let B₀ := bits S i R (ω/3) ρ L
  obtain ⟨hl₀,hu₀,hb₀⟩ := bounds S i hR (ω := ω/3) (ρ := ρ) (L := L) (hradius ▸ cert.r_pos)
  have hpow : (2:ℝ)^B = 2 * (2:ℝ)^B₀ := by
    unfold B
    rw [pow_succ]
    ring
  have hl : ((2:ℝ)^B)⁻¹ ≤ cert.r/2 := by
    have he : ((2:ℝ)^B)⁻¹ = ((2:ℝ)^B₀)⁻¹/2 := by
      rw [hpow]
      field_simp
    rw [he]
    rw [hradius]
    exact div_le_div_of_nonneg_right hl₀ (by norm_num)
  have hu : R ≤ (2:ℝ)^B := by
    rw [hpow]
    exact hu₀.trans (by linarith [show 0 ≤ (2:ℝ)^B₀ by positivity])
  have hratio : R/(cert.r/2) ≤ (2:ℝ)^(B+B) := by
    calc
      _ = 2*(R/retained S i R (ω/3) ρ L) := by rw [hradius]; ring
      _ ≤ 2*(2:ℝ)^(B₀+B₀) := mul_le_mul_of_nonneg_left hb₀ (by norm_num)
      _ = (2:ℝ)^(B₀+B₀+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold B; omega)
  have hG (x : Space S i) :
      evalExact (grad (coordinates basis x)) = coordinates basis (decode basis grad x) := by
    funext j
    unfold decode coordinates
    rw [LinearIsometryEquiv.apply_symm_apply]
  have herr' (x : Space S i) (hx : x ∈ Metric.closedBall (probe S i r v R (ω/3)).center R)
      (hd : x ∈ cert.D) :
      ‖decode basis grad x-residual S i r v x‖ ≤ a+b*‖residual S i r v x‖ :=
    herr x (mem_closedBall_zero_iff.mp hx) hd
  obtain ⟨x,he,hx⟩ := roundedSolveM_inexact basis cert (decode basis grad)
    (ω := ω) rfl ha hb hsmall hretain herr' hd test grad hD hG B (B+B) hl hu hratio
  refine ⟨x,he,accepted S i r v hr x (hinterior _ hx.2.1) hx.2.2, ?_⟩
  have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx.1
  intro c
  unfold put
  split
  · exact (abs_coord _ _).trans hx'
  · exact hrb c

-- Sketch: specialize to the original interior test and decode by basis inversion.
theorem correct (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (h : Regular S i w ρ L) (hR : 0 < R) (hω : 0 < ω)
    (hsize : 5 * S.bCoef r i + 1 ≤ R) (hrb : ∀ c, |r c| ≤ R)
    (hD : ∀ x, evalExact (test (coordinates basis x)) =
      (domain S i x).map (coordinates basis))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsmall : a + b*(ω/3) ≤ (ω/3)/2)
    (hretain : 4*R*(a + b*(ω/3)) ≤ retained S i R (ω/3) ρ L * (ω/3))
    (herr : ∀ x : Space S i, ‖x‖ ≤ R → Interior S i x →
      ‖decode basis grad x - residual S i r v x‖ ≤ a + b*‖residual S i r v x‖) :
    S.IsApproxBlockResponse r v i ω (response basis test grad r R ω ρ L) ∧
      ∀ c, |response basis test grad r R ω ρ L c| ≤ R := by
  let cert := certificate S i hr hw h hR (show 0 < ω/3 by positivity) hsize
  obtain ⟨x,he,hx⟩ := solve_of_certificate basis test grad hr hR hrb
    (domain S i) cert (ρ := ρ) (L := L) rfl (fun _ h => h) hD ha hb hsmall hretain herr
  have hm : response basis test grad r R ω ρ L = put S i r x := by
    unfold response
    dsimp only
    rw [he]
    change put S i r (basis.repr.symm (basis.repr x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hm]
  exact hx

end BlockFlow.Rbcd.BlockSolver.Inexact
