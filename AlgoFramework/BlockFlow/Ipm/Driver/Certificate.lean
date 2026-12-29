import BlockFlow.Ipm.Certificate
import BlockFlow.Core.System

/-!
# L6: certificate tests and the scale bound

Paper §6, "Prices", Equation (8). The exit service supplies an exactly
balanced flow, vertex prices, and the bound on the certificate gap from
the preceding approximate center. A failed test bounds the old scale
times OPT, which licenses a doubling of the scale. This argument is
independent of the implementation of the exit service and of linearity
of the cost.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Ipm.Certificate

variable {I : BlockInstance}

/-- Flow and vertex prices produced together by an exit attempt. -/
structure ExitResult (I : BlockInstance) where
  flow : Fin I.m → ℝ
  price : Fin I.n → ℝ

/-- The exit contract at scale τ, from the balance, price and convexity facts. -/
def ExitOK (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (δ τ : ℝ)
    (out : ExitResult I) : Prop :=
  I.Feasible out.flow ∧ Subgradient I gC (I.load out.flow) ∧
    I.objective out.flow - certificateValue I gC out.flow out.price ≤ I.nu / τ + δ / 8

/-- The test made using the returned flow and prices (paper Eq. (3)). -/
def Passes (gC : (Fin I.J → ℝ) → Fin I.J → ℝ) (ε δ : ℝ)
    (out : ExitResult I) : Prop :=
  I.objective out.flow ≤ (1 + ε) * certificateValue I gC out.flow out.price + δ

/-- A passing exit certificate certifies a feasible approximate solution. -/
-- Sketch: Apply objective_le_of_certificate with the balance and subgradient facts.
theorem exit_correct {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ τ : ℝ}
    {out : ExitResult I} (hε : 0 ≤ ε) (h : ExitOK gC δ τ out) (hp : Passes gC ε δ out) :
    I.Feasible out.flow ∧ I.objective out.flow ≤ (1 + ε) * I.OPT + δ := by
  exact ⟨h.1, objective_le_of_certificate I gC out.flow out.price ε δ hε hp
    h.1.2 h.2.1 ⟨out.flow, h.1⟩⟩

/-- Equation (8) suffices for the exit certificate test to pass. -/
-- Sketch: The objective is at least OPT. The excess over (1+ε) times the
-- certificate is (1+ε) times the gap minus ε times the objective. Use
-- 2ν = 6m and τ(ε OPT+δ) ≥ 8m to make this excess at most δ.
theorem passes_of_scale {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ τ : ℝ}
    {out : ExitResult I} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hτ : 0 < τ) (h : ExitOK gC δ τ out)
    (hscale : 8 * I.m ≤ τ * (ε * I.OPT + δ)) : Passes gC ε δ out := by
  have hopt_le := I.OPT_le h.1
  obtain ⟨fopt, hfopt, hvalue⟩ := I.exists_optimal ⟨out.flow, h.1⟩
  have hopt0 : 0 ≤ I.OPT := by
    rw [← hvalue]
    exact I.objective_nonneg fun e => (hfopt.1 e).1
  have hgap := h.2.2
  have hlim0 : 0 ≤ I.nu / τ + δ / 8 := by
    unfold BlockInstance.nu
    positivity
  have htwo : 2 * (I.nu / τ + δ / 8) ≤ ε * I.OPT + δ := by
    have hs : 8 * (I.m : ℝ) / τ ≤ ε * I.OPT + δ := by
      rw [div_le_iff₀ hτ]
      simpa [mul_comm] using hscale
    have hεopt := mul_nonneg hε0 hopt0
    have heq : 2 * (I.nu / τ + δ / 8) = 3 / 4 * (8 * I.m / τ) + δ / 4 := by
      unfold BlockInstance.nu
      ring
    rw [heq]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ 1 + ε)
  have hbound := mul_le_mul_of_nonneg_right (show 1 + ε ≤ 2 by linarith) hlim0
  have hcost := mul_le_mul_of_nonneg_left hopt_le hε0
  unfold Passes
  nlinarith only [hscaled, hbound, htwo, hcost]

/-- A failed test gives the scale bound required before doubling τ. -/
-- Sketch: Contrapose passes_of_scale; drop the positive δ term and divide by ε.
theorem scale_of_failure {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ τ : ℝ}
    {out : ExitResult I} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hτ : 0 < τ) (h : ExitOK gC δ τ out) (hfail : ¬ Passes gC ε δ out) :
    τ * I.OPT < 8 * I.m / ε := by
  have hs : τ * (ε * I.OPT + δ) < 8 * I.m :=
    lt_of_not_ge (fun hscale => hfail (passes_of_scale hε0.le hε1 hδ hτ h hscale))
  rw [lt_div_iff₀ hε0]
  nlinarith only [hs, mul_pos hτ hδ]

/-- By the capped scale τ ≥ 8m/δ every valid exit result passes. -/
-- Sketch: Nonnegativity of OPT implies Equation (8) at the capped scale.
theorem passes_at_cap {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {ε δ τ : ℝ}
    {out : ExitResult I} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hτ : 0 < τ) (h : ExitOK gC δ τ out) (hcap : 8 * I.m ≤ τ * δ) :
    Passes gC ε δ out := by
  obtain ⟨fopt, hfopt, hvalue⟩ := I.exists_optimal ⟨out.flow, h.1⟩
  have hopt0 : 0 ≤ I.OPT := by
    rw [← hvalue]
    exact I.objective_nonneg fun e => (hfopt.1 e).1
  apply passes_of_scale hε0 hε1 hδ hτ h
  calc 8 * I.m ≤ τ * δ := hcap
    _ ≤ τ * (ε * I.OPT + δ) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hε0 hopt0]) hτ.le

end BlockFlow.Ipm.Driver
