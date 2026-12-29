import BlockFlow.Applications.Circuit.Precision.PublicAccuracy

set_option linter.all false

/-! # Finite arithmetic for one cost circuit

Use b significant fractional bits in the floating forward pass
and a signed fixed grid for the reverse pass. The derivative error
is measured after multiplying by the corresponding positive input.
The work counts the finite arithmetic kernels. It excludes loading
represented leaves and managing the shared table. -/

namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow Applications Circuit Circuit.Precision FloatWords Gen.Curvature

/-- A single scale suffices for the value and every derivative.
R bounds both the gate count and the degree at every gate. -/
theorem circuitPrecision {J : ℕ} (c : Circuit J) (x : Fin J → ℝ)
    (hs : c.SafeAtZero) (hx : x ∈ posOrthant)
    (R : ℕ) (hr : 1 ≤ R) (hn : c.size ≤ R)
    (hd : ∀ i : Fin c.size, c.dag.degrees[i.val] ≤ R)
    (ε : ℝ) (hε : ε ≤ 1) (b : ℕ) (hb : 1 ≤ b)
    (hscl : 512 * (R : ℝ)^4 ≤ ε * 2^b)
    (literal : ℝ → Words) (input : Fin J → Words) (hl : LeafRep b literal input x) :
    let z := finiteService b c literal input
    let W := b + 2 * Nat.clog 2 R + 3
    z.scalarWork ≤ c.size*(32*b+8*W+85) + J*(28*b+12*W+58) ∧
    |real b z.cost - c.cost x| ≤ ε * c.cost x ∧
    ∀ j : Fin J, |signedReal b z.gradient[j.val] - costGrad c.cost x j| * x j ≤ ε * c.cost x := by
  intro z W
  have hdeg : c.formalDegree ≤ R := hd c.out
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hs' : 512 * (R : ℝ)^4 ≤ ε * (scale b : ℝ) := by simpa [scale] using hscl
  obtain ⟨hsmall,hv,hg⟩ := error_budget (by exact_mod_cast hr : 1 ≤ (R : ℝ))
    (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) (Nat.cast_le.mpr hdeg) (Nat.cast_nonneg _)
    hS hε hs'
  obtain ⟨hc,hj⟩ := finite_service_error b hb c literal input x hl hs hx R hr hd hsmall
  have hnz := c.nonneg hs (x := x) (fun j => (hx j).le)
  refine ⟨finite_service_work b W hb c literal input x hl hs hx R hr hd
    (adjoint_bits_public b c R R hr hn le_rfl hdeg),
    hc.trans (mul_le_mul_of_nonneg_right hv hnz),?_⟩
  intro j
  exact (le_div_iff₀ (hx j)).mp ((hj j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hnz) (hx j).le))

end Formalgo.Algorithms.BlockConvexFlow
