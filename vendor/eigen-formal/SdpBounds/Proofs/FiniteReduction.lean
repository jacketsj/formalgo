import SdpBounds.Proofs.GeometricCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Reduction of both SDP genus bounds to the geometric certificate

Every step in Sections 6--8 after the ribbon-surface estimates is discharged
here, including the large-deficit case, the two-vertex exception, minimax, and
the passage from exact center to every `ξ ≥ 1`.
-/

open scoped BigOperators

namespace SdpBounds
namespace FiniteReduction

open Multigraph
open FiniteMinimax
open FallbackGram
open UnrestrictedAlgebra
open PointwiseNormAlgebra
open SdpFromGram

variable {G : Multigraph} {g : ℕ}

private theorem cast_card_pos (hn : 2 ≤ Fintype.card G.Vertex) :
    (0 : ℝ) < Fintype.card G.Vertex := by
  exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hn)

private theorem two_le_unrestricted_constant
    (hn : Fintype.card G.Vertex = 2) :
    (2 : ℝ) ≤
      912 * Real.pi * (g + 1) / Fintype.card G.Vertex := by
  rw [hn]
  have hπ := Real.pi_gt_three
  have hg : (1 : ℝ) ≤ (g : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le g)
  have hgπ := mul_le_mul_of_nonneg_left hg Real.pi_pos.le
  norm_num
  nlinarith

private theorem two_le_centered_constant
    (hn : Fintype.card G.Vertex = 2) :
    (2 : ℝ) ≤
      504 * Real.pi * (g + 1) / Fintype.card G.Vertex := by
  rw [hn]
  have hπ := Real.pi_gt_three
  have hg : (1 : ℝ) ≤ (g : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le g)
  have hgπ := mul_le_mul_of_nonneg_left hg Real.pi_pos.le
  norm_num
  nlinarith

/-- Pointwise unrestricted Gram estimate from the averaged sphere map. -/
theorem exists_unrestricted_pointwise
    (hn : 3 ≤ Fintype.card G.Vertex)
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (gcert : GeometricCertificate G g a) :
    ∃ X ∈ GramSet G (Fintype.card G.Vertex),
      payoff G X a ≤
        912 * Real.pi * (g + 1) / Fintype.card G.Vertex := by
  let n : ℝ := Fintype.card G.Vertex
  let D : ℝ :=
    ∑ v, (1 - normSq (gcert.average v))
  have hnR : 0 < n := by
    change (0 : ℝ) < Fintype.card G.Vertex
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 3) hn)
  by_cases hD : D ≤ n / 2
  · obtain ⟨X, hX, hpay⟩ :=
      exists_normalized_gram gcert.average a ha
        (by omega) gcert.center gcert.normSq_le_one hD
    refine ⟨X, hX, hpay.trans ?_⟩
    calc
      2 * G.weightedEnergy a gcert.average /
            Fintype.card G.Vertex
          ≤ 2 * (456 * Real.pi * (g + 1)) /
              Fintype.card G.Vertex := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left gcert.energy_bound (by norm_num))
              hnR.le
      _ = 912 * Real.pi * (g + 1) /
              Fintype.card G.Vertex := by ring
  · obtain ⟨X, hXone, hpay⟩ :=
      exists_pointwise_gram_le_three hn a ha
    have hone_n : (1 : ℝ) ≤ Fintype.card G.Vertex := by
      exact_mod_cast (le_trans (by omega : 1 ≤ 3) hn)
    have hX :
        X ∈ GramSet G (Fintype.card G.Vertex) :=
      GramSet_mono G hone_n (by omega) hXone
    refine ⟨X, hX, hpay.trans ?_⟩
    have hDlarge : n / 2 < D := lt_of_not_ge hD
    have hDbound : D ≤ 16 * Real.pi * (g + 1) :=
      gcert.deficit_bound
    have hπ : 0 < Real.pi := Real.pi_pos
    have hg : (0 : ℝ) < g + 1 := by positivity
    have hn_bound : n < 32 * Real.pi * (g + 1) := by
      nlinarith
    apply (le_div_iff₀ hnR).2
    nlinarith

/-- Uniform unrestricted SDP bound, conditional only on constructing the stated
geometric certificate for every fractional matching. -/
theorem unrestricted_of_geometric_certificates
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hgeom :
      ∀ a, G.IsFractionalMatching a →
        GeometricCertificate G g a) :
    G.gamma ≤
      912 * Real.pi * (g + 1) / Fintype.card G.Vertex := by
  by_cases hn2 : Fintype.card G.Vertex = 2
  · obtain ⟨X, hXone, huniform⟩ := exists_two_vertex_gram hn2
    have hX :
        X ∈ GramSet G (Fintype.card G.Vertex) :=
      GramSet_mono G (by rw [hn2]; norm_num) (by omega) hXone
    apply (gamma_le_of_uniform_gram (G := G) (by omega)
      _ X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.2)
    intro a ha
    exact (huniform a ha).trans (two_le_unrestricted_constant hn2)
  · have hn3 : 3 ≤ Fintype.card G.Vertex := by omega
    obtain ⟨X, hX, huniform⟩ :=
      exists_uniform_gram G
        (Fintype.card G.Vertex)
        (912 * Real.pi * (g + 1) / Fintype.card G.Vertex)
        (fun a ha => exists_unrestricted_pointwise hn3 a ha (hgeom a ha))
    exact gamma_le_of_uniform_gram (G := G) (by omega)
      _ X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.2 huniform

/-- Pointwise equal pointwise norm Gram estimate from the averaged sphere map. -/
theorem exists_centered_pointwise
    (hn : 3 ≤ Fintype.card G.Vertex)
    (a : G.EdgeWeight) (ha : G.IsFractionalMatching a)
    (gcert : GeometricCertificate G g a) :
    ∃ X ∈ GramSet G 1,
      payoff G X a ≤
        504 * Real.pi * (g + 1) / Fintype.card G.Vertex := by
  obtain ⟨X, hX, hpay⟩ :=
    exists_exact_gram_of_averages gcert.average a ha hn
      gcert.center gcert.normSq_le_one
  refine ⟨X, hX, hpay.trans ?_⟩
  have hnR : (0 : ℝ) < Fintype.card G.Vertex := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 3) hn)
  apply div_le_div_of_nonneg_right _ hnR.le
  calc
    G.weightedEnergy a gcert.average +
          3 * ∑ v, (1 - normSq (gcert.average v))
        ≤ 456 * Real.pi * (g + 1) +
            3 * (16 * Real.pi * (g + 1)) :=
      add_le_add gcert.energy_bound
        (mul_le_mul_of_nonneg_left gcert.deficit_bound (by norm_num))
    _ = 504 * Real.pi * (g + 1) := by ring

/-- Uniform centered SDP bound at every `ξ ≥ 1`, conditional only on the
geometric certificates. -/
theorem centered_of_geometric_certificates
    (hn : 2 ≤ Fintype.card G.Vertex)
    {ξ : ℝ} (hξ : 1 ≤ ξ)
    (hgeom :
      ∀ a, G.IsFractionalMatching a →
        GeometricCertificate G g a) :
    G.gammaXi ξ ≤
      504 * Real.pi * (g + 1) / Fintype.card G.Vertex := by
  let B : ℝ :=
    504 * Real.pi * (g + 1) / Fintype.card G.Vertex
  have hn1 : 1 ≤ Fintype.card G.Vertex := by omega
  obtain ⟨X, hXone, huniform⟩ :
      ∃ X ∈ GramSet G 1,
        ∀ a, G.IsFractionalMatching a → payoff G X a ≤ B := by
    by_cases hn2 : Fintype.card G.Vertex = 2
    · obtain ⟨X, hX, hpay⟩ := exists_two_vertex_gram hn2
      exact ⟨X, hX, fun a ha =>
        (hpay a ha).trans (two_le_centered_constant hn2)⟩
    · have hn3 : 3 ≤ Fintype.card G.Vertex := by omega
      exact exists_uniform_gram G 1 B fun a ha =>
        exists_centered_pointwise hn3 a ha (hgeom a ha)
  have hXξ : X ∈ GramSet G ξ :=
    GramSet_mono G hξ hn1 hXone
  exact gammaXi_le_of_uniform_gram hn1 ξ B X hXξ huniform

end FiniteReduction
end SdpBounds
