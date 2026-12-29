import SdpBounds.Proofs.CoveringDual
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Attainment for the finite covering linear program

The general proper-cone version of Farkas' lemma used in
`CoveringDual.lean` puts a target in the closure of a linear image.  For the
particular covering program that closure can be removed.  Indeed, the
objective coordinate bounds the sum of the nonnegative vertex variables, so
an approximating sequence has a convergent subsequence.
-/

open scoped BigOperators Topology
open Filter

namespace SdpBounds
namespace CoveringAttainment

open Multigraph
open CoveringDual

variable (G : Multigraph)

/-- Exact strong duality for the vertex-covering LP, in the direction used by
the SDP proof. -/
theorem exists_coveringPotential
    [Nonempty G.Vertex] [Nonempty G.Edge]
    (d : G.EdgeWeight) (B : ℝ)
    (hdual :
      ∀ a, G.IsFractionalMatching a →
        ∑ e, a e * d e ≤ B) :
    ∃ y : G.Potential,
      (∀ v, 0 ≤ y v) ∧
      (∀ e, d e ≤ y (G.source e) + y (G.target e)) ∧
      (∑ v, y v) ≤ B := by
  classical
  have hB : 0 ≤ B := by
    have h := hdual 0 ⟨by simp, by simp [Multigraph.weightedDegree]⟩
    simpa using h
  have hcone :=
    mem_coveringCone_of_forall_fractional G d B hdual
  change packTarget G d B ∈
      closure
        ((ProperCone.positive ℝ (ConeDomain G)).toPointedCone.map
          (coveringMap G : ConeDomain G →ₗ[ℝ] ConeTarget G)) at hcone
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos (n : ℕ) : 0 < ε n := by
    dsimp only [ε]
    positivity
  have hεle (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one (by positivity)).2
    norm_num
  have happ (n : ℕ) :
      ∃ w : ConeDomain G,
        0 ≤ w ∧
        ‖packTarget G d B - coveringMap G w‖ < ε n := by
    obtain ⟨b, hb, hdist⟩ :=
      (Metric.mem_closure_iff.mp hcone) (ε n) (hεpos n)
    change b ∈
      (ProperCone.positive ℝ (ConeDomain G)).toPointedCone.map
        (coveringMap G : ConeDomain G →ₗ[ℝ] ConeTarget G) at hb
    rw [PointedCone.mem_map] at hb
    obtain ⟨w, hw, hwb⟩ := hb
    refine ⟨w, by simpa using hw, ?_⟩
    change coveringMap G w = b at hwb
    calc
      ‖packTarget G d B - coveringMap G w‖ =
          dist (packTarget G d B) b := by
            rw [hwb, dist_eq_norm]
      _ < ε n := hdist
  let w : ℕ → ConeDomain G := fun n => Classical.choose (happ n)
  have hw (n : ℕ) : 0 ≤ w n :=
    (Classical.choose_spec (happ n)).1
  have hdist (n : ℕ) :
      ‖packTarget G d B - coveringMap G (w n)‖ < ε n :=
    (Classical.choose_spec (happ n)).2
  let yseq : ℕ → G.Potential := fun n => domainY G (w n)
  have hy_nonneg (n : ℕ) (v : G.Vertex) : 0 ≤ yseq n v := by
    exact hw n (.inl v)
  have hcoord (n : ℕ) (i : G.Edge ⊕ Unit) :
      |packTarget G d B i - coveringMap G (w n) i| < ε n := by
    have hi := (pi_norm_lt_iff (hεpos n)).mp (hdist n) i
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hi
  have hsum_bound (n : ℕ) :
      (∑ v, yseq n v) ≤ B + 1 := by
    have hc := (abs_lt.mp (hcoord n (.inr ()))).1
    have ht := hw n (.inr (.inr ()))
    change
      -ε n <
        B - ((∑ v, domainY G (w n) v) + domainT G (w n)) at hc
    change (0 : ℝ) ≤ domainT G (w n) at ht
    change (∑ v, domainY G (w n) v) ≤ B + 1
    linarith [hεle n]
  let K : Set G.Potential :=
    {y | ∀ v, y v ∈ Set.Icc (0 : ℝ) (B + 1)}
  have hKcompact : IsCompact K := by
    exact isCompact_pi_infinite fun _ => isCompact_Icc
  have hyseqK (n : ℕ) : yseq n ∈ K := by
    intro v
    refine ⟨hy_nonneg n v, ?_⟩
    calc
      yseq n v ≤ ∑ u, yseq n u := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
        exact le_add_of_nonneg_left
          (Finset.sum_nonneg fun u _ => hy_nonneg n u)
      _ ≤ B + 1 := hsum_bound n
  obtain ⟨y, hyK, φ, hφmono, hφlim⟩ :=
    hKcompact.tendsto_subseq hyseqK
  refine ⟨y, fun v => (hyK v).1, ?_, ?_⟩
  · intro e
    have hinc :
        Tendsto
          (fun n =>
            yseq (φ n) (G.source e) +
              yseq (φ n) (G.target e) + ε (φ n))
          atTop
          (𝓝 (y (G.source e) + y (G.target e))) := by
      have hs :
          Tendsto (fun n => yseq (φ n) (G.source e))
            atTop (𝓝 (y (G.source e))) :=
        (tendsto_pi_nhds.mp hφlim) (G.source e)
      have ht :
          Tendsto (fun n => yseq (φ n) (G.target e))
            atTop (𝓝 (y (G.target e))) :=
        (tendsto_pi_nhds.mp hφlim) (G.target e)
      have hεzero :
          Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := by
        exact
          tendsto_one_div_add_atTop_nhds_zero_nat.comp
            hφmono.tendsto_atTop
      simpa only [add_zero] using (hs.add ht).add hεzero
    apply ge_of_tendsto' hinc
    intro n
    have he := (abs_lt.mp (hcoord (φ n) (.inl e))).2
    have hz := hw (φ n) (.inr (.inl e))
    change
      d e -
          (incidencePotential G (domainY G (w (φ n))) e -
            domainZ G (w (φ n)) e) <
        ε (φ n) at he
    change (0 : ℝ) ≤ domainZ G (w (φ n)) e at hz
    change
      d e ≤
        yseq (φ n) (G.source e) +
          yseq (φ n) (G.target e) + ε (φ n)
    dsimp only [incidencePotential] at he
    linarith
  · have hsumlim :
        Tendsto
          (fun n => (∑ v, yseq (φ n) v) - ε (φ n))
          atTop
          (𝓝 (∑ v, y v)) := by
      have hsum :
          Tendsto (fun n => ∑ v, yseq (φ n) v)
            atTop (𝓝 (∑ v, y v)) := by
        apply tendsto_finsetSum
        intro v _
        exact (tendsto_pi_nhds.mp hφlim) v
      have hεzero :
          Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := by
        exact
          tendsto_one_div_add_atTop_nhds_zero_nat.comp
            hφmono.tendsto_atTop
      simpa only [sub_zero] using hsum.sub hεzero
    apply le_of_tendsto' hsumlim
    intro n
    have hc := (abs_lt.mp (hcoord (φ n) (.inr ()))).1
    have ht := hw (φ n) (.inr (.inr ()))
    change
      -ε (φ n) <
        B -
          ((∑ v, domainY G (w (φ n)) v) +
            domainT G (w (φ n))) at hc
    change (0 : ℝ) ≤ domainT G (w (φ n)) at ht
    change (∑ v, yseq (φ n) v) - ε (φ n) ≤ B
    linarith

end CoveringAttainment
end SdpBounds
