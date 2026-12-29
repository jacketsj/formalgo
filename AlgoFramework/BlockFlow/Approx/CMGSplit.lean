import BlockFlow.Approx.CMGDrop
import BlockFlow.Approx.CMGPartition

/-!
# The admissible projection partition used in a cut-matching round

LRW App. A.2, Lemma `RST-CMG`, with D18 sign projections. `rst_partition`
provides admissible left/right sets and a separator. Express their quantitative
properties using the projection of `fmMean`, the mean used by `round_drop`.
The left set may be a proper subset of the complement of the right set.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n : ℕ}

/-- A partition choice for one sign projection, with the properties proved by RST14. -/
structure CMGSplit (d : Fin n → ℝ) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (σ : Fin n → Bool) where
  left : Finset (Fin n)
  right : Finset (Fin n)
  η : ℝ
  left_sub : left ⊆ Ap
  right_sub : right ⊆ Ap
  disjoint : Disjoint left right
  separated :
    (∀ u ∈ left, ∀ v ∈ right, fmProj d F σ u ≤ η ∧ η ≤ fmProj d F σ v) ∨
    (∀ u ∈ left, ∀ v ∈ right, fmProj d F σ v ≤ η ∧ η ≤ fmProj d F σ u)
  half : cutDemand d Ap / 2 ≤ cutDemand d right
  deviation : ∀ u ∈ left, (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2 / 9 ≤
    (fmProj d F σ u - η) ^ 2
  energy : (∑ u ∈ Ap, d u * (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2) / 80 ≤
    ∑ u ∈ left, d u * (fmProj d F σ u - proj (fmMean d F Ap) σ) ^ 2

-- Sketch: Expand the projection. The d(u) denominator cancels in each weighted term;
-- exchange the vertex and coordinate sums, and move the total weight denominator outside.
theorem fmMean_proj (d : Fin n → ℝ) (hd : ∀ u, 0 < d u) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (σ : Fin n → Bool) :
    proj (fmMean d F Ap) σ = (∑ u ∈ Ap, d u * fmProj d F σ u) / ∑ u ∈ Ap, d u := by
  unfold fmProj proj fmMean
  have hterm (u : Fin n) :
      d u * (∑ v, F u v / d u * sgn (σ v)) = ∑ v, F u v * sgn (σ v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    field_simp [(hd u).ne']
  simp_rw [hterm]
  rw [Finset.sum_comm (s := Ap)]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  ring

-- Sketch: Apply `rst_partition` to the normalized row projections. The projected weighted
-- mean is the scalar weighted mean by `fmMean_proj`.
theorem cmg_split_exists (d : Fin n → ℝ) (hd : ∀ v, 0 < d v) (F : Fin n → Fin n → ℝ)
    (Ap : Finset (Fin n)) (hne : Ap.Nonempty) (σ : Fin n → Bool) :
    Nonempty (CMGSplit d F Ap σ) := by
  obtain ⟨L, R, η, hL, hR, hdj, hsep, hhalf, hdev, heng⟩ :=
    rst_partition Ap d (fmProj d F σ) (fun v _ => hd v) hne
  refine ⟨⟨L, R, η, hL, hR, hdj, hsep, hhalf, ?_, ?_⟩⟩
  · rw [fmMean_proj d hd]
    exact hdev
  · rw [fmMean_proj d hd]
    exact heng

end BlockFlow.Approx
