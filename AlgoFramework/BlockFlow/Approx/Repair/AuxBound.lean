import BlockFlow.Approx.CMGUnionCert
import BlockFlow.Approx.Repair.Setting

/-!
# L10: paying for the extra sources of the final fair cut

LRW Lemma 5.5 requires a bound on both types of terminal capacity.
Use the accumulated game certificate to control the sources from edges
into R, even when both endpoints lie inside the tested cut. For this
estimate the sinks may lie anywhere in the parent A (D22).
-/

namespace BlockFlow.Approx.Repair

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

-- Sketch: Extend the routing to the full graph and sum over C. The boundary
-- pays for the net outflow and the degree bound pays for all local sinks.
theorem outer_cut_le (hc : ∀ e, 0 < c e) {A R : Finset (Fin n)} {P : Fin n → ℕ}
    {η K : ℝ} (hK : 0 ≤ K)
    (cert : CMGBoundaryCert G c A R (dW G c P A) η K) (C : Finset (Fin n)) :
    cutDemand (outer G c A R) (C ∩ A) ≤
      K * G.boundary c C + η * cutDemand (dW G c P A) (C ∩ A) := by
  obtain ⟨t, ht, hr⟩ := cert (A \ R) (Subset.refl _)
  have hcap : ∀ e, indCap G c A e ≤ c e := by
    intro e
    unfold indCap
    split
    · exact le_rfl
    · exact (hc e).le
  have hcut := (abs_le.mp (cutDemand_le_of_routable G c
    (cmg_routable_mono G _ hcap hK hr) C)).1
  have hsub : C ∩ A ⊆ C := inter_subset_left
  have ho : ∑ v ∈ C ∩ A, outer G c A R v = ∑ v ∈ C, outer G c A R v := by
    apply sum_subset hsub
    intro v hv hn
    have h : v ∉ A := fun ha => hn (mem_inter.mpr ⟨hv, ha⟩)
    simp [outer, h]
  have hd : ∑ v ∈ C ∩ A, dW G c P A v = ∑ v ∈ C, dW G c P A v := by
    apply sum_subset hsub
    intro v hv hn
    have h : v ∉ A := fun ha => hn (mem_inter.mpr ⟨hv, ha⟩)
    simp [dW, h]
  have htC : ∑ v ∈ C, t v ≤ η * ∑ v ∈ C, dW G c P A v := by
    rw [mul_sum]
    exact sum_le_sum (fun v _ => (ht v).2)
  change -_ ≤ ∑ v ∈ C, (t v - outer G c A R v) at hcut
  rw [sum_sub_distrib] at hcut
  unfold cutDemand
  rw [ho, hd]
  linarith only [hcut, htC]

/-- Assumption (⋆) of aux_quality for the final fair cut. Take the maximum
of this coefficient and one to satisfy the separate lower bound on β′. -/
-- Sketch: The two degree terms are bounded by 13φd. Apply outer_cut_le
-- to the remaining source term and diamond_cut_bounds to d and δ(C∩A).
theorem repair_star {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L) (hc : ∀ e, 0 < c e)
    {A R : Finset (Fin n)} {ε φ κ η K : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hφ : 0 ≤ φ) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hdia : Diamond G c (P (L - 1)) A κ)
    (cert : CMGBoundaryCert G c A R (dW G c (P (L - 1)) A) η K)
    (C : Finset (Fin n)) (hC : C ∈ cutFamily P L) :
    cutDemand (source G c (P (L - 1)) A R ε φ) (C ∩ A) +
      cutDemand (sink G c (P (L - 1)) A R φ) (C ∩ A) +
      ε * φ / 2 * G.boundary c (C ∩ A) ≤
        (K + (η + 13 * φ + ε * φ / 2) * (κ + 2)) * G.boundary c C := by
  let p := P (L - 1)
  let d := dW G c p A
  let D := C ∩ A
  have hst : cutDemand (source G c p A R ε φ) D + cutDemand (sink G c p A R φ) D ≤
      cutDemand (outer G c A R) D + 13 * φ * cutDemand d D := by
    unfold cutDemand
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hd : 0 ≤ d v := x4e_dW_nonneg G c hc p A v
    have hv := mul_nonneg hφ hd
    have hsc := mul_le_mul_of_nonneg_right hε1 hv
    unfold source sink
    dsimp only [d] at *
    split <;> linarith only [hsc, hv]
  obtain ⟨hd, hb⟩ := diamond_cut_bounds G c hL hc A hκ hdia C hC
  have hdeg := mul_le_mul_of_nonneg_left hd (show 0 ≤ η + 13 * φ by positivity)
  have hbd := mul_le_mul_of_nonneg_left hb (show 0 ≤ ε * φ / 2 by positivity)
  have ho := outer_cut_le G c hc hK cert C
  dsimp only [d, p, D] at hst
  linarith only [hst, ho, hdeg, hbd]

end BlockFlow.Approx.Repair
