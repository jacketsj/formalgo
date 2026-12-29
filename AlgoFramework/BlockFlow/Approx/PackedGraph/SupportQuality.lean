import BlockFlow.Gen.SupportPack.Cuts
import BlockFlow.Gen.CutOverlap

/-!
# Transfer of a sparse cut approximator through zero-edge packing

Every supported image of an original cut row is represented in the
local family, except empty images. Local singleton coverage forces
demands on exterior unsupported vertices to vanish. The original
quality inequality then transfers to arbitrary local cuts by full
preimage, retaining the same approximation factor.
-/

namespace BlockFlow.Gen.SupportPack

open BlockFlow.Gen.CutCoords Finset

variable {n m k l : ℕ} {G : Digraph n m} {H : Digraph k l}
variable {c : Fin m → ℝ} {d : Fin l → ℝ} (p : SupportPack G c H d)

/-- Transfer a sparse quality guarantee to the packed graph. -/
theorem sparseGuarantee {old : List (Finset (Fin n))} {q : ℝ} {L : ℕ}
    (h : SparseGuarantee G c old q L) (new : List (Finset (Fin k))) (K : ℕ)
    (rows : ∀ S ∈ old, p.localSet S ∈ new ∨ p.localSet S = ∅)
    (cover : ∀ w, {w} ∈ new) (overlap : Overlap new K)
    (hne : ∀ S ∈ new, S.Nonempty) : SparseGuarantee H d new q K where
  cover := cover
  overlap := overlap
  nonempty := hne
  quality := by
    intro b hb hcut S
    have h0 (w : Fin k) (hw : w ∉ p.localA) : b w = 0 := by
      have hh := hcut {w} (cover w)
      rw [p.boundary_singleton_outside w hw] at hh
      simp only [cutDemand, sum_singleton] at hh
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    have hold (U : Finset (Fin n)) (hU : U ∈ old) :
        |cutDemand (p.expand b) U| ≤ G.boundary c U := by
      unfold cutDemand
      rw [p.sum_localSet b h0 U, ← p.boundary_localSet U]
      rcases rows U hU with hr | he
      · exact hcut _ hr
      · simp [he, Digraph.boundary, Digraph.Crosses]
    have hquality := h.quality (p.expand b) (p.expand_zeroSum hb h0) hold (p.preimage S)
    rw [← p.boundary_preimage S] at hquality
    unfold cutDemand at hquality ⊢
    rw [p.sum_preimage b h0 S] at hquality
    exact hquality

end BlockFlow.Gen.SupportPack
