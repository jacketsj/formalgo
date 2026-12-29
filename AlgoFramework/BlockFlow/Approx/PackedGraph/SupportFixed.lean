import BlockFlow.Approx.PackedGraph.SupportFair
import BlockFlow.Approx.Fair.Fixed

/-!
# Fixed-family routing under zero-edge packing

The routing witness supplied by the original approximator restricts to the
retained edges, preserving supported vertex demands. This is the exact
fixed-family contract used by the residual fair-pair algorithm.
-/

namespace BlockFlow.Gen.SupportPack

open BlockFlow.Approx BlockFlow.Gen.CutCoords Finset

variable {n m k l : ℕ} {G : Digraph n m} {H : Digraph k l}
variable {c : Fin m → ℝ} {d : Fin l → ℝ} (p : SupportPack G c H d)

-- Sketch: A bounded original flow vanishes on omitted edges and is
-- therefore the lift of its retained-edge restriction. The supported
-- inflows agree and all other compact inflows vanish.
theorem restrict_route {b : Fin k → ℝ} {q : ℝ}
    (hb : ∀ w, w ∉ p.localA → b w = 0) (h : Routable G c (p.expand b) q) :
    Routable H d b q := by
  obtain ⟨f, hf, hc⟩ := h
  let g := fun i => f (p.edge i)
  have hg : ∀ i, |g i| ≤ q * d i := by
    intro i
    rw [p.cap_eq]
    exact hc _
  have hl : p.liftFlow g = f := by
    funext e
    by_cases he : ∃ i, p.edge i = e
    · obtain ⟨i, rfl⟩ := he
      exact p.liftFlow_edge g i
    · rw [p.liftFlow_omitted g e he]
      have hz := hc e
      rw [p.edge_zero e he, mul_zero] at hz
      exact (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))).symm
  refine ⟨g, ?_, hg⟩
  intro w
  by_cases hw : w ∈ p.localA
  · obtain ⟨v, hv, rfl⟩ := p.covers w hw
    rw [← p.lift_inflow g v hv, hl, hf]
    simp [expand, hv]
  · rw [hb w hw]
    unfold Digraph.inflow
    apply sum_eq_zero
    intro i _
    by_cases hz : d i = 0
    · have hgz := hg i
      rw [hz, mul_zero] at hgz
      simp [abs_eq_zero.mp (le_antisymm hgz (abs_nonneg _))]
    · obtain ⟨ht, hh⟩ := p.local_support i hz
      have htn : H.tail i ≠ w := fun he => hw (he ▸ ht)
      have hhn : H.head i ≠ w := fun he => hw (he ▸ hh)
      simp [htn, hhn]

-- Sketch: Lift the local demand after singleton coverage establishes its
-- support. The corresponding original row constraints hold, including
-- empty supported images. Invoke the original fixed guarantee and
-- restrict its witness to retained edges.
theorem fixed {old : List (Finset (Fin n))} {q : ℝ}
    (h : Fair.Fixed G c old q) (new : List (Finset (Fin k)))
    (rows : ∀ S ∈ old, p.localSet S ∈ new ∨ p.localSet S = ∅)
    (cover : ∀ w, {w} ∈ new) : Fair.Fixed H d new q := by
  intro b hb hcut
  have h0 (w : Fin k) (hw : w ∉ p.localA) : b w = 0 := by
    have hh := hcut {w} (cover w)
    rw [p.boundary_singleton_outside w hw] at hh
    simp only [cutDemand, sum_singleton] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  apply p.restrict_route h0 (h _ (p.expand_zeroSum hb h0) ?_)
  intro S hS
  unfold cutDemand
  rw [p.sum_localSet b h0 S, ← p.boundary_localSet S]
  rcases rows S hS with hr | he
  · exact hcut _ hr
  · simp [he, Digraph.boundary, Digraph.Crosses]

end BlockFlow.Gen.SupportPack
