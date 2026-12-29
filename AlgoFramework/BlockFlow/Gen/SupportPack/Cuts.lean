import BlockFlow.Gen.SupportPack
import BlockFlow.Gen.CutCoords

/-!
# Cut-capacity transport under zero-edge packing

A local cut and its original full preimage have equal boundary
capacity. Changing original cut membership outside the support has
no effect, so every original cut's supported image has the same
boundary capacity. A singleton outside local support has zero
boundary, enforcing zero demand in any approximating family that
contains its singleton.
-/

namespace BlockFlow.Gen.SupportPack

open Finset BlockFlow.Gen.CutCoords

variable {n m k l : ℕ} {G : Digraph n m} {H : Digraph k l}
variable {c : Fin m → ℝ} {d : Fin l → ℝ} (p : SupportPack G c H d)

-- Sketch: The mapped endpoints of each retained edge have exactly the
-- cut-membership bits of its original preimage endpoints.
theorem crosses_preimage (S : Finset (Fin k)) (i : Fin l) :
    H.Crosses S i ↔ G.Crosses (p.preimage S) (p.edge i) := by
  simp [Digraph.Crosses, preimage, p.tail_eq, p.head_eq]

-- Sketch: Reindex boundary contributions by the retained-edge embedding;
-- each omitted edge has zero capacity.
theorem boundary_preimage (S : Finset (Fin k)) :
    H.boundary d S = G.boundary c (p.preimage S) := by
  let f := fun e => if G.Crosses (p.preimage S) e then c e else 0
  unfold Digraph.boundary
  calc
    _ = ∑ i, f (p.edge i) := by
      apply sum_congr rfl
      intro i _
      simp [f, p.crosses_preimage S i, p.cap_eq]
    _ = ∑ e ∈ p.retained, f e := p.sum_edges f
    _ = ∑ e, f e := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have hz := p.edge_zero e (fun h => he ((p.mem_retained e).mpr h))
      simp [f, hz]

-- Sketch: A nonzero original edge's endpoints are supported. Their
-- membership in a cut agrees with the preimage of its supported image.
theorem boundary_localSet (S : Finset (Fin n)) :
    H.boundary d (p.localSet S) = G.boundary c S := by
  rw [p.boundary_preimage]
  unfold Digraph.boundary
  apply sum_congr rfl
  intro e _
  by_cases hz : c e = 0
  · simp [hz]
  · obtain ⟨ht, hh⟩ := p.support e hz
    simp [Digraph.Crosses, preimage, p.localSet_mem S ht, p.localSet_mem S hh]

-- Sketch: Every nonzero local edge has both endpoints in local support,
-- so cannot cross the singleton of an exterior vertex.
theorem boundary_singleton_outside (w : Fin k) (hw : w ∉ p.localA) :
    H.boundary d {w} = 0 := by
  unfold Digraph.boundary
  apply sum_eq_zero
  intro i _
  by_cases hz : d i = 0
  · simp [hz]
  · obtain ⟨ht, hh⟩ := p.local_support i hz
    have ht' : H.tail i ≠ w := fun h => hw (h ▸ ht)
    have hh' : H.head i ≠ w := fun h => hw (h ▸ hh)
    simp [Digraph.Crosses, ht', hh']

-- Sketch: For a supported local demand the cut-sum transport on the whole
-- vertex set gives exactly the original zero-sum law.
theorem expand_zeroSum {b : Fin k → ℝ} (hb : ZeroSum b)
    (h0 : ∀ w, w ∉ p.localA → b w = 0) : ZeroSum (p.expand b) := by
  have he := p.sum_preimage b h0 univ
  have hU : p.preimage univ = univ := by ext v; simp [preimage]
  rw [hU] at he
  exact he.trans hb

-- Sketch: An original exterior singleton has no supported incident edge.
theorem boundary_original_singleton_outside (v : Fin n) (hv : v ∉ p.A) :
    G.boundary c {v} = 0 := by
  unfold Digraph.boundary
  apply sum_eq_zero
  intro e _
  by_cases hz : c e = 0
  · simp [hz]
  · obtain ⟨ht, hh⟩ := p.support e hz
    have ht' : G.tail e ≠ v := fun h => hv (h ▸ ht)
    have hh' : G.head e ≠ v := fun h => hv (h ▸ hh)
    simp [Digraph.Crosses, ht', hh']

end BlockFlow.Gen.SupportPack
