import BlockFlow.Approx.Fair.Pair
import BlockFlow.Approx.AuxSparse
import BlockFlow.Approx.Level.Family
import BlockFlow.Approx.Level.Prefix

/-!
# L8: fair pairs from the lower-level hierarchy

LRW §5.1, Lemma 5.5 and Theorem 5.10 with D26. Use one enumeration
of the already constructed levels. Restrict that family to A and
use the fixed-capacity guarantee for every residual call.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- The varying data of a fair-cut request. The s and t edge
weights are specified on all vertices and used only inside A. -/
structure Request (n : ℕ) where
  A : Finset (Fin n)
  γ : ℝ
  source : Fin n → ℝ
  sink : Fin n → ℝ
  β' : ℝ

namespace Request

variable (s : Prefix n) (x : Request n)

/-- The requested auxiliary capacities. -/
noncomputable def capacity := auxCap G c s.top x.A x.γ x.source x.sink

/-- Quality furnished by the lower levels for this request. -/
noncomputable def quality (α β : ℝ) : ℝ :=
  1 + (1 + 2 * x.β' + 2 * x.γ) * (16 * s.length ^ 2 * α * β + 1) / x.γ

/-- Numerical and boundary hypotheses of Lemma 5.5, plus the
-- scale used to stop the residual algorithm at saturation. -/
structure Valid : Prop where
  gamma_pos : 0 < x.γ
  gamma_le : x.γ ≤ 1
  beta_le : 1 ≤ x.β'
  source_nonneg : ∀ v, 0 ≤ x.source v
  sink_nonneg : ∀ v, 0 ≤ x.sink v
  star : ∀ C ∈ cutFamily s.labels s.length,
    cutDemand x.source (C ∩ x.A) + cutDemand x.sink (C ∩ x.A) +
      x.γ * G.boundary c (C ∩ x.A) ≤ x.β' * G.boundary c C
  nonneg : ∀ e, 0 ≤ x.capacity G c s e
  gap : ∀ e, 0 < x.capacity G c s e → x.γ ≤ x.capacity G c s e

/-- All calls on the current prefix can share the input cut list. -/
noncomputable def answer (α β ε : ℝ) (layers : CutLayers s.labels s.length) :=
  Fair.fixedPair (auxGraph G) (x.capacity G c s) (auxCutList layers.cuts x.A)
    (Fin.natAdd n 1) (Fin.natAdd n 2) ε (x.quality s α β) x.γ

variable {G c s x} {α β ε : ℝ}

-- Sketch: The prefix supplies exactly the routing property on
-- the fixed auxiliary family, even when capacities vanish.
theorem Valid.fixed (h : x.Valid G c s) (hc : ∀ e, 0 < c e)
    (hs : Prefix.Valid G c α β s) (layers : CutLayers s.labels s.length) :
    Fair.Fixed (auxGraph G) (x.capacity G c s) (auxCutList layers.cuts x.A)
      (x.quality s α β) :=
  aux_list_routable G c hc hs layers.cuts layers.mem_cuts x.A
    h.gamma_pos h.gamma_le h.beta_le x.source x.sink h.source_nonneg h.sink_nonneg h.star

-- Sketch: Instantiate the residual result using the auxiliary
-- capacity gap and the two distinct terminal indices.
theorem Valid.fair (h : x.Valid G c s) (hc : ∀ e, 0 < c e)
    (hs : Prefix.Valid G c α β s) (layers : CutLayers s.labels s.length)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    let o := x.answer G c s α β ε layers
    FairPair (auxGraph G) (x.capacity G c s)
      (Fin.natAdd n 1) (Fin.natAdd n 2) (1 + ε) o.1 o.2 := by
  have hq : 1 ≤ x.quality s α β := by
    have ha : 0 < α := zero_lt_one.trans_le hs.one_le_α
    have hb : 0 < β := zero_lt_one.trans_le hs.one_le_β
    have hb' : 0 < x.β' := zero_lt_one.trans_le h.beta_le
    have hg := h.gamma_pos
    unfold quality
    exact le_add_of_nonneg_right (by positivity)
  have hst : (Fin.natAdd n (1 : Fin 3)) ≠ Fin.natAdd n 2 := by
    intro hh
    have heq := congrArg Fin.val hh
    simp at heq
  exact Fair.fixedPair_fair (h.fixed hc hs layers) h.nonneg hq hst he he1 h.gamma_pos h.gap

end Request
end BlockFlow.Approx.Level
