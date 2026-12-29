import BlockFlow.Approx.PackedGraph.AuxQuality
import BlockFlow.Approx.PackedGraph.SupportFixed
import BlockFlow.Approx.Level.Request

/-!
# Compact auxiliary requests from a valid hierarchy prefix

A request is still justified on the original graph, where the Diamond
and star bounds hold. The packed query uses only that request's numeric
quality and scale, its local auxiliary graph, and its already prepared
local rows. No hierarchy assumption on the collapsed exterior is needed.
-/

namespace BlockFlow.Approx.Level.Request

open BlockFlow.Gen Finset

variable {n m k l : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {s : Prefix n} {x : Request n} (p : IncidentPack G x.A k l)

/-- Compact capacities of the original request. -/
noncomputable def packedCapacity :=
  p.packedAuxCap c s.top x.γ x.source x.sink

variable {α β : ℝ} {layers : CutLayers s.labels s.length}
variable {out : List (Finset (Fin (k + 3)))}

-- Sketch: The row-image condition and singleton coverage transmit the
-- full routing-witness guarantee, with the same numeric quality.
theorem Valid.packedFixed (h : x.Valid G c s) (hc : ∀ e, 0 < c e)
    (hs : Prefix.Valid G c α β s)
    (rows : PackedCuts.Valid layers.cuts x.A p.pack p.localA s.length out) :
    Fair.Fixed (auxGraph p.graph) (packedCapacity (c := c) (s := s) p) out (x.quality s α β) :=
  (p.auxPack c s.top x.γ x.source x.sink).fixed (h.fixed hc hs layers) out
    (p.auxRows_transfer c s.top x.γ x.source x.sink layers.cuts s.length out rows) rows.cover

-- Sketch: Retained capacities are inherited from original edges.
theorem Valid.packedNonneg (h : x.Valid G c s) (i : Fin (l + (k + (k + k)))) :
    0 ≤ packedCapacity (c := c) (s := s) p i := by
  unfold packedCapacity
  rw [p.packedAuxCap_eq]
  exact h.nonneg _

-- Sketch: A positive retained capacity meets the original minimum scale.
theorem Valid.packedGap (h : x.Valid G c s) (i : Fin (l + (k + (k + k))))
    (hi : 0 < packedCapacity (c := c) (s := s) p i) :
    x.γ ≤ packedCapacity (c := c) (s := s) p i := by
  unfold packedCapacity at hi ⊢
  rw [p.packedAuxCap_eq] at hi ⊢
  exact h.gap _ hi

-- Sketch: The quality expression has a nonnegative additive term since
-- its scale is positive and both prefix congestion bounds are at least one.
theorem Valid.quality_ge_one (h : x.Valid G c s)
    (hs : Prefix.Valid G c α β s) : 1 ≤ x.quality s α β := by
  have ha := zero_lt_one.trans_le hs.one_le_α
  have hb := zero_lt_one.trans_le hs.one_le_β
  have hg := h.gamma_pos
  have hb' := zero_lt_one.trans_le h.beta_le
  unfold quality
  exact le_add_of_nonneg_right (by positivity)

/-- The compact fair-pair algorithm consumes only its own graph and rows. -/
noncomputable def packedAnswer (α β ε : ℝ) (out : List (Finset (Fin (k + 3)))) :=
  Fair.fixedPair (auxGraph p.graph) (packedCapacity (c := c) (s := s) p) out
    (Fin.natAdd k 1) (Fin.natAdd k 2) ε (x.quality s α β) x.γ

-- Sketch: Apply the fixed-family fair theorem to the transported routing
-- guarantee and inherited capacity scale.
theorem Valid.packedFair (h : x.Valid G c s) (hc : ∀ e, 0 < c e)
    (hs : Prefix.Valid G c α β s)
    (rows : PackedCuts.Valid layers.cuts x.A p.pack p.localA s.length out)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    let o := packedAnswer (c := c) (s := s) p α β ε out
    FairPair (auxGraph p.graph) (packedCapacity (c := c) (s := s) p)
      (Fin.natAdd k 1) (Fin.natAdd k 2) (1 + ε) o.1 o.2 := by
  have hst : (Fin.natAdd k (1 : Fin 3)) ≠ Fin.natAdd k 2 := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
  exact Fair.fixedPair_fair (h.packedFixed p hc hs rows) (h.packedNonneg p)
    (h.quality_ge_one hs) hst he he1 h.gamma_pos (h.packedGap p)

end BlockFlow.Approx.Level.Request
