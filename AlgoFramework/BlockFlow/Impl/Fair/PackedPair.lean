import BlockFlow.Impl.Fair.HierarchyPair
import BlockFlow.Impl.Fair.PackedCounts

/-!
# Concrete fair answers for packed hierarchy requests

The actual compact graph and represented auxiliary cut rows
use the same public numerical schedule as the original
level. The original request supplies its star/routing proof;
supported packing transfers that proof, the capacity gap and
the bound on the capacity total to the compact graph.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.CutCoords BlockFlow.Approx BlockFlow.Approx.Level Finset

variable {n m k l L : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Exact concrete fair answer on a compact auxiliary request,
using the already built sparse row data and endpoint vectors. -/
-- Sketch: The retained edge embedding bounds total capacity.
-- The transported fixed guarantee gives the actual compact
-- row contract. Public counts apply to that smaller graph
-- and the concrete paired method supplies its fair reply.
theorem packedRequestPairM_correct (p : Params G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    {s : Prefix n} {req : Request n} (pack : IncidentPack G req.A k l)
    (hx : req.Valid G c s) (hγ : req.γ = p.γ)
    (htotal : ∑ e, req.capacity G c s e ≤ p.auxTotalBound)
    {α β : ℝ} (hs : Prefix.Valid G c α β s)
    (hquality : req.quality s α β ≤ auxQualityBound B r)
    {layers : CutLayers s.labels s.length} {out : List (Finset (Fin (k + 3)))}
    (rows : PackedCuts.Valid layers.cuts req.A pack.pack pack.localA s.length out)
    (hlevels : s.length ≤ levelCountBound B)
    (x : Euler.Input (k + 3) (l + (k + (k + k)))) (hgraph : storedGraph x = auxGraph pack.graph)
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (hL : out.length = L) (hd : d.Rep (storedGraph x) out hL) :
    ∃ S f, evalExact (hierarchyPairM x d B r (Request.packedCapacity (c := c) (s := s) pack)
      (Fin.natAdd k 1) (Fin.natAdd k 2) p.ε (req.quality s α β)) = some (S, f) ∧
      FairPair (auxGraph pack.graph) (Request.packedCapacity (c := c) (s := s) pack)
        (Fin.natAdd k 1) (Fin.natAdd k 2) (1 + p.ε) (cutSet S) f := by
  let cap := Request.packedCapacity (c := c) (s := s) pack
  let q := req.quality s α β
  have hk : k ≤ n := by
    simpa using Fintype.card_le_of_injective pack.representative pack.representative_injective
  have hrows := fairRows_le_bound B (hk.trans hn) hlevels rows.overlap rows.nonempty
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool, hL] at hrows
  have hrows' : 2 * (L + 1) ≤ fairRowsBound B := by simpa [Nat.mul_comm] using hrows
  have hc : ∀ e, 0 ≤ cap e := hx.packedNonneg pack
  have hgap (e : Fin (l + (k + (k + k)))) (he : 0 < cap e) :
      p.γ ≤ cap e := by rw [← hγ]; exact hx.packedGap pack e he
  have hcap : ∑ e, cap e ≤ p.auxTotalBound := (packedCapacity_total_le pack hx).trans htotal
  have hq : 1 ≤ q := hx.quality_ge_one hs
  have hfixed : Fair.Fixed (storedGraph x) cap out q := by
    rw [hgraph]
    exact hx.packedFixed pack p.pos hs rows
  have hcounts := publicCounts_valid_generic p B r hn hm hW hδ cap hcap q hq hquality
    L hrows'
  have hst : (Fin.natAdd k (1 : Fin 3)) ≠ Fin.natAdd k 2 := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  obtain ⟨S, f, he, hf⟩ :=
    pairFromCountsM_correct x d (publicCounts B r) hL hd hcounts hfixed hc hq hst
      p.ε_pos (p.ε_le.trans (by norm_num)) p.γ_pos hgap
  rw [hgraph] at hf
  exact ⟨S, f, he, hf⟩

variable {s : Prefix n} {A : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
-- Conversion identifies the original request with its shared level formula.
/-- The actual packed round request has the uniform numerical
schedule automatically from the original level envelopes. -/
-- Sketch: Round weights supply the capacity and gap bounds;
-- substitute their proved quality envelope into the generic
-- packed-request provider theorem.
theorem packedRoundPairM_correct (p : Params G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (pack : IncidentPack G A k l) (Ap Ar : Finset (Fin n))
    (hs : Prefix.Valid G c p.α p.β s)
    (hdiamond : Diamond G c s.top A (2 * p.depth * p.K))
    {layers : CutLayers s.labels s.length} {out : List (Finset (Fin (k + 3)))}
    (rows : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length out)
    (hlevels : s.length ≤ levelCountBound B)
    (x : Euler.Input (k + 3) (l + (k + (k + k)))) (hgraph : storedGraph x = auxGraph pack.graph)
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (hL : out.length = L) (hd : d.Rep (storedGraph x) out hL) :
    let req := roundQuery p s A Ap Ar
    let cap := Request.packedCapacity (c := c) (s := s) (x := req) pack
    let q := req.quality s p.α p.β
    ∃ S f, evalExact (hierarchyPairM x d B r cap (Fin.natAdd k 1) (Fin.natAdd k 2)
      (p.atPrefix s).ε q) = some (S, f) ∧
      FairPair (auxGraph pack.graph) cap (Fin.natAdd k 1) (Fin.natAdd k 2)
        (1 + (p.atPrefix s).ε) (cutSet S) f := by
  let p' := p.atPrefix s
  have hx := roundQuery_valid p s hs.pos_L A Ap Ar hdiamond
  have hquality := p'.roundQuality_le_bound B r hn hm hW hδ hlevels hs.one_le_α hs.one_le_β
    (p.alpha_le_bound B r hn hm hW hδ) (p.beta_le_bound B r hn hm hW hδ)
  exact packedRequestPairM_correct p' B r hn hm hW hδ
    (req := roundQuery p s A Ap Ar) (s := s) (α := p.α) (β := p.β) pack hx rfl
    (p'.roundCap_total_le A Ap Ar) hs hquality rows hlevels x hgraph d hL hd

set_option maxHeartbeats 1200000 in
-- Conversion identifies the repair query with the shared level formula.
/-- The final repair request uses the same concrete packed provider
and public structural schedule. -/
-- Sketch: Use the original repair setting's certified boundary
-- and degree estimates and its corresponding quality bound.
theorem packedRepairPairM_correct (p : Params G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    (pack : IncidentPack G A k l) (R : Finset (Fin n))
    (hs : Prefix.Valid G c p.α p.β s)
    (hdiamond : Diamond G c s.top A (2 * p.depth * p.K))
    (hr : CMGDeterministic ((p.atPrefix s).game A) R)
    {layers : CutLayers s.labels s.length} {out : List (Finset (Fin (k + 3)))}
    (rows : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length out)
    (hlevels : s.length ≤ levelCountBound B)
    (x : Euler.Input (k + 3) (l + (k + (k + k)))) (hgraph : storedGraph x = auxGraph pack.graph)
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (hL : out.length = L) (hd : d.Rep (storedGraph x) out hL) :
    let req := repairQuery p s A R
    let cap := Request.packedCapacity (c := c) (s := s) (x := req) pack
    let q := req.quality s p.α p.β
    ∃ S f, evalExact (hierarchyPairM x d B r cap (Fin.natAdd k 1) (Fin.natAdd k 2)
      (p.atPrefix s).ε q) = some (S, f) ∧
      FairPair (auxGraph pack.graph) cap (Fin.natAdd k 1) (Fin.natAdd k 2)
        (1 + (p.atPrefix s).ε) (cutSet S) f := by
  let p' := p.atPrefix s
  have hx := repairQuery_valid p s hs.pos_L A R hdiamond hr
  have hquality := p'.repairQuality_le_bound B r hn hm hW hδ hlevels hs.one_le_α hs.one_le_β
    (p.alpha_le_bound B r hn hm hW hδ) (p.beta_le_bound B r hn hm hW hδ)
  exact packedRequestPairM_correct p' B r hn hm hW hδ
    (req := repairQuery p s A R) (s := s) (α := p.α) (β := p.β) pack hx rfl
    (p'.repairCap_total_le A R) hs hquality rows hlevels x hgraph d hL hd

end BlockFlow.Impl.Fair
