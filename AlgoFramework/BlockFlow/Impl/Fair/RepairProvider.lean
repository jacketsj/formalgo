import BlockFlow.Impl.Fair.CMGProvider
import BlockFlow.Impl.Repair.Split

/-!
# Concrete compact repair provider

The repair uses the same represented graph and row table as a game
round. Its source-side boundary certificate determines the lifted query
validity, and the separately fixed repair quality determines accuracy.
-/

namespace BlockFlow.Impl.Fair
open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.CMGGame Finset

variable {n m k l L : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
variable {s : Prefix n} {A : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
-- The exact compact repair request uses the stored graph indices.
/-- The concrete fair callback satisfies the repair contract on every
admissible successful game result. -/
-- Sketch: Lift the deterministic CMG inequalities and boundary certificate.
-- Use the actual packed repair request and the compact capacity identity,
-- then materialize the returned fair cut and edge flow.
theorem hierarchyRepairCall_correct (p : Params G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hW : p.W ≤ (B : ℝ) + 1)
    (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) (pack : IncidentPack G A k l)
    (hs : Prefix.Valid G c p.α p.β s)
    (hdiamond : Diamond G c s.top A (2 * p.depth * p.K))
    {layers : CutLayers s.labels s.length} {out : List (Finset (Fin (k + 3)))}
    (rows : PackedCuts.Valid layers.cuts A pack.pack pack.localA s.length out)
    (hlevels : s.length ≤ levelCountBound B)
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (hgraph : storedGraph x = auxGraph pack.graph)
    (d : RowData (k + 3) (l + (k + (k + k))) L)
    (hL : out.length = L) (hd : d.Rep (storedGraph x) out hL) :
    BlockFlow.Impl.Repair.Correct (compactGame p s pack)
      (hierarchyFairCall x d B r (p.atPrefix s).ε
        ((p.atPrefix s).auxQuality s.length p.α p.β (p.atPrefix s).repairβ)) := by
  intro R hr _
  let C := compactGame p s pack
  let p' := p.atPrefix s
  let req := repairQuery p s A (pack.liftSet R)
  let cap := Request.packedCapacity (c := c) (s := s) (x := req) pack
  let q := p'.auxQuality s.length p.α p.β p'.repairβ
  have hR : CMGDeterministic (p'.game A) (pack.liftSet R) := IncidentPack.lift_deterministic (C := p'.game A) pack hr
  obtain ⟨S, f, he, hf⟩ :=
    packedRepairPairM_correct p B r hn hm hW hδ pack (pack.liftSet R) hs hdiamond
      hR rows hlevels x hgraph d hL hd
  change evalExact (hierarchyPairM x d B r cap (Fin.natAdd k 1)
    (Fin.natAdd k 2) p'.ε q) = some (S, f) at he
  change FairPair (auxGraph pack.graph) cap (Fin.natAdd k 1) (Fin.natAdd k 2)
    (1 + p'.ε) (cutSet S) f at hf
  have hcap : cap = BlockFlow.Impl.Repair.referenceCaps C R :=
    compactRepairCapacity p s pack R
  rw [hcap] at he hf
  let reply := (fairDataPlan S f).value
  have hrep := fairDataPlan_value S f
  refine ⟨reply, ?_, ?_⟩
  · change evalExact (hierarchyFairCall x d B r p'.ε q
      (BlockFlow.Impl.Repair.referenceCaps C R)) = some reply
    simp only [hierarchyFairCall, fairReplyM, evalExact_bind, he, evalExact_pure, reply]
  · refine ⟨fun e => p.pos (pack.edge e), hr.subset,
      p'.ε_pos, p'.ε_le.trans (by norm_num), p'.φ_pos, ?_⟩
    change FairPair (auxGraph pack.graph) (BlockFlow.Impl.Repair.referenceCaps C R)
      (Fin.natAdd k 1) (Fin.natAdd k 2) (1 + p'.ε) reply.cutSet reply.f
    rw [show reply.cutSet = cutSet S by
      unfold FairData.cutSet cutSet
      rw [show reply.cut = S from hrep.1],
      show reply.f = f from hrep.2]
    exact hf

end BlockFlow.Impl.Fair
