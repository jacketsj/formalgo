import BlockFlow.Impl.Fair.PackedPair
import BlockFlow.Impl.Fair.PackedPairWork
import BlockFlow.Impl.CMGGame.FairContract

/-!
# Concrete packed fair provider at the cut-matching boundary

The fair method consumes represented auxiliary endpoints,
sparse rows and the actual round capacities. Materialize its
corrected flow in the indexed reply record required by the
cut-matching decomposition. The original hierarchy validates
each packed round query and fixes its shared public quality.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Approx BlockFlow.Approx.Level BlockFlow.Impl.CMGGame Finset

variable {n m k l L : ℕ}

/-- Materialize the corrected edge flow in its actual reply table. -/
def fairDataPlan {V : Type} [Inhabited V] (S : Vector Bool (k + 3))
    (f : Fin (l + (k + (k + k))) → V) : Charged (FairData V k l) :=
  (vectorPlan (fun e => Charged.pay 1 (f e)) default).thenDo fun a =>
    Charged.pay 1 ⟨S, a⟩

/-- The stored reply's cut and numerical flow are exactly
those returned by the fair-pair method. -/
-- Sketch: Read the materialized vector and retain the cut mask.
theorem fairDataPlan_value {V : Type} [Inhabited V] (S : Vector Bool (k + 3))
    (f : Fin (l + (k + (k + k))) → V) :
    (fairDataPlan S f).value.cut = S ∧ (fairDataPlan S f).value.f = f := by
  refine ⟨rfl, ?_⟩
  funext e
  simp [fairDataPlan, FairData.f, vectorPlan_value, Method.readVector]

/-- The reply materialization pays one edge scan plus its record. -/
-- Sketch: A uniform one-read vector fill costs at most four per edge.
theorem fairDataPlan_cost {V : Type} [Inhabited V] (S : Vector Bool (k + 3))
    (f : Fin (l + (k + (k + k))) → V) :
    (fairDataPlan S f).cost ≤ 4 * (l + (k + (k + k))) + 1 := by
  have h := vectorPlan_cost_le (fun e => Charged.pay 1 (f e)) default
    (fee := 1) (fun _ => le_rfl)
  simp only [fairDataPlan, Charged.thenDo_cost, Charged.pay_cost]
  omega

/-- Convert any pair-producing method to the indexed reply contract. -/
def fairReplyM {V : Type} [Inhabited V]
    (a : Method (OpRet V) (Option (Vector Bool (k+3) × (Fin (l+(k+(k+k))) → V)))) :
    Method (OpRet V) (Option (FairData V k l)) := do
  let out ← a
  pure (match out with
  | none => none
  | some (S, f) => some (fairDataPlan S f).value)

/-- The reply conversion has no additional scalar requests. -/
theorem fairReplyM_within {V : Type} [Inhabited V]
    (a : Method (OpRet V) (Option (Vector Bool (k+3) × (Fin (l+(k+(k+k))) → V))))
    (hCost fee : ℕ) (h : a.Within (opFee hCost) fee) :
    (fairReplyM a).Within (opFee hCost) fee := by
  simpa only [fairReplyM, Nat.add_zero] using
    h.bind (m := 0) (fun out => Method.within_pure
      (match out with
        | none => none
        | some (S, f) => some (fairDataPlan S f).value) (opFee hCost))

/-- Actual fair callback for the compact game, closing over its
represented graph, fixed rows, numerical counts, ε and q. -/
def hierarchyFairCall {V : Type} [Inhabited V]
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L) (B r : ℕ) (ε q : V) :
    FairCall V k l := fun cap =>
  fairReplyM (hierarchyPairM x d B r cap (Fin.natAdd k 1) (Fin.natAdd k 2) ε q)

/-- Materialization adds no opaque scalar requests to the actual
compact fair callback. -/
-- Sketch: Apply the complete represented hierarchy pair's cost.
theorem hierarchyFairCall_within {V : Type} [Inhabited V]
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L) (B r : ℕ)
    (ε q : V) (cap : Fin (l + (k + (k + k))) → V) (hCost : ℕ) :
    (hierarchyFairCall x d B r ε q cap).Within (opFee hCost)
      (hierarchyPairFee B r (k + 3) (l + (k + (k + k))) L d.vertexSize d.edgeSize) :=
  fairReplyM_within _ hCost _ (hierarchyPairM_within x d B r cap
    (Fin.natAdd k 1) (Fin.natAdd k 2) ε q hCost)

variable {G : Digraph n m} {c : Fin m → ℝ} {s : Prefix n} {A : Finset (Fin n)}

set_option maxHeartbeats 1200000 in
-- The packed/original round capacity conversion expands the two indexing maps.
/-- The concrete compact fair callback meets the cut-matching
round contract at every admissible actual game request. -/
-- Sketch: Lift the active/right sets for the original star proof.
-- The packed request capacity identity matches the actual game
-- reference capacities, and the indexed reply represents the
-- concrete fair pair. The quality depends only on the fixed
-- round parameters, never on the varying active sets.
theorem hierarchyFairCall_correct (p : Params G c) (B r : ℕ)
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
    (hierarchyFairCall x d B r (p.atPrefix s).ε
      ((p.atPrefix s).auxQuality s.length p.α p.β (p.atPrefix s).roundβ)).Correct
      (compactGame p s pack) := by
  intro R Ar hr
  let C := compactGame p s pack
  let p' := p.atPrefix s
  let Ap := (p'.game A).active (pack.liftSet R)
  let req := compactRoundQuery p s pack R Ar
  let cap := Request.packedCapacity (c := c) (s := s) (x := req) pack
  let q := p'.auxQuality s.length p.α p.β p'.roundβ
  obtain ⟨S, f, he, hf⟩ :=
    packedRoundPairM_correct p B r hn hm hW hδ pack Ap (pack.liftSet Ar) hs hdiamond
      rows hlevels x hgraph d hL hd
  change evalExact (hierarchyPairM x d B r cap (Fin.natAdd k 1) (Fin.natAdd k 2) p'.ε q) =
    some (S, f) at he
  change FairPair (auxGraph pack.graph) cap (Fin.natAdd k 1) (Fin.natAdd k 2)
    (1 + p'.ε) (cutSet S) f at hf
  have hcap : cap = referenceCaps C R Ar := compactRoundCapacity p s pack R Ar
  rw [hcap] at he hf
  let reply := (fairDataPlan S f).value
  have hrep := fairDataPlan_value S f
  refine ⟨reply, ?_, ?_⟩
  · change evalExact (hierarchyFairCall x d B r p'.ε q (referenceCaps C R Ar)) = some reply
    simp only [hierarchyFairCall, fairReplyM, evalExact_bind, he, evalExact_pure, reply]
  · refine ⟨fun e => p.pos (pack.edge e),
      (C.active_subset (R := R)).trans sdiff_subset, hr, p'.ε_pos, p'.ε_le, p'.φ_pos, ?_⟩
    change FairPair (auxGraph pack.graph) (referenceCaps C R Ar)
      (Fin.natAdd k 1) (Fin.natAdd k 2) (1 + p'.ε) reply.cutSet reply.f
    rw [show reply.cutSet = cutSet S by
      unfold FairData.cutSet cutSet
      rw [show reply.cut = S from hrep.1],
      show reply.f = f from hrep.2]
    exact hf

end BlockFlow.Impl.Fair
