import BlockFlow.MaxFlow.Bridge.WordControllerPrice
import BlockFlow.Impl.Hierarchy.GraphRateBounded

/-! # Charge the installed graph service on reached stages

The parent rate need only cover actual normalized inputs, grids
within the stage budget, and labels bounded by the public cap.
Each term in the graph price has one leading sparse size factor.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open Engine BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Approx.Level BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver BlockFlow.Impl.Services
open Input.Resource

variable (a : ℕ) (A : Input → ℕ)

def ParentPrice : Prop :=
  ∀ (P : Input) (S : ℕ), 0 < S → S ≤ 2^(240*ell P) →
    GraphMachine.PublicNodePricedBounded LocalNodeWords.region.plan
      (BlockFlow.Impl.Online.bound (ell P))
      (gameExponent (a+2+1)) (ell P) S (2^WordFlow.reserve P a) (A P)

noncomputable def graphBill (P : Input) :=
  (P.normalized.n+P.normalized.redEdges+1)*GraphMachine.rate (WordFlow.reserve P a) (A P)

theorem graphBill_linear (ha : Small A) : Linear (graphBill a A) :=
  (dimension.add (fixed 1)).mul (GraphMachine.rate_poly (reserve_small a) ha)

-- Sketch: Every setup has the same scale. Substituting that
-- equality exposes the public controls and the available cap.
set_option maxHeartbeats 1000000 in
theorem graph_cost (h : GraphMachine.CompactReplay LocalNodeWords.output)
    (hp : ParentPrice a A) (P : Input) (xs : List ℕ) (F : ℕ) (hF : F ≤ P.normalized.capSum)
    (b : P.normalized.Setup) (hb : Setup.Rep P.normalized F b)
    (S : ℕ) (hs : 0 < S) (hg : S ≤ 2^(240*b.ell)) (c : P.normalized.FiniteCursor)
    (q : PointData P.normalized.n P.normalized.redEdges P.normalized.redEdges)
    (i : ℕ) (hq : (splitGuardPlan q S b.ell).value = true) :
    graphRegion.plan.cost (Refine.graphInput
      (Refine.sourceConfig P.normalized b S c q (config P a) xs i)) ≤ graphBill a A P := by
  have hn : GraphMachine.PublicNodePricedBounded LocalNodeWords.region.plan
      (BlockFlow.Impl.Online.bound b.ell) (gameExponent (a+2+1)) b.ell S
      (2^WordFlow.reserve P a) (A P) := by
    rw [hb.bits] at hg ⊢
    exact hp P S hs hg
  have hw : globalCapBits (a+2) b.ell 240 ≤ WordFlow.reserve P a := by
    rw [hb.bits]
    exact le_rfl
  unfold graphRegion graphBill config
  exact GraphMachine.region_sparse_bounded P.normalized b S q xs LocalNodeWords.region
    LocalNodeWords.node_live h c i (a+2) 240 (WordFlow.reserve P a) (A P) hn
    F hF P.normalized_positive hb hg hw hq

end BlockFlow.MaxFlow.WordFlow.Installed
