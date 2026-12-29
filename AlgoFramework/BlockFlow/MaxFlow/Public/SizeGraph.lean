import BlockFlow.MaxFlow.Public.SizeResource

/-! # Graph price at an enlarged public reserve

The same hierarchy replay works at any reserve at least as large
as the graph-dependent precision requirement. Only its polynomial
word allowance changes.
-/
namespace BlockFlow.MaxFlow.Public.Size

open Engine BlockFlow.Gen BlockFlow.Impl.CMGGame BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Approx.Level BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver BlockFlow.Impl.Services
open WordFlow.Installed

def config (a W : ℕ) : Config := (a+2, 240, 2^W)

def ParentPrice (a : ℕ) (W A : Input → ℕ) : Prop :=
  ∀ (P : Input) (S : ℕ), 0 < S → S ≤ 2^(240*Input.Resource.ell P) →
    GraphMachine.PublicNodePricedBounded LocalNodeWords.region.plan
      (BlockFlow.Impl.Online.bound (Input.Resource.ell P))
      (gameExponent (a+2+1)) (Input.Resource.ell P) S (2^W P) (A P)

-- Sketch: The uniform degree-five local node bound is available at
-- all wider caps. The graph width requirement remains below W.
theorem parent_prices (a : ℕ) {W : Input → ℕ} (hW : Small W)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P) :
    ∃ A : Input → ℕ, Small A ∧ ParentPrice a W A := by
  obtain ⟨K, j, hk⟩ := WordFlow.Installed.rate
  refine ⟨_, (constant K).mul ((hW.add (constant 1)).pow j), ?_⟩
  intro P S _ hg
  exact hk _ _ _ _ _ ((graphOperandBits_global (a := a+2) hg).trans (hres P))

noncomputable def graphBill (W A : Input → ℕ) (P : Input) :=
  (P.normalized.n + P.normalized.redEdges + 1) * GraphMachine.rate (W P) (A P)

-- Sketch: The hierarchy coefficient is jointly polynomial in the
-- word width and local-node allowance and has one sparse factor.
theorem graph_work {W A : Input → ℕ} (hW : Small W) (hA : Small A) : Linear (graphBill W A) :=
  ((liftLinear Input.Resource.dimension).add (fixed 1)).mul (GraphMachine.rate_poly hW hA)

-- Sketch: On a passing split guard, use the uniform node bound at
-- the actual threshold's public scale, which equals the root scale.
theorem graph_cost (a : ℕ) {W A : Input → ℕ} (hp : ParentPrice a W A)
    (hres : ∀ P, WordFlow.reserve P a ≤ W P)
    (P : Input) (xs : List ℕ) (F : ℕ) (hF : F ≤ P.normalized.capSum)
    (b : P.normalized.Setup) (hb : Setup.Rep P.normalized F b)
    (S : ℕ) (hs : 0 < S) (hg : S ≤ 2^(240*b.ell)) (c : P.normalized.FiniteCursor)
    (q : PointData P.normalized.n P.normalized.redEdges P.normalized.redEdges)
    (i : ℕ) (hq : (splitGuardPlan q S b.ell).value = true) :
    graphRegion.plan.cost (Refine.graphInput
      (Refine.sourceConfig P.normalized b S c q (Size.config a (W P)) xs i)) ≤ graphBill W A P := by
  have hn : GraphMachine.PublicNodePricedBounded LocalNodeWords.region.plan
      (BlockFlow.Impl.Online.bound b.ell) (gameExponent (a+2+1)) b.ell S
      (2^W P) (A P) := by
    rw [hb.bits] at hg ⊢
    exact hp P S hs hg
  have hw : globalCapBits (a+2) b.ell 240 ≤ W P := by
    rw [hb.bits]
    exact hres P
  unfold graphRegion graphBill Size.config
  exact GraphMachine.region_sparse_bounded P.normalized b S q xs LocalNodeWords.region
    LocalNodeWords.node_live LocalNodeWords.concrete_replay c i (a+2) 240 (W P) (A P) hn
    F hF P.normalized_positive hb hg hw hq

end BlockFlow.MaxFlow.Public.Size
