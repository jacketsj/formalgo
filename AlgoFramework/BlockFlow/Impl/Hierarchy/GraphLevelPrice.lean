import BlockFlow.Impl.Hierarchy.GraphLinear
import BlockFlow.Impl.Hierarchy.DriverLevelPrice

/-! Install the represented compact node price into the actual
hierarchy level region. Every prefix stays inside the public
overlap and depth envelopes, while its number of rows is bounded
by its membership count. The same width polynomial therefore
pays every realized level independently of the retained tape. -/
namespace BlockFlow.Impl.Hierarchy.GraphMachine

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Services
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open GraphPreambleWords BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.Driver
open BlockFlow.Impl.CMGGame

/-- The compact node price at fixed public graph scalars, for
every represented local source parent of every bounded prefix. -/
def PublicNodePriced {raw : Node} (p : Algorithm raw) (B r ell S C A : Nat) : Prop :=
  ∀ {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}
    (x : Level.Input ℚ G cuts L),
    x.inc=Incidence.make G → n≤B → m≤B → L≤levelCountBound B →
    0<S → S≤2^(graphInputBits S ell) →
    (∀ e, 0≤x.capacity e) →
    (∀ e, GridBound S (2^(graphInputBits S ell)) (x.capacity e)) →
    WordController.NodePriced p x
      (DriverWords.refresh (ControlWords.sourceControl (n,m,B,r,ell,S,C)) L) A

private theorem tuple_cap (D T H F C : Nat) (v : ConstantsWords.Output)
    (p : Nat × Nat × Nat × Nat × Nat) (h : 2^H≤C) :
    2^LocalSetupWords.depth ((D,T,H,F,C,v,p) : DriverWords.Control)≤
      LocalSetupWords.cap ((D,T,H,F,C,v,p) : DriverWords.Control) := h

private theorem source_cap {x : ControlWords.Input} (h : ControlWords.Adequate x) :
    2^LocalSetupWords.depth (ControlWords.sourceControl x)≤
      LocalSetupWords.cap (ControlWords.sourceControl x) := by
  unfold ControlWords.sourceControl
  dsimp only
  apply tuple_cap
  exact ControlWords.depth_cap h

/-- Uniform level price from the compact source replay and node
fee at the fixed public graph scalars. -/
theorem priced_levels {n m B risk ell S W A : Nat} (G : Digraph n m) (a : Fin m → ℚ)
    (xs : List Nat) {raw : Node} (r : VerifiedRegion raw) (hn : WordVisit.NodeLive raw)
    (ha : CompactReplay raw) (hp : PublicNodePriced r.plan B risk ell S (2^W) A)
    (h : ControlWords.Adequate (n,m,B,risk,ell,S,2^W))
    (hM : m≤2*n) (hL : levelCountBound B≤W) (hH : depthBound B risk≤W)
    (hs : 0<S) (hpos : ∀ e,0≤a e) (hgrid : ∀ e, GridBound S (2^(graphInputBits S ell)) (a e)) :
    DriverWords.Priced G a B (ControlWords.sourceControl (n,m,B,risk,ell,S,2^W)) xs
      (WordController.region r hn).plan (2^W) ((n+1)*WordController.linearCoefficient W A) := by
  let ctrl := ControlWords.sourceControl (n,m,B,risk,ell,S,2^W)
  have hd : LocalSetupWords.depth ctrl≤W :=
    (BlockFlow.Impl.Level.publicCounts_le B risk n m h.vertices h.edges).2.trans hH
  have hsteps := hierarchyStepsPlan_le B n m h.vertices h.edges
  have hprefix (t : PrefixData n) (hlen : t.length≤(hierarchyStepsPlan n m B).value) :
      t.length≤levelCountBound B := by unfold levelCountBound; omega
  refine DriverWords.priced_of_nodes G a B risk ctrl xs r hn ?_ ?_
    h.vertices h.edges (ControlWords.vertices_cap h) hM hL hd (source_cap h)
  · intro t ht hlen
    exact ha ((refinementDataPlan t).value.input (Incidence.make G) a)
      B risk ell S (2^W) rfl h.vertices h.edges (hprefix t hlen) hs (graphInputBits_bounds S ell).1 hpos hgrid
  · intro t ht hlen
    exact hp ((refinementDataPlan t).value.input (Incidence.make G) a)
      rfl h.vertices h.edges (hprefix t hlen) hs (graphInputBits_bounds S ell).1 hpos hgrid

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (q : PointData P.n P.redEdges P.redEdges) (xs : List Nat)
variable {raw : Node} (r : VerifiedRegion raw) (hn : WordVisit.NodeLive raw)

theorem level_price (ha : CompactReplay raw) (a g W A : Nat)
    (hp : PublicNodePriced r.plan (Online.bound b.ell) (gameExponent (a+1)) b.ell S (2^W) A)
    (F : Nat) (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e) (hb : Setup.Rep P F b)
    (hS : S≤2^(g*b.ell)) (hW : globalCapBits a b.ell g≤W)
    (hq : (splitGuardPlan q S b.ell).value=true) :
    LevelPrice P b S q (a,g,2^W) xs r hn
      ((P.n+P.redEdges+1)*WordController.linearCoefficient W A) := by
  let cfg : Config := (a,g,2^W)
  have he : 1≤b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  obtain ⟨hN,hM⟩ := source_dimensions P b F hF hcap hb
  have hC : 2^(globalCapBits a b.ell g)≤2^W := Nat.pow_le_pow_right (by decide : 0<2) hW
  have h := controls_adequate P b S cfg hN hM he hS hC
  obtain ⟨hs,hpos,hgrid⟩ := caps_guarded P b S q hq
  have hWwidth := stage_width hW
  have hWL := (public_width hWwidth).2.1
  have hWH := (ControlWords.depth_bits_le (Online.bound b.ell) (gameExponent (a+1))
    (graphStageBits b.ell g)).trans hWwidth
  have hMfit : P.redEdges+P.redEdges≤2*(P.n+P.redEdges) := by omega
  exact priced_levels (P.graphInput b) (capacities P b S q) xs r hn ha hp h hMfit hWL hWH hs hpos hgrid

end BlockFlow.Impl.Hierarchy.GraphMachine
