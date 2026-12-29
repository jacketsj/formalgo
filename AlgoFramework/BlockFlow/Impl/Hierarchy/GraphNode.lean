import BlockFlow.Impl.Hierarchy.ControlReplay
import BlockFlow.Impl.Hierarchy.Work
import BlockFlow.Impl.Services.RationalGraphGridInput

/-! # From a compact parent proof to all hierarchy prefixes

Only the geometry of the current prefix, its overlap and the
input capacity grid enter the local replay hypothesis. No
random success event or quality assertion is required.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine

open Engine BlockFlow.Gen BlockFlow.Gen.IncidentPack BlockFlow.Approx.Level
open BlockFlow.Impl.Level BlockFlow.Impl.Services BlockFlow.Gen.BinaryRounding

abbrev Node := WordVisit.NodeInput → WordVisit.NodeOutput

def CompactReplay (raw : Node) : Prop :=
  ∀ {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}
    (x : Level.Input ℚ G cuts L) (B r ell S C : Nat),
    x.inc = Incidence.make G → n ≤ B → m ≤ B → L ≤ levelCountBound B →
    0 < S → S ≤ 2^(graphInputBits S ell) →
    (∀ e, 0 ≤ x.capacity e) →
    (∀ e, GridBound S (2^(graphInputBits S ell)) (x.capacity e)) →
    WordController.NodeReplay raw (WordController.roundedNode n m L B r DriverWords.floorRat)
      x (DriverWords.refresh (ControlWords.sourceControl (n,m,B,r,ell,S,C)) L)

-- Sketch: Each prefix represents an indexed cut cover.
-- Its length is bounded by the public number of hierarchy
-- steps. The level reads the original capacities unchanged.
theorem CompactReplay.agrees {raw : Node} (ha : CompactReplay raw)
    {n m B r ell S C : Nat} (G : Digraph n m) (a : Fin m → ℚ)
    (h : ControlWords.Adequate (n,m,B,r,ell,S,C))
    (hn : WordVisit.NodeLive raw) (hs : 0 < S)
    (hp : ∀ e, 0 ≤ a e) (hg : ∀ e, GridBound S (2^(graphInputBits S ell)) (a e)) :
    DriverWords.Agrees G a B r (ControlWords.sourceControl (n,m,B,r,ell,S,C))
      (WordController.output raw) C := by
  refine ControlWords.agrees h G a hn ?_
  intro s _ hlen
  have hsteps := hierarchyStepsPlan_le B n m h.vertices h.edges
  have hl : s.length ≤ levelCountBound B := by
    unfold levelCountBound
    change s.length ≤ (hierarchyStepsPlan n m B).value at hlen
    omega
  exact ha ((refinementDataPlan s).value.input (Incidence.make G) a)
    B r ell S C rfl h.vertices h.edges hl hs (graphInputBits_bounds S ell).1 hp hg

end BlockFlow.Impl.Hierarchy.GraphMachine
