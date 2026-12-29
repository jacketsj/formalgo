import BlockFlow.Impl.Hierarchy.GraphPreambleSource
import BlockFlow.Impl.Hierarchy.GraphNode
import BlockFlow.Impl.Hierarchy.GraphProjection
import BlockFlow.Impl.Hierarchy.GraphMachine

/-! # Hierarchy replay at the numerical search boundary

The numerator and denominator guard is checked on precisely
the split vectors emitted by this call. Transfer its bounds
to all levels without assuming a successful search.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine
open Engine BlockFlow.Gen BlockFlow.Impl.Services BlockFlow.Approx.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver GraphPreambleWords
open BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (q : PointData P.n P.redEdges P.redEdges) (cfg : Config)

def capacities := DriverWords.scale b.ell (Method.readVector (P.weightsPlan q S).value)

theorem capacities_value :
    capacities P b S q = fun e => (2:ℚ)^(25*b.ell)*primalRat S (q.splitNum e) := by
  funext e
  simp [capacities,DriverWords.scale,Method.readVector,weightsPlan]

theorem caps_guarded (hq : (splitGuardPlan q S b.ell).value=true) :
    0 < S ∧ (∀ e, 0 ≤ capacities P b S q e) ∧
    ∀ e, GridBound S (2^(graphInputBits S b.ell)) (capacities P b S q e) := by
  obtain ⟨hs,hg⟩ := guardedGraph_grid q hq
  have hp := (splitGuardPlan_rational q S b.ell hq).2
  rw [rationalScalePlan_value] at hg
  rw [capacities_value]
  exact ⟨hs,fun e => zero_le_one.trans (hp e).1,
    fun e => (hg e).mono (dvd_refl _) (graphInputBits_bounds S b.ell).2⟩

def prepared (xs : List Nat) (i : Nat) :=
  DriverWords.input (P.graphInput b) (capacities P b S q) (Online.bound b.ell)
    (ControlWords.sourceControl (sourceControls P b S cfg)) xs cfg.2.2 i

theorem driver_source {raw : Node} (hn : Level.WordVisit.NodeLive raw) (ha : CompactReplay raw)
    (xs : List Nat) (i : Nat)
    (h : ControlWords.Adequate (sourceControls P b S cfg))
    (hq : (splitGuardPlan q S b.ell).value=true) :
    DriverWords.output (Level.WordController.output raw) (prepared P b S q cfg xs i) =
      DriverWords.graphReplay (P.graphInput b) (Method.readVector (P.weightsPlan q S).value)
        b.ell cfg.1 xs i := by
  obtain ⟨hs,hp,hg⟩ := caps_guarded P b S q hq
  exact DriverWords.graph_exact _ _ _ _ _ _ i ⟨h.vertices,h.edges⟩
    (DriverWords.keeps_level hn) (ha.agrees _ _ h hn hs hp hg) (ControlWords.vertices_cap h)

end BlockFlow.Impl.Hierarchy.GraphMachine
