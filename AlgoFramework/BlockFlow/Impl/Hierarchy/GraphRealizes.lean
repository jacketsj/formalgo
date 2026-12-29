import BlockFlow.Impl.Hierarchy.GraphDriverSource
import BlockFlow.Impl.Hierarchy.GraphPreambleExact

/-! # Install the hierarchy at every guarded refinement

The public setup bounds both split dimensions even when the
decision threshold is zero. The exact call consumes only its
adaptive sign requests and returns the ordered family words.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine
open Engine BlockFlow.Gen BlockFlow.Impl.Services BlockFlow.Approx.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver GraphPreambleWords
open BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input) (cfg : Config)

theorem prepare_source (b : P.Setup) (S : Nat) (q : PointData P.n P.redEdges P.redEdges)
    (xs : List Nat) (i : Nat) (h : ControlWords.Adequate (sourceControls P b S cfg)) :
    GraphPreambleWords.output (sourceInput (P.graphInput b) (Online.bound b.ell)
      (gameExponent (cfg.1+1)) b.ell S cfg.2.2 q.splitNum xs i) = prepared P b S q cfg xs i := by
  rw [GraphPreambleWords.output_source _ _ _ _ h,prepared,capacities_value]
  rfl

theorem realizes {raw : Node} (hn : Level.WordVisit.NodeLive raw) (ha : CompactReplay raw) :
    Refine.GraphCall.RealizesAt P (GraphMachine.output raw) cfg := by
  intro F hF hcap b hb S c q xs i hS hC hq
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  obtain ⟨hv,hm⟩ := source_dimensions P b F hF hcap hb
  have h := controls_adequate P b S cfg hv hm he hS hC
  have ho := request_ok P b S c q cfg xs i hv hm he hC hq
  have hf : fits (Refine.graphInput (Refine.sourceConfig P b S c q cfg xs i)) := ⟨ho.1,ho.2.1⟩
  rw [Refine.graph_project,GraphMachine.output,if_pos hf,
    request_source P b S c q cfg xs i he (globalCap_numerical hC),
    prepare_source P cfg b S q xs i h]
  exact driver_source P b S q cfg hn ha xs i h hq

end BlockFlow.Impl.Hierarchy.GraphMachine
