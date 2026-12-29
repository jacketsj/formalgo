import BlockFlow.Impl.Hierarchy.GraphRequestExact
import BlockFlow.Impl.Hierarchy.GraphPreambleSize
import BlockFlow.Impl.Hierarchy.ControlBounds
import BlockFlow.Impl.Finite.GlobalPowerCap
import BlockFlow.Impl.Finite.StageWords.Controller.RefineGuardsCorrect
import BlockFlow.Impl.Finite.OuterFamilyVolumeWidth

/-! Instantiate the physical preamble at the actual represented
split graph request. The checked point guard gives the grid
capacity interval. The public external cap covers both all its
scheduled powers and the label range of every hierarchy prefix. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library BlockFlow.Gen BlockFlow.Impl.Finite
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller
open BlockFlow.Approx.Level BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver
open BlockFlow.Impl.Services BlockFlow.MaxFlow.Input
open BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
variable (cfg : Config) (xs : List Nat) (i : Nat)

def sourceControls : ControlWords.Input :=
  (P.n+P.redEdges,P.redEdges+P.redEdges,Online.bound b.ell,gameExponent (cfg.1+1),b.ell,S,cfg.2.2)

theorem request_source (he : 1 ≤ b.ell)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    Refine.graphInput (Refine.sourceConfig P b S c q cfg xs i)=
      sourceInput (P.graphInput b) (Online.bound b.ell) (gameExponent (cfg.1+1))
        b.ell S cfg.2.2 q.splitNum xs i := by
  have hB := Refine.source_power P b S c q cfg xs i (35*b.ell)
    ((Nat.pow_le_pow_right (by decide : 0<2)
      (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).hierarchy).trans hC)
  unfold Refine.graphInput
  rw [show 35*Refine.ell (Refine.sourceConfig P b S c q cfg xs i)=35*b.ell by rfl,hB]
  change ((Online.bound b.ell,gameExponent (cfg.1+1),b.ell,S,cfg.2.2),
    Split.output (BuilderRows.sourceInput P b S c q),xs,i)=_
  rw [split_source]
  rfl

theorem controls_adequate (hn : P.n+P.redEdges ≤ Online.bound b.ell)
    (hm : P.redEdges+P.redEdges ≤ Online.bound b.ell) (he : 1 ≤ b.ell)
    (hS : S ≤ 2^(cfg.2.1*b.ell)) (hC : 2^(globalCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    ControlWords.Adequate (sourceControls P b S cfg) := by
  have hs := (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).hierarchy
  refine ⟨hn,hm,?_,globalCap_graph hS hC⟩
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show 25*b.ell ≤ outerCapBits cfg.1 b.ell cfg.2.1 by omega)).trans
    (globalCap_numerical hC)

/-- Source replay needs the accepted graph guard but no extra
quality premise about an eventual cut family. -/
theorem request_ok (hn : P.n+P.redEdges ≤ Online.bound b.ell)
    (hm : P.redEdges+P.redEdges ≤ Online.bound b.ell) (he : 1 ≤ b.ell)
    (hC : 2^(globalCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2)
    (hq : (splitGuardPlan q S b.ell).value=true) :
    preambleOK (Refine.graphInput (Refine.sourceConfig P b S c q cfg xs i)) := by
  rw [request_source P b S c q cfg xs i he (globalCap_numerical hC)]
  exact source_ok _ _ _ _ hn hm ((splitGuardPlan_value q S b.ell).mp hq).1
    ((Nat.pow_pos (by decide : 0<2)).trans_le hC)

theorem request_label (hn : P.n+P.redEdges ≤ Online.bound b.ell)
    (hm : P.redEdges+P.redEdges ≤ Online.bound b.ell) (he : 1 ≤ b.ell)
    (hS : S ≤ 2^(cfg.2.1*b.ell)) (hC : 2^(globalCapBits cfg.1 b.ell cfg.2.1) ≤ cfg.2.2) :
    2^(levelCountBound (Online.bound b.ell)+1) ≤ cfg.2.2 := by
  have h := ControlWords.label_cap (controls_adequate P b S cfg hn hm he hS hC)
  rw [show ControlWords.B (sourceControls P b S cfg) = Online.bound b.ell by rfl] at h
  exact h

end BlockFlow.Impl.Hierarchy.GraphPreambleWords
