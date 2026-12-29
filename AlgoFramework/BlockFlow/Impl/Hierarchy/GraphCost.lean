import BlockFlow.Impl.Hierarchy.GraphRealizes
import BlockFlow.Impl.Hierarchy.DriverCost
import BlockFlow.Impl.Hierarchy.GraphPreamblePublicCost

/-! # Internal word cost of a graph refinement

The tape remains resident throughout. The only unpriced
operation is a level on a represented prefix. A uniform bound
on that operation is charged for each public hierarchy step.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine
open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.Services BlockFlow.Approx.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver GraphPreambleWords
open BlockFlow.Impl.Level BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List Nat)
variable {raw : Node} (r : VerifiedRegion raw) (hn : WordVisit.NodeLive raw)

def LevelPrice (fee : Nat) : Prop :=
  DriverWords.Priced (P.graphInput b) (capacities P b S q) (Online.bound b.ell)
    (ControlWords.sourceControl (sourceControls P b S cfg)) xs
    (WordController.region r hn).plan cfg.2.2 fee

def driverBudget (P : BlockFlow.MaxFlow.Input) (ell C fee : Nat) :=
  DriverWords.budget (P.n+P.redEdges) C (levelCountBound (Online.bound ell)) fee

theorem driver_price (ha : CompactReplay raw) (i fee : Nat)
    (h : ControlWords.Adequate (sourceControls P b S cfg))
    (hq : (splitGuardPlan q S b.ell).value=true)
    (hp : LevelPrice P b S q cfg xs r hn fee) :
    DriverWords.charge (WordController.region r hn).plan (prepared P b S q cfg xs i) ≤
      driverBudget P b.ell cfg.2.2 fee := by
  obtain ⟨hs,hpos,hg⟩ := caps_guarded P b S q hq
  have hk := hierarchyStepsPlan_le (Online.bound b.ell) (P.n+P.redEdges)
    (P.redEdges+P.redEdges) h.vertices h.edges
  have hj : (hierarchyStepsPlan (P.n+P.redEdges) (P.redEdges+P.redEdges)
      (Online.bound b.ell)).value+1 ≤ levelCountBound (Online.bound b.ell) := by
    unfold levelCountBound
    omega
  exact DriverWords.charge_le _ _ _ _ _ xs _ (DriverWords.keeps_level hn)
    (ha.agrees _ _ h hn hs hpos hg) hp hj (ControlWords.vertices_cap h) i

def budget (P : BlockFlow.MaxFlow.Input) (ell a g W fee : Nat) :=
  1 + (publicWorkBound P ell a g W + driverBudget P ell (2^W) fee)

-- Sketch: The dimension branch succeeds on every split
-- request made by the numerical controller. Charge its
-- preamble and the adaptive loop separately at that input.
theorem region_price (ha : CompactReplay raw) (c : P.FiniteCursor) (i a g W fee : Nat)
    (F : Nat) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) (hb : Setup.Rep P F b)
    (hS : S ≤ 2^(g*b.ell)) (hW : globalCapBits a b.ell g ≤ W)
    (hq : (splitGuardPlan q S b.ell).value=true)
    (hp : LevelPrice P b S q (a,g,2^W) xs r hn fee) :
    (region r hn).plan.cost (Refine.graphInput (Refine.sourceConfig P b S c q (a,g,2^W) xs i)) ≤
      budget P b.ell a g W fee := by
  let cfg : Config := (a,g,2^W)
  have hC : 2^(globalCapBits a b.ell g) ≤ 2^W := Nat.pow_le_pow_right (by decide) hW
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  obtain ⟨hv,hm⟩ := source_dimensions P b F hF hcap hb
  have h := controls_adequate P b S cfg hv hm he hS hC
  have ho := request_ok P b S c q cfg xs i hv hm he hC hq
  have hf : fits (Refine.graphInput (Refine.sourceConfig P b S c q cfg xs i)) := ⟨ho.1,ho.2.1⟩
  rw [price,charge,if_pos hf,request_source P b S c q cfg xs i he (globalCap_numerical hC),
    prepare_source P cfg b S q xs i h]
  exact Nat.add_le_add le_rfl (Nat.add_le_add
    (source_public_work P b S q a g W xs i hv hm he hS hW hq)
    (driver_price P b S q cfg xs r hn ha i fee h hq hp))

end BlockFlow.Impl.Hierarchy.GraphMachine
