import BlockFlow.Impl.Hierarchy.GraphLinear

/-! # Per-refinement graph charge

Expose the region's metered cost in the exact units of the
numerical caller. The indexed tape is moved through the call
and the estimate holds even when it is exhausted.
-/
namespace BlockFlow.Impl.Hierarchy.GraphMachine

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Impl.Level
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Outer.StageWords
open BlockFlow.Impl.Finite.Outer.StageWords.Controller BlockFlow.MaxFlow.Input
open BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver GraphPreambleWords
open BlockFlow.Gen.BinaryRounding

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (q : PointData P.n P.redEdges P.redEdges) (xs : List Nat)
variable {raw : Node} (r : VerifiedRegion raw) (hn : WordVisit.NodeLive raw)

def coefficient (W K : Nat) := overhead W + W*K

theorem region_linear (ha : CompactReplay raw) (c : P.FiniteCursor) (i a g W K : Nat)
    (F : Nat) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e) (hb : Setup.Rep P F b)
    (hS : S ≤ 2^(g*b.ell)) (hW : globalCapBits a b.ell g ≤ W)
    (hq : (splitGuardPlan q S b.ell).value=true)
    (hp : LevelPrice P b S q (a,g,2^W) xs r hn ((P.n+P.redEdges+1)*K)) :
    (region r hn).plan.cost (Refine.graphInput (Refine.sourceConfig P b S c q (a,g,2^W) xs i)) ≤
      (P.n+P.redEdges+1)*coefficient W K := by
  obtain ⟨hv,hm⟩ := source_dimensions P b F hF hcap hb
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have h := controls_adequate P b S (a,g,2^W) hv hm he hS
    (Nat.pow_le_pow_right (by decide : 0 < 2) hW)
  have hN : P.n+P.redEdges ≤ 2^W := ControlWords.vertices_cap h
  refine (region_price P b S q xs r hn ha c i a g W _ F hF hcap hb hS hW hq hp).trans ?_
  refine (budget_linear P hW hN _).trans ?_
  unfold coefficient
  exact le_of_eq (by ring)

end BlockFlow.Impl.Hierarchy.GraphMachine
