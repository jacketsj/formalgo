import BlockFlow.Impl.Hierarchy.GraphPreambleCost
import BlockFlow.Impl.Hierarchy.GraphRequestExact
import BlockFlow.Impl.Finite.GlobalPowerCap

/-! Specialize the sparse preamble charge to the public graph
envelope on each accepted common-grid split request. This uses
only the two graph dimension bounds, the checked numerator
interval and the supplied global magnitude cap. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library BlockFlow.Gen BlockFlow.Impl.Finite
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Services
open BlockFlow.Impl.Sampling BlockFlow.Approx.Level BlockFlow.Impl.Level
open BlockFlow.Ipm.Driver BlockFlow.MaxFlow.Input

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : Nat)
variable (q : PointData P.n P.redEdges P.redEdges)

def publicWorkBound (P : BlockFlow.MaxFlow.Input) (ell a g W : Nat) : Nat :=
  let B := Online.bound ell
  let r := gameExponent (a+1)
  let w := graphStageBits ell g
  14*W+2*w+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+671+
    520*((P.n+P.redEdges)+(P.redEdges+P.redEdges)+1)*(w+1)

theorem source_public_work (a g W : Nat) (xs : List Nat) (i : Nat)
    (hn : P.n+P.redEdges ≤ Online.bound b.ell) (hm : P.redEdges+P.redEdges ≤ Online.bound b.ell)
    (he : 1 ≤ b.ell) (hS : S ≤ 2^(g*b.ell)) (hW : globalCapBits a b.ell g ≤ W)
    (hq : (splitGuardPlan q S b.ell).value=true) :
    work (sourceInput (P.graphInput b) (Online.bound b.ell) (gameExponent (a+1)) b.ell S
      (2^W) q.splitNum xs i) ≤ publicWorkBound P b.ell a g W := by
  let B := Online.bound b.ell
  let r := gameExponent (a+1)
  let w := graphStageBits b.ell g
  have hC : 2^(globalCapBits a b.ell g) ≤ 2^W := Nat.pow_le_pow_right (by decide : 0<2) hW
  have hscale := (outerCapBits_bounds a b.ell g he).hierarchy
  have ha : ControlWords.Adequate (P.n+P.redEdges,P.redEdges+P.redEdges,B,r,b.ell,S,2^W) := by
    refine ⟨hn,hm,?_,?_⟩
    · exact (Nat.pow_le_pow_right (by decide : 0<2) (show 25*b.ell ≤ outerCapBits a b.ell g by omega)).trans
        (globalCap_numerical hC)
    · have hw : ControlWords.width (P.n+P.redEdges,P.redEdges+P.redEdges,B,r,b.ell,S,2^W)=
          hierarchyWidthPolynomial B r (graphInputBits S b.ell) := rfl
      exact (congrArg (fun t : Nat => 2^t ≤ 2^W) hw).mpr (globalCap_graph hS hC)
  have hw : 35*b.ell ≤ w := by unfold w graphStageBits; rw [Nat.add_mul]; omega
  have hz : 2^(25*b.ell) ≤ 2^w :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hSb : S ≤ 2^w := hS.trans (Nat.pow_le_pow_right (by decide : 0<2) (by
    unfold w graphStageBits
    rw [Nat.add_mul]
    omega))
  have hB : B ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) hw
  have hu : ∀ e, q.splitNum e ≤ 2^w := fun e =>
    (numerator_bits P b S q hq e).trans (Nat.pow_le_pow_right (by decide : 0<2) (graphInputBits_stage hS))
  exact source_work_le (P.graphInput b) q.splitNum xs i ha hz hSb (hn.trans hB) (hm.trans hB) hu

end BlockFlow.Impl.Hierarchy.GraphPreambleWords
