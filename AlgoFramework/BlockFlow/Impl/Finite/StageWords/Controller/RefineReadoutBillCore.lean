import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutWork

/-! Public actual sparse readout allowance at the represented
threshold and family. It covers every retry reply, including
short or erroneous response arrays. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling BlockFlow.Impl.Settings BlockFlow.Gen
open BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

def readoutBill (a ell g : ℕ) : ℕ :=
  let L := P.familyCountCap ell
  let V := (112*ell)*(2*P.n+5*P.redEdges)
  let W := 12*ell
  clogFee (a+1)+16*(21+4*P.n+19*P.redEdges)+
    NaturalIncidence.Endpoint.work (P.n+P.redEdges,2*P.redEdges,[])+30*P.redEdges+3*L+27+
    (30*W+140)*V+20*L+4*P.n+19*P.redEdges+72*W+289+
    2*pointBits a ell g+4*(P.n+5*P.redEdges)+21

-- Sketch: The two final passes use the retained original
-- primal and price arrays; their lengths do not depend on the
-- observed solver values or header data.
theorem readoutGuardFee (x : Readout.Input) (B : ℕ) :
    pointGuardFee (Readout.output x,B)=4*(x.1.2.2.1.1.length+x.1.2.2.1.2.length)+7 := by
  unfold pointGuardFee Readout.output ReadoutWords.output
  dsimp only
  rw [PrimalWords.output_length,FinishPrices.output_length]
  rfl

attribute [local irreducible] Readout.output ReadoutWords.output Readout.prepare

-- Sketch: Combine the three independently bounded actual
-- passes and the two fixed point arrays on the chosen branch.
theorem readoutCost_bound (x : SolvedView)
    (hclone : ClonePlan.work x.1.1.2.1≤8*(21+4*P.n+19*P.redEdges))
    (hprep : Readout.prepareFee (viewInput x)≤8*(21+4*P.n+19*P.redEdges)+
      NaturalIncidence.Endpoint.work (P.n+P.redEdges,2*P.redEdges,[])+30*P.redEdges+3*P.familyCountCap (ell x.1.1)+27)
    (hbody : ReadoutWords.work (Readout.prepare (viewInput x))≤
      (30*(12*ell x.1.1)+140)*((112*ell x.1.1)*(2*P.n+5*P.redEdges))+20*P.familyCountCap (ell x.1.1)+4*P.n+19*P.redEdges+72*(12*ell x.1.1)+289)
    (hguard : pointGuardFee (Readout.output (viewInput x),pointCap x.1.1)≤4*(P.n+5*P.redEdges)+7) :
    afterViewRegion.plan.cost x≤ readoutBill P (a x.1.1) (ell x.1.1) (g x.1.1) := by
  rw [readoutCost]
  split <;> unfold readoutBill <;> dsimp only <;> omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
