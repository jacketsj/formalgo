import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutRegion
import BlockFlow.Impl.Finite.StageWords.Controller.RefineReplyCorrect
import BlockFlow.Impl.Finite.ReadoutWords.SourceWork
import BlockFlow.Impl.Finite.StageWords.Controller.SourceSpan
import MachineKit.VerifiedRegionWork

/-! Actual accepted readout has only a boundary ownership copy,
actual split incidence, sparse readout and final point scan.
The old solver header and arbitrary temporary arrays are never
copied. Even an erroneous numerical response is read by total
indexed lookup into arrays of the original public dimensions. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid Engine.FixedGrid.Storage Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Hierarchy BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Serialization
open BlockFlow.MaxFlow.Input BlockFlow.Gen

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: The independent ceiling logarithm and two fixed
-- ownership actions charge the exact public-width preparation.
theorem widthCost (x : ℕ × ℕ × ℕ) : widthRegion.plan.cost x=clogFee (x.1+1)+2 := by
  simp only [widthRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,widthPrep,widthFinish,
    VerifiedRegion.action_cost,VerifiedRegion.first_cost,clogRegion,VerifiedRegion.ofBound_cost]
  omega

-- Sketch: Compose the actual width, boundary copy, readout
-- and point scan charges at the actual intermediate frame.
theorem readoutCost (x : SolvedView) : afterViewRegion.plan.cost x=
    if x.2.2=1 then
      let p := Readout.output (viewInput x)
      clogFee (a x.1.1+1)+ClonePlan.work x.1.1.2.1+
      Readout.prepareFee (viewInput x)+ReadoutWords.work (Readout.prepare (viewInput x))+
      2*pointBits (a x.1.1) (ell x.1.1) (g x.1.1)+
      pointGuardFee (p,pointCap x.1.1)+12
    else 2 := by
  simp only [afterViewRegion,VerifiedRegion.congr_cost,VerifiedRegion.branch_cost,acceptedRegion,
    VerifiedRegion.thenDo_cost,observedReadoutRegion,readoutPrepareRegion,readoutWidthInput,
    VerifiedRegion.action_cost,VerifiedRegion.first_cost,widthCost,readoutCopyRegion,readoutSlimRegion,
    boundaryCloneRegion,readoutCopyFinish,VerifiedRegion.ofBound_cost,Readout.region,Readout.prepareRegion,
    Readout.bodyRegion,outputGuardRegion,outputPowerInput,powerRegion,guardInputRegion,
    pointGuardRegion,completeGuardRegion,rejectedRegion]
  split
  · change 1+((1+(clogFee (a x.1.1+1)+2))+(1+ClonePlan.work x.1.1.2.1+1)+
      (Readout.prepareFee (viewInput x)+ReadoutWords.work (Readout.prepare (viewInput x)))+
      (((1+(2*pointBits (a x.1.1) (ell x.1.1) (g x.1.1)+3))+1)+
        pointGuardFee (Readout.output (viewInput x),pointCap x.1.1)+1))=_
    omega
  · rfl

variable (P : BlockFlow.MaxFlow.Input) (b : P.Setup) (S : ℕ)
    (c : P.FiniteCursor) (q : PointData P.n P.redEdges P.redEdges)
    (cfg : Config) (xs : List ℕ) (i : ℕ) (f : Family (P.n+P.redEdges))

-- Sketch: The actual readout incidence and array fills have
-- a fixed linear coefficient apart from the radix key width.
theorem readoutPrepare_cost_source (hdr : Retry.Header) (z : Engine.FixedGrid.Storage.Dynamic × ℕ) :
    Readout.prepareFee (viewInput (retryView (sourceRetry P b S c q cfg xs i f hdr),z))≤
      8*(21+4*P.n+19*P.redEdges)+Readout.incidenceFee
        (Readout.sourceInput P b S cfg.1 c q f.rows hdr.1.2.1.1 z.1)+30*P.redEdges+3*f.count+27 := by
  change Readout.prepareFee (Readout.sourceInput P b S cfg.1 c q f.rows hdr.1.2.1.1 z.1)≤ _
  have hc := StructuralWordWork.Bounded.clone (Boundary.sourceInput P b S {c with point:=q})
  change ClonePlan.work (Boundary.sourceInput P b S {c with point:=q})+1≤8*span (Boundary.sourceInput P b S {c with point:=q}) at hc
  rw [boundarySpan P] at hc
  unfold Readout.prepareFee
  change ClonePlan.work (Boundary.sourceInput P b S {c with point:=q})+Split.work (Boundary.sourceInput P b S {c with point:=q})+_+18*P.redEdges+3*(Segments.encode (Frame.familyRows P f.rows)).1.length+18≤ _
  rw [Segments.encode_count]
  simp only [Frame.familyRows,List.length_ofFn]
  change _+ (12*P.redEdges+9)+_+18*P.redEdges+3*f.count+18≤ _
  omega

/-- The actual sparse readout work is uniformly bounded by
its source weighted cut volume for arbitrary solver replies. -/
-- Sketch: Substitute the represented readout input and apply
-- the sparse event-volume theorem. The total indexed reads
-- always construct the declared primal and price dimensions.
theorem readoutBody_cost_source (hdr : Retry.Header) (z : Engine.FixedGrid.Storage.Dynamic × ℕ)
    (W : ℕ) (hn : P.n≤2^W) (hm : P.redEdges≤2^W) (hL : f.count≤2^W) :
    ReadoutWords.work (Readout.prepare (viewInput (retryView (sourceRetry P b S c q cfg xs i f hdr),z)))≤
      (30*W+140)*familyWeight (P.familyWeightAt b) f+20*f.count+4*P.n+19*P.redEdges+72*W+289 := by
  change ReadoutWords.work (Readout.prepare (Readout.sourceInput P b S cfg.1 c q f.rows hdr.1.2.1.1 z.1))≤ _
  rw [Readout.prepare_source]
  have h := ReadoutWords.source_work_le (P.familyInput b S cfg.1 c q f.rows) q
    (familyInput_inc P b S c q cfg f) S hdr.1.2.1.1 (sourceSettings P b c cfg f).param.alpha
    (sourceSettings P b c cfg f).param.h (fun j=>Coordinates.read z.1.1 j.val)
    (fun j=>(Coordinates.read z.1.2.1 j.val).1) W hn hm hL
  rw [P.familyInput_volume b S cfg.1 c q f] at h
  change ReadoutWords.work (ReadoutWords.sourceInput (P.familyInput b S cfg.1 c q f.rows) q S hdr.1.2.1.1
    (sourceSettings P b c cfg f).param.alpha (sourceSettings P b c cfg f).param.h
    (fun j=>Coordinates.read z.1.1 j.val) (fun j=>(Coordinates.read z.1.2.1 j.val).1))≤_
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
