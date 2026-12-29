import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderWork
import BlockFlow.Impl.Finite.StageWords.Controller.RefineRetryWork

/-! Aggregate the actual physical header passes from their
independent scan, guarded serialization and retry allowances. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Settings BlockFlow.Ipm.Driver
open BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

def headerScanBill (ell : ℕ) := 4*(32+4*(P.familyCountCap ell+P.redEdges)+33*P.redEdges+7*P.familyCapacity (112*ell))
def serializeBill (a ell g : ℕ) :=
  let W := serializerWidth a ell g
  (P.familyCapacity (112*ell)+P.familyCountCap ell+4*P.redEdges)*(64*(W+3)+3)+2*(W+1)+512*(W+2)+19
def headerBill (a ell g : ℕ) :=
  2*((106*cutDegree a+3286)*ell)+2*digitCap a ell+2*serializerWidth a ell g+clogFee (a+1)+
    headerScanBill P ell+17+serializeBill P a ell g+retryBill P a ell g+3

-- Sketch: A failing width guard pays only the initial scan.
-- The passing path pays both the actual serializer and retry.
theorem headerCost_bound (r : VerifiedRegion Retry.flagResult) (x : HeaderFrame)
    (hb : bits x.1≤ digitCap (a x.1.1.1) (ell x.1.1.1))
    (hs : HeaderGuard.work (headerInput x,headerCap x.1)≤ headerScanBill P (ell x.1.1.1))
    (hser : HeaderGuard.ok (headerInput x,headerCap x.1)=1 →
      PayloadHeader.work (headerInput x)≤ serializeBill P (a x.1.1.1) (ell x.1.1.1) (g x.1.1.1))
    (hret : HeaderGuard.ok (headerInput x,headerCap x.1)=1 →
      (runRetryRegion r).plan.cost (x.1,PayloadHeader.build (headerInput x))≤ retryBill P (a x.1.1.1) (ell x.1.1.1) (g x.1.1.1)) :
    (runHeaderRegion r).plan.cost x≤ headerBill P (a x.1.1.1) (ell x.1.1.1) (g x.1.1.1) := by
  rw [headerCost]
  split
  · rename_i h
    have h₁ := hser h
    have h₂ := hret h
    unfold headerBill
    omega
  · unfold headerBill
    omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
