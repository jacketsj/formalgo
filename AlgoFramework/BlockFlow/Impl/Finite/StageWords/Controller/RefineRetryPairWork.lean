import BlockFlow.Impl.Finite.StageWords.Controller.RefineRetryWork

/-! Pair interface for the checked retry stage. Keep the actual
header abstract when replacing its represented source frame. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.FixedGrid.Storage MachineKit.Control BlockFlow.Impl.Finite
open BlockFlow.Impl.Sampling BlockFlow.Impl.Settings BlockFlow.Gen BlockFlow.MaxFlow.Input

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

/-- The represented retry is precisely its source settings
frame paired with the actual checked raw header. -/
theorem retryCost_pair (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f) (hdr : Retry.Header)
    (hrows : hdr.1.1.2.1.1.length≤3*P.redEdges)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2)
    (hc : countOK (sourceSF P b S c q cfg xs i f))
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x) :
    (runRetryRegion r).plan.cost (sourceSF P b S c q cfg xs i f,hdr)≤ retryBill P cfg.1 b.ell cfg.2.1 := by
  have h := retryCost_source P F hF hcap b hb S c q cfg xs i f hf hdr hrows hC hc r hr
  have he : sourceRetry P b S c q cfg xs i f hdr=(sourceSF P b S c q cfg xs i f,hdr) := rfl
  rwa [he] at h

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
