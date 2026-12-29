import BlockFlow.Impl.Finite.StageWords.Controller.RefineRetryRegion
import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutBill
import MachineKit.VerifiedRegionWork

/-! Charge the actual passing numerical retry only after the
pre-execution support and arithmetic bound. The returned
header and original tape permit a zero-copy outer guard;
only the independent requested digit segment is filled. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Finite BlockFlow.Impl.Finite.Serialization
open BlockFlow.MaxFlow.Input BlockFlow.Gen BinaryReplay

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: The raw retry guard pays the local power and actual
-- header row scan. Its passing path fills one requested tape
-- slice then invokes the verified solver and sparse readout.
theorem retryCost (r : VerifiedRegion Retry.flagResult) (x : RetryFrame) :
    (runRetryRegion r).plan.cost x=
      2*(localCoeff (a x.1.1.1)*ell x.1.1.1)+retryGuardFee (retryGuardInput x)+7+
      (if RetryGuard.ok (retryGuardInput x)=1 then
        3*tapeSize x.1+8+r.plan.cost (retryInput x)+
          afterViewRegion.plan.cost (retryView x,Retry.flagResult (retryInput x))
      else 1) := by
  simp only [runRetryRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.branch_cost,
    retryGuardStage,retryPowerRegion,retryPowerPrep,powerRegion,VerifiedRegion.ofBound_cost,
    VerifiedRegion.first_cost,VerifiedRegion.action_cost,retryGuardKeepRegion,retryGuardRegion,
    retryGuardFinish,acceptedRetryRegion,retryAcceptPrep,retryStageRegion,drawRegion,drawPrepRegion,
    tapeRegion,drawFinishRegion,retrySwap,rejectedRetryRegion]
  rw [show (drawSplit x).1.2.2=tapeSize x.1 from rfl]
  rw [show (retryGuardKeep (cappedPower (localCoeff (a x.1.1.1)*ell x.1.1.1) (C x.1.1.1),x)).1=retryGuardInput x from rfl]
  split <;> omega

variable (P : BlockFlow.MaxFlow.Input)

def retryBill (a ell g : ℕ) : ℕ :=
  2*(localCoeff a*ell)+12*P.redEdges+13+
    3*tapeCap a ell (P.n+P.redEdges)+8+retryCap a ell (P.n+P.redEdges)+readoutBill P a ell g

/-- All paths after header serialization have the public
checked retry and readout allowance. A failing retry guard
never starts the numerical loop. -/
-- Sketch: The count guard bounds the digit slice. On passage
-- use the existing pre-execution check's complete retry-work
-- theorem with the actual drawn list, then the independent
-- readout fee on the returned arbitrary solver reply.
theorem retryCost_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f) (hdr : Retry.Header)
    (hrows : hdr.1.1.2.1.1.length≤3*P.redEdges)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2)
    (hc : countOK (sourceSF P b S c q cfg xs i f))
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x) :
    (runRetryRegion r).plan.cost (sourceRetry P b S c q cfg xs i f hdr)≤ retryBill P cfg.1 b.ell cfg.2.1 := by
  have he : 1≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  let u := sourceSettings P b c cfg f
  let x := sourceRetry P b S c q cfg xs i f hdr
  have hcost := retryCost r x
  have htape : tapeSize x.1≤ tapeCap cfg.1 b.ell (P.n+P.redEdges) := by
    change tapeSize (preparedSF P b S c q cfg xs i f u)≤ _
    rw [tapeSize_prepared P b S c q cfg xs i f u]
    have hh := (count_source P b S c q cfg xs i f).mp hc
    unfold Serialization.tapeSize tapeCap
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hh.1 (Nat.add_le_add hh.2 hh.2))
  have hguard : retryGuardFee (retryGuardInput x)≤12*P.redEdges+5 := by
    unfold retryGuardFee
    change 4*hdr.1.1.2.1.1.length+5≤ _
    omega
  change (runRetryRegion r).plan.cost x≤ _
  rw [hcost]
  change 2*(localCoeff cfg.1*b.ell)+retryGuardFee (retryGuardInput x)+7+_≤ _
  by_cases h : RetryGuard.ok (retryGuardInput x)=1
  · rw [if_pos h]
    have hraw := RetryGuard.ok_eq hdr ((cfg.1+15)*b.ell)
      (u.trial.K*2*u.trial.bits) u.geom.mass (localCoeff cfg.1*b.ell) (retryCap cfg.1 b.ell (P.n+P.redEdges))
    have hh : (retryCheck hdr ((cfg.1+15)*b.ell) (u.trial.K*2*u.trial.bits) u.geom.mass
        (localCoeff cfg.1*b.ell) (retryCap cfg.1 b.ell (P.n+P.redEdges))).value=true := by
      apply hraw.mp
      rw [←retryGuard_source P b S c q cfg xs i f hdr he hC]
      exact h
    have hwork := (hr (retryInput x)).trans (by
      change Retry.controllerWork (retryInput x)≤ retryCap cfg.1 b.ell (P.n+P.redEdges)
      rw [show retryInput x=_ from retryInput_source P b S c q cfg xs i f hdr]
      exact retryCheck_work hdr _ _ _ _ _ _ hh)
    have hreadout := readoutCost_source P F hF hcap b hb S c q cfg xs i f hf hdr (Retry.flagResult (retryInput x))
    change afterViewRegion.plan.cost (retryView x,Retry.flagResult (retryInput x))≤readoutBill P cfg.1 b.ell cfg.2.1 at hreadout
    change 2*(localCoeff cfg.1*b.ell)+retryGuardFee (retryGuardInput x)+7+
      (3*tapeSize x.1+8+r.plan.cost (retryInput x)+afterViewRegion.plan.cost (retryView x,Retry.flagResult (retryInput x)))≤_
    unfold retryBill
    omega
  · rw [if_neg h]
    unfold retryBill
    omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
