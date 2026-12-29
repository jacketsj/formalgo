import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutBillCore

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

/-- The accepted readout's allocation, incidence, sparse passes
and post-readout width guard fit a uniform public fee. -/
-- Sketch: The represented family has the all-path weighted
-- cut volume and dimension bounds. The response values are
-- arbitrary but each total indexed read has the fixed declared
-- array length, including for the final width scan.
theorem readoutCost_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f) (hdr : Retry.Header)
    (z : Engine.FixedGrid.Storage.Dynamic × ℕ) :
    afterViewRegion.plan.cost (retryView (sourceRetry P b S c q cfg xs i f hdr),z)≤ readoutBill P cfg.1 b.ell cfg.2.1 := by
  let v := (retryView (sourceRetry P b S c q cfg xs i f hdr),z)
  obtain ⟨hcount,hvol⟩ := P.familyWithin_caps b hb.bits f hf
  have hspan := P.familySourceSpan_width F hF hcap b hb
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hbig : P.n+P.redEdges≤2^(12*b.ell) := hsize.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc' : f.count≤2^(12*b.ell) := hcount.trans (le_trans (by unfold familyCountCap familySourceSpanCap; nlinarith) hspan)
  have hread := readoutBody_cost_source P b S c q cfg xs i f hdr z (12*b.ell)
    ((Nat.le_add_right _ _).trans hbig) ((Nat.le_add_left _ _).trans hbig) hc'
  have hprep := readoutPrepare_cost_source P b S c q cfg xs i f hdr z
  have hclone := StructuralWordWork.Bounded.clone (Boundary.sourceInput P b S {c with point:=q})
  change ClonePlan.work (Boundary.sourceInput P b S {c with point:=q})+1≤8*span (Boundary.sourceInput P b S {c with point:=q}) at hclone
  rw [boundarySpan P] at hclone
  have hguard : pointGuardFee (Readout.output (viewInput v),pointCap v.1.1)≤4*(P.n+5*P.redEdges)+7 := by
    rw [readoutGuardFee]
    change 4*((encodePoint q).1.length+(encodePoint q).2.length)+7≤ _
    simp only [encodePoint,List.length_ofFn]
    omega
  have hInc : Readout.incidenceFee (Readout.sourceInput P b S cfg.1 c q f.rows hdr.1.2.1.1 z.1)=
      NaturalIncidence.Endpoint.work (P.n+P.redEdges,2*P.redEdges,[]) := rfl
  rw [hInc] at hprep
  have hv := Nat.mul_le_mul_left (30*(12*b.ell)+140) hvol
  have hprep' : Readout.prepareFee (viewInput v)≤8*(21+4*P.n+19*P.redEdges)+
      NaturalIncidence.Endpoint.work (P.n+P.redEdges,2*P.redEdges,[])+30*P.redEdges+3*P.familyCountCap b.ell+27 := by
    change Readout.prepareFee (viewInput v)≤ _ at hprep
    omega
  have hread' : ReadoutWords.work (Readout.prepare (viewInput v))≤
      (30*(12*b.ell)+140)*((112*b.ell)*(2*P.n+5*P.redEdges))+20*P.familyCountCap b.ell+4*P.n+19*P.redEdges+72*(12*b.ell)+289 := by
    change ReadoutWords.work (Readout.prepare (viewInput v))≤ _ at hread
    omega
  exact readoutCost_bound P v (by exact Nat.le_of_succ_le hclone) hprep' hread' hguard

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
