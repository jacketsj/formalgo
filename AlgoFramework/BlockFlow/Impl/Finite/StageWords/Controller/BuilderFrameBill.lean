import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameSourceWork

/-! Uniform actual linear sparse builder-frame preparation.
The GCD price depends on the logarithmic public cap exponent,
while the transpose depends on the actual reduced geometry. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Frame
open Engine Engine.Library Formalgo.Lib.IR MachineKit.Control BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Hierarchy BlockFlow.MaxFlow.Input

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

variable (P : BlockFlow.MaxFlow.Input)

def spanBill (ell : ℕ) := 27+4*P.n+19*P.redEdges+P.familyCountCap ell+(112*ell)*(2*P.n+5*P.redEdges)
def frameBill (ell A : ℕ) :=
  let R := BuilderRows.reductionFee (A+4)
  8*spanBill P ell+Incidence.sourceFee P.n P.redEdges+
    P.n*(2*R+7)+P.redEdges*(6*R+12)+P.redEdges*(4*R+11)+24*P.redEdges+2*R+41

set_option maxHeartbeats 4000000 in
/-- Exact source frame preparation uses the uniform sparse
geometry allowance and the physical source-width estimate. -/
-- Sketch: Apply the actual row-normalization and incidence
-- cost theorem at the covered word length, then substitute
-- the measured family count and degree-weighted volume.
theorem sourceWorkBound (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S a : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (g C A : ℕ) (hc : P.PhysicalStage b.ell c) (hS : S≤2^(g*b.ell))
    (hq : (pointGuardPlan q (pointBits a b.ell g)).value=true) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits a b.ell g)≤ C) (hA : C≤2^A) :
    region.plan.cost (sourceInput P b S a c q f.rows C)≤ frameBill P b.ell A := by
  let x := sourceInput P b S a c q f.rows C
  have hm := sourceMetric_le P b S a c q f F hF hcap hb g C A hc hS hq hf hC hA
  have h := workBound x (A+4) hm
  have hspan := sourceSpan_le P b S a c q f C
  obtain ⟨hL,hV⟩ := P.familyWithin_caps b hb.bits f hf
  have hinc := Incidence.sourceWork (storedGraph b.data.graph)
  change FamilyTranspose.work (Incidence.transposeInput x.1.1.1.1)≤ Incidence.sourceFee P.n P.redEdges at hinc
  change region.plan.cost x≤8*Controller.span x+FamilyTranspose.work (Incidence.transposeInput x.1.1.1.1)+
    P.n*(2*BuilderRows.reductionFee (A+4)+7)+P.redEdges*(6*BuilderRows.reductionFee (A+4)+12)+
    P.redEdges*(4*BuilderRows.reductionFee (A+4)+11)+24*P.redEdges+2*BuilderRows.reductionFee (A+4)+41 at h
  change Controller.span x≤ _ at hspan
  change region.plan.cost x≤_
  unfold frameBill spanBill
  dsimp only
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Frame
