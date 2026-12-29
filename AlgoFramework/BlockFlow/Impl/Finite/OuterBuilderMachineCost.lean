import BlockFlow.Impl.BuildWords.BuilderBitCost
import BlockFlow.Impl.BuildWords.BuilderCapBound
import BlockFlow.Impl.BuildWords.BuilderSingleton
import BlockFlow.Impl.Finite.OuterGuardedBuilderWidth
import BlockFlow.Impl.Finite.OuterBuilderLists
import BlockFlow.Impl.Finite.OuterGuardedBill

/-! Specialize the physical sparse builder to every actual guarded
finite family. All volume and width bounds follow from public scale
and the retained physical stage, including unsuccessful numerical
attempts. No IPM feasibility or cut-quality premise enters these
machine costs. -/
namespace BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.BuildWords BlockFlow.Impl.Settings

/-- Public arithmetic exponent adequate for the complete actual
word builder at the outer controller. -/
def builderCapBits (a ell g : Nat) : Nat :=
  4096*(16*(builderWordWidth a ell g+1)+14*ell+1)

theorem builderCapBits_sufficient (a ell g : Nat) :
    BuilderFrame.requiredBits (16*(builderWordWidth a ell g+1)) (14*ell)≤
      builderCapBits a ell g := BuilderFrame.requiredBits_le _ _

/-- At fixed quality and grid degree the chosen arithmetic exponent
is at most its scale-one coefficient times the scale logarithm. -/
theorem builderCapBits_linear (a ell g : Nat) (he : 1≤ell) :
    builderCapBits a ell g≤builderCapBits a 1 g*ell := by
  unfold builderCapBits builderWordWidth publicWidth
  nlinarith only [Nat.mul_le_mul_left (settingsWidthCoeff*(Nat.clog 2 (a+1))) he,he]

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Finite.Serialization
open BlockFlow.Impl.BuildWords BlockFlow.Approx.Level MachineKit.Control

variable (P : Input)

/-- Actual sparse span including static geometry, cut count and
weighted family occurrence volume. -/
def familySourceSpanCap (ell : Nat) : Nat := (6+672*ell)*(P.n+P.redEdges)+1

theorem familySourceSpan_le (b : P.Setup) (S a : Nat) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))
    (hbits : b.ell=scaleBits P.decisionScale) (hf : P.FamilyWithin b f) :
    BuilderFrame.sourceSpan (P.familyInput b S a c q f.rows)≤P.familySourceSpanCap b.ell := by
  obtain ⟨hcount,hvol⟩ := P.familyWithin_caps b hbits f hf
  obtain ⟨hi,hm⟩ := P.familyInput_staticVolume b S a c q f
  unfold BuilderFrame.sourceSpan familySourceSpanCap
  rw [P.familyInput_volume b S a c q f]
  unfold familyCountCap at hcount
  nlinarith

variable (F : Nat) (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e)
variable (b : P.Setup) (hb : Setup.Rep P F b)

include hF hcap hb in
theorem familySourceSpan_width : P.familySourceSpanCap b.ell≤2^(12*b.ell) := by
  let B := 2^b.ell
  have hs : P.n+P.redEdges≤B := P.reduced_sizePow F hF hcap b hb
  have he : 1≤b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hE : b.ell≤B := Nat.lt_two_pow_self.le
  have hB : 1≤B := Nat.one_le_pow _ _ (by decide)
  unfold familySourceSpanCap
  calc
    _ ≤ (6+672*b.ell)*B+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) 1
    _ ≤ 1024*(B*B) := by
      nlinarith only [Nat.mul_le_mul_right B hE,Nat.mul_le_mul_right B hB,hB]
    _ = 2^(10+2*b.ell) := by
      rw [show 10+2*b.ell=10+b.ell*2 by omega,pow_add,pow_mul,pow_two]
      rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable (S a g : Nat) (c : P.FiniteCursor)
variable (q : PointData P.n P.redEdges P.redEdges) (f : Family (P.n+P.redEdges))

include hF hcap hb in
/-- All source-width, row-size and sparse-capacity hypotheses required
by the actual builder value and work theorems. -/
theorem guardedFamily_builderPremises (hc : P.PhysicalStage b.ell c)
    (hS : 0<S) (hgrid : S≤2^(g*b.ell))
    (hq : (pointGuardPlan q (pointBits a b.ell g)).value=true)
    (hf : P.FamilyWithin b f) :
    let x := P.familyInput b S a c q f.rows
    let W := 16*(builderWordWidth a b.ell g+1)
    BuildRat.SourceWidth x S b.data.denom W ∧
      (∀ v,(x.inc v).length≤2^W) ∧ (∀ j,(x.members j).length≤2^W) ∧
      (∀ j,x.groupSize j≤2^W) ∧ Build.capacity x≤2^(14*b.ell) ∧
      BuilderFrame.RowRelation x := by
  intro x W
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hm : P.redEdges≤2^b.ell := (Nat.le_add_left _ _).trans hsize
  have hW : b.ell≤W := by unfold W builderWordWidth; omega
  have hL : f.count≤levelCountBound (Online.bound b.ell)*Online.bound b.ell :=
    hf.1.trans (Nat.mul_le_mul_left _ (hsize.trans
      (Nat.pow_le_pow_right (by decide) (by omega))))
  have hw := P.guardedFamily_sourceWidth F hF hcap b hb a g S c q f.rows hc hS hgrid hq hL
  obtain ⟨hi,hj,hg⟩ := P.familyInput_lengthWidth b S a c q f.rows W
    (hm.trans (Nat.pow_le_pow_right (by decide) hW))
  have hcap' := (P.familyInput_capacity b S a c q f _ hf.2).trans
    (P.familyCapacity_width F hF hcap b hb)
  exact ⟨hw,hi,hj,hg,hcap',P.familyInput_rowRelation b S a c q f.rows⟩

include hF hcap hb in
/-- The checked builder returns the exact raw serializer input of
the actual original counted rational builder at every guarded family.
A larger global cap may be supplied by the enclosing controller. -/
theorem guardedFamily_builderOutput (hc : P.PhysicalStage b.ell c)
    (hS : 0<S) (hgrid : S≤2^(g*b.ell))
    (hq : (pointGuardPlan q (pointBits a b.ell g)).value=true)
    (hf : P.FamilyWithin b f) {C : Nat} (hC : 2^(builderCapBits a b.ell g)≤C) :
    let x := P.familyInput b S a c q f.rows
    ∃ z, BuildRat.build x=some z ∧
      BuilderFrame.output (BuilderFrame.pack x C)=
      (1,PayloadWords.pack z.value.1 z.value.2) := by
  intro x
  obtain ⟨hw,hi,hj,hg,hvol,hrow⟩ :=
    P.guardedFamily_builderPremises F hF hcap b hb S a g c q f hc hS hgrid hq hf
  obtain ⟨z,hz,_,_,_,_⟩ := BuildRat.build_spec x
  refine ⟨z,hz,BuilderFrame.output_build x hw hi hj hg hvol ?_ hrow hz⟩
  apply BuilderFrame.sufficientCap
  exact (Nat.pow_le_pow_right (by decide) (builderCapBits_sufficient a b.ell g)).trans hC

include hF hcap hb in
set_option synthInstance.maxSize 16384 in
set_option maxRecDepth 8192 in
/-- Actual machine builder bill using any global cap with exponent
at most A, including the full word input charge. -/
theorem guardedFamily_builderWork (hc : P.PhysicalStage b.ell c)
    (hS : 0<S) (hgrid : S≤2^(g*b.ell))
    (hq : (pointGuardPlan q (pointBits a b.ell g)).value=true)
    (hf : P.FamilyWithin b f) {C A : Nat} (hC : 2^(builderCapBits a b.ell g)≤C)
    (hA : C≤2^A) :
    total BuilderFrame.work (BuilderFrame.pack (P.familyInput b S a c q f.rows) C)≤
      400000*P.familySourceSpanCap b.ell*(A+12*b.ell+1) := by
  let x := P.familyInput b S a c q f.rows
  obtain ⟨hw,hi,hj,hg,hvol,hrow⟩ :=
    P.guardedFamily_builderPremises F hF hcap b hb S a g c q f hc hS hgrid hq hf
  have hspan := P.familySourceSpan_le b S a c q f hb.bits hf
  have hbits := hspan.trans (P.familySourceSpan_width F hF hcap b hb)
  have hsc := BuilderFrame.sufficientCap
    ((Nat.pow_le_pow_right (by decide) (builderCapBits_sufficient a b.ell g)).trans hC)
  exact (BuilderFrame.total_pack_bits_le x hw hi hj hg hvol hsc hA hbits).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hspan))

end BlockFlow.MaxFlow.Input
