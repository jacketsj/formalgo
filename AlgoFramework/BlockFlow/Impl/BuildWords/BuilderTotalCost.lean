import BlockFlow.Impl.BuildWords.BuilderStorageCost
import MachineKit.RowAccess
import MachineKit.Entry

/-! Complete actual source-volume price of the compiled sparse builder.
Each geometric occurrence is charged through the two sparse joins and
two stable record views. Scalar arithmetic costs depend on the stated
public cap. The public input words are charged as well. -/
namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords Engine.Library BlockFlow.Spec BlockFlow.Gen
open Formalgo MachineKit.Control

-- The raw frame has a wide tuple and three packed row tables.
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

set_option maxHeartbeats 4000000 in
-- Use the verified intermediate-source identifications to sum all local charges.
/-- The abstract work charged by the actual compiled kernel is
linear in the original sparse source volume, times arithmetic and
index logarithmic fees. -/
theorem work_pack_le (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hg : ∀ j, x.groupSize j≤2^W) (hcap : Build.capacity x≤2^V)
    (hc : SufficientCap W V C₀) :
    work (pack x C₀) ≤ 1500*sourceSpan x*(scalarFee C₀+familyLog x+sortLog x) := by
  have h₁ := residualWork_pack_le x h hi hj hc
  have h₂ := coefficientWork_pack_le (C₀ := C₀) x
  have h₃ := cutWork_pack_le (C₀ := C₀) x
  have h₄ := columnWork_source_le (C₀ := C₀) x
  have h₅ := recordWork_source_le (C₀ := C₀) x
  have h₆ := finishWork_source_le (C₀ := C₀) x
  unfold work records prepare
  rw [residualStage_pack x h hi hj hc,coefficientStage_pack x h hg hc]
  dsimp only
  rw [cutStage_pack x h hi hj hcap hc]
  change residualWork (pack x C₀)+coefficientWork (pack x C₀)+1+
    cutWork (pack x C₀,sourceResiduals x)+columnWork (sourceCuts x C₀)+
    recordWork (columnStage (sourceCuts x C₀))+
    finishWork (recordStage (columnStage (sourceCuts x C₀)),sourceCoefficients x) ≤ _
  rw [columnStage_pack x h hi hj hcap hc,recordStage_pack x h hcap hc]
  have hS : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have hf : 1 ≤ scalarFee C₀ := by unfold scalarFee; omega
  have hs := Nat.mul_le_mul hS hf
  nlinarith

private theorem pairWords {A B : Type} [Code A Nat] [Code B Nat] (z : A × B) :
    (words z).length=(words z.1).length+(words z.2).length := by
  change (words z.1 ++ words z.2).length=_
  exact List.length_append

private theorem fixedWords {A : Type} [Code A Nat] [Layout A] [Layout.Flat A] (xs : List A) :
    (words xs).length=Layout.width (A := A)*xs.length+1 := by
  rw [words_rows,List.length_cons,length_payload]

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 8192 in
theorem inputWords_length (y : Input) :
    (words y).length=25+(incidence y).1.length+(incidence y).2.length+
      (members y).1.length+(members y).2.length+(cutMembers y).1.length+
      (cutMembers y).2.length+(coordinates y).length+
      6*y.2.2.2.1.length+24*y.2.2.2.2.1.length+14*y.2.2.2.2.2.length := by
  unfold incidence members cutMembers coordinates
  simp only [pairWords,fixedWords,Row.words_length]
  simp only [show Layout.width (A := Nat)=1 from rfl,Nat.one_mul,
    show Layout.width (A := Dims)=5 from rfl,
    show Layout.width (A := Scalars)=10 from rfl,
    show Layout.width (A := Vertex)=6 from rfl,
    show Layout.width (A := Edge)=24 from rfl,
    show Layout.width (A := Group)=14 from rfl]
  omega

theorem inputWords_pack_le : (words (pack x C₀)).length ≤ 60*sourceSpan x := by
  rw [inputWords_length,incidence_length,members_length,cutMembers_length]
  have hinc : (incidence (pack x C₀)).1.length=n₀ := by
    simp [incidence,pack,BalanceBatch.segments,BalanceBatch.keyRows]
  have hmem : (members (pack x C₀)).1.length=J := by
    simp [members,pack,LoadBatch.segments,LoadBatch.keyRows]
  have hcut : (cutMembers (pack x C₀)).1.length=L := by
    simp [cutMembers,pack,CutCrossingRep.memberRows]
  rw [hinc,hmem,hcut]
  have hcoords : (coordinates (pack x C₀)).length=m₀+(m₀+K) := by simp [coordinates,pack]
  rw [hcoords]
  have hv : (pack x C₀).2.2.2.1.length=n₀ := by simp [pack]
  have he : (pack x C₀).2.2.2.2.1.length=m₀ := by simp [pack]
  have hg : (pack x C₀).2.2.2.2.2.length=J := by simp [pack]
  rw [hv,he,hg]
  have hc := cutMemberVolume_le x
  unfold sourceSpan
  omega

/-- Full word machine charge, including all public input words. -/
theorem total_pack_le (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hg : ∀ j, x.groupSize j≤2^W) (hcap : Build.capacity x≤2^V)
    (hc : SufficientCap W V C₀) :
    total work (pack x C₀) ≤ 1600*sourceSpan x*(scalarFee C₀+familyLog x+sortLog x) := by
  have hwork := work_pack_le x h hi hj hg hcap hc
  have hinput := inputWords_pack_le (C₀ := C₀) x
  have hS : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have hf : 1 ≤ scalarFee C₀ := by unfold scalarFee; omega
  have hmul := Nat.mul_le_mul_left (sourceSpan x) hf
  unfold total
  nlinarith

end BlockFlow.Impl.BuildWords.BuilderFrame
