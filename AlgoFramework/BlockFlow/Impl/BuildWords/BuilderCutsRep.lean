import BlockFlow.Impl.BuildWords.BuilderCuts
import BlockFlow.Impl.BuildWords.BuilderResidualRep

/-! The frame's actual cut phases are the original ordered occurrence
rows, computed by the checked numerator and oriented-crossing regions. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

local notation "R" => (pack x C₀,sourceResiduals x)

def sourceNumerator : Fin L→ℚ :=
  ColumnBatch.numerator x (BalanceBatch.exactResidual x) (CapacityBatch.exactResidual x)

def sourceMass : Fin L→ℚ := ColumnBatch.mass x

theorem numeratorInput_pack :
    numeratorInput R=CutNumeratorBatch.pack x (BalanceBatch.exactResidual x)
      (CapacityBatch.exactResidual x) C₀ := by
  have he : (List.range m₀).map (capacityHead R) =
      List.ofFn (fun e : Fin m₀ => ((x.head e).val,encode (CapacityBatch.exactResidual x e))) := by
    apply range_map_ofFn
    intro e
    simp [capacityHead,edgeRecord,head,sourceResiduals,rawResidual,Coordinates.read,e.isLt]
  change ((C₀,List.ofFn (fun v => encode (BalanceBatch.exactResidual x v)),
    (List.range m₀).map (capacityHead R),BalanceBatch.segments x),
      Segments.encode (CutCrossingRep.memberRows x))=_
  rw [he]
  rfl

theorem cut_members_bound (hcap : Build.capacity x≤2^V) (k : Fin L) :
    (x.cuts k).length≤2^V := by
  have hlen (us : List (Fin (n₀+m₀))) : us.length ≤ BuildRat.CutWidth.fee x us := by
    induction us with
    | nil => simp [BuildRat.CutWidth.fee]
    | cons u us ih =>
      have he : 1≤BuildRat.CutWidth.memberFee x u := by
        unfold BuildRat.CutWidth.memberFee
        split <;> omega
      simp only [List.length_cons,BuildRat.CutWidth.fee,List.map_cons,List.sum_cons] at *
      omega
  exact (hlen _).trans ((BuildRat.cutFee_le_capacity x k).trans hcap)

theorem numeratorStage_pack (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hcap : Build.capacity x≤2^V) (hc : SufficientCap W V C₀) :
    numeratorStage R=(pack x C₀,rawResidual (LoadBatch.exactResidual x),rawResidual (sourceNumerator x)) := by
  unfold numeratorStage
  rw [numeratorInput_pack,CutNumeratorBatch.output_exact x _ _ h
    (BuildRat.residualCaps h hi hj) hi (cut_members_bound x hcap) hc.numerator]
  rfl

theorem crossingInput_pack : crossingInput (pack x C₀)=CutCrossingWord.pack x := by
  have he : (List.range m₀).map (endpoint (pack x C₀))=HalfIncidence.edgeTable x := by
    apply range_map_ofFn
    intro e
    simp [endpoint,edgeRecord,tail,head]
  change ((n₀,m₀,(List.range m₀).map (endpoint (pack x C₀)),BalanceBatch.segments x),
    Segments.encode (CutCrossingRep.memberRows x))=_
  rw [he]
  rfl

theorem crossingStage_pack :
    crossingStage (pack x C₀)=(pack x C₀,Segments.encode (CutCrossingRep.crossingTags x)) := by
  unfold crossingStage
  rw [crossingInput_pack,CutCrossingWord.output_pack]

theorem halfValues_pack :
    halfValues (pack x C₀)=CutWidthBatch.halfValues x := by
  unfold halfValues CutWidthBatch.halfValues
  rw [two_mul]
  change (List.range (m₀+m₀)).map (halfValue (pack x C₀))=_
  apply range_map_ofFn
  intro e
  refine Fin.addCases (fun a => ?_) (fun a => ?_) e
  · unfold halfValue
    change (if a.val < m₀ then flow (edge (pack x C₀) a.val)
      else slack (edge (pack x C₀) (a.val-m₀)))=_
    rw [if_pos a.isLt,edge_pack]
    simp [flow,edgeRecord,CutEvents.halfValue,finSumFinEquiv_symm_apply_castAdd]
  · unfold halfValue
    change (if m₀+a.val < m₀ then flow (edge (pack x C₀) (m₀+a.val))
      else slack (edge (pack x C₀) (m₀+a.val-m₀)))=_
    rw [if_neg (by omega),Nat.add_sub_cancel_left,edge_pack]
    simp only [slack,edgeRecord,CutEvents.halfValue,finSumFinEquiv_symm_apply_natAdd]

theorem widthInput_pack :
    widthInput (pack x C₀,Segments.encode (CutCrossingRep.crossingTags x))=CutWidthBatch.pack x C₀ := by
  unfold widthInput
  rw [halfValues_pack]
  rfl

theorem cutStage_pack (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hcap : Build.capacity x≤2^V) (hc : SufficientCap W V C₀) :
    cutStage R = (pack x C₀,Segments.encode (CutCrossingRep.crossingTags x),
      rawResidual (sourceMass x),rawResidual (LoadBatch.exactResidual x),rawResidual (sourceNumerator x)) := by
  unfold cutStage
  rw [numeratorStage_pack x h hi hj hcap hc]
  dsimp only
  rw [crossingStage_pack]
  unfold widthStage
  rw [widthInput_pack,CutWidthBatch.output_exact x h hcap hc.mass]
  rfl

end BlockFlow.Impl.BuildWords.BuilderFrame
