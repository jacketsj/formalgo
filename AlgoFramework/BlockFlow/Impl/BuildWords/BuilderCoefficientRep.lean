import BlockFlow.Impl.BuildWords.BuilderCoefficients
import BlockFlow.Impl.BuildWords.BuilderFrameRep
import BlockFlow.Impl.BuildWords.BuilderCaps
import BlockFlow.Impl.BuildWords.BuilderSourceExact

/-! Actual frame fields and checked common denominator supply the
original source coefficient tape. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService (width_fits)
variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

theorem denom_exact (h : BuildRat.SourceWidth x P D W) (hc : SufficientCap W V C₀) :
    Guard.run (denomInput (pack x C₀))=(1,encode (x.alpha*x.h),0) := by
  have hW : 2^W≤C₀ := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc.residual
  have hd : 2^(4*W+1)≤C₀ := (Nat.pow_le_pow_right (by decide) (by omega)).trans hc.residual
  have ha := Guard.within_of_fits (width_fits h.alpha_width) hW
  have hh := Guard.within_of_fits (width_fits h.step_width) hW
  have hr : Guard.within C₀ (Service.reply (denomInput (pack x C₀)).2).2.1 := by
    change Guard.within C₀ (Service.reply (3,encode x.alpha,encode x.h)).2.1
    simp only [Service.reply,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
      show (3:Nat)≠2 by decide,if_false,if_true,Service.scalar,mul_encode]
    exact Guard.within_of_fits (width_fits ((h.alpha_width.mul h.step_width).mono
      (show _≤4*W+1 by omega))) hd
  rw [Guard.run_exact ha hh hr]
  change Service.reply (3,encode x.alpha,encode x.h)=_
  simp [Service.reply,Service.scalar,mul_encode]

private theorem natWord_encode (i : Nat) : natWord i=encode (i:ℚ) := by
  simp [natWord,encode,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,
    MachineKit.Signed.neg]

theorem coefRow_pack (c : Fin (m₀+(m₀+J))) :
    coefRow (pack x C₀) c.val =
      CoefficientBatch.rowRaw (CoefficientTape.encodeFields (CoefficientTape.fields x (x.alpha*x.h) c)) := by
  refine Fin.addCases (fun e => ?_) (fun u => ?_) c
  · simp [coefRow,m,pack,flowFields,edge,group,vertex,Coordinates.read,e.isLt,
      edgeRecord,vertexRecord,groupRecord,flow,head,tail,yCap,coeff,yLoad,groupOf,cFlow,
      oneWord,CoefficientBatch.rowRaw,CoefficientTape.encodeFields,CoefficientTape.fields,
      finSumFinEquiv_symm_apply_castAdd,CoefficientTape.flowFields,(x.head e).isLt,
      (x.tail e).isLt,(x.group e).isLt]
    rfl
  · refine Fin.addCases (fun e => ?_) (fun j => ?_) u
    · have hn : ¬m₀+e.val < m₀ := by omega
      simp [coefRow,m,pack,slackFields,edge,Coordinates.read,e.isLt,edgeRecord,slack,yCap,cSlack,
        oneWord,CoefficientBatch.rowRaw,CoefficientTape.encodeFields,CoefficientTape.fields,
        finSumFinEquiv_symm_apply_natAdd,finSumFinEquiv_symm_apply_castAdd,CoefficientTape.slackFields,hn]
      exact ⟨rfl,rfl⟩
    · have hn : ¬m₀+(m₀+j.val) < m₀ := by omega
      have hn' : ¬m₀+j.val < m₀ := by omega
      simp [coefRow,m,pack,loadFields,group,Coordinates.read,j.isLt,groupRecord,load,yLoad,tau,
        w,cLoad,groupSize,natWord_encode,CoefficientBatch.rowRaw,CoefficientTape.encodeFields,
        CoefficientTape.fields,finSumFinEquiv_symm_apply_natAdd,CoefficientTape.loadFields,hn,hn']
      rfl

theorem coefInput_pack (h : BuildRat.SourceWidth x P D W) (hc : SufficientCap W V C₀) :
    coefInput (denomStage (pack x C₀))=CoefficientBatch.pack x C₀ (x.alpha*x.h) := by
  have he : (List.range (m₀+(m₀+J))).map (coefRow (pack x C₀)) =
      List.ofFn (fun c => CoefficientBatch.rowRaw
        (CoefficientTape.encodeFields (CoefficientTape.fields x (x.alpha*x.h) c))) :=
    range_map_ofFn (coefRow_pack x)
  unfold coefInput denomStage
  rw [denom_exact x h hc]
  change (C₀,encode (x.alpha*x.h),m₀+(m₀+J),
    (List.range (m₀+(m₀+J))).map (coefRow (pack x C₀)))=_
  rw [he]
  rfl

def sourceCoefficients : Coefficients :=
  (1,List.ofFn (fun c => let z := actualCoefs x c
    (1,encode z.1,encode z.2.1,encode z.2.2,encode |z.1*(z.2.1-z.2.2)|)))

theorem coefficientStage_pack (h : BuildRat.SourceWidth x P D W)
    (hg : ∀ j, x.groupSize j≤2^W) (hc : SufficientCap W V C₀) :
    coefficientStage (pack x C₀)=(pack x C₀,sourceCoefficients x) := by
  unfold coefficientStage
  rw [coefInput_pack x h hc]
  have hd : RatWidth (4*W+1) (x.alpha*x.h) :=
    (h.alpha_width.mul h.step_width).mono (by omega)
  rw [CoefficientBatch.build_exact x h _ hd hg hc.coefficients]
  change (pack x C₀,(Guard.run (denomInput (pack x C₀))).1,_)=_
  rw [denom_exact x h hc]
  rfl

end BlockFlow.Impl.BuildWords.BuilderFrame
