import Engine.Library.SparseCrossings
import Engine.WordMetricRows
import MachineKit.QuoteInvariantProgram

/-! Sparse crossing regions charge only the actual member records,
candidate occurrences, row headers, and the logarithmic rank
compression cost. A coarse polynomial is used solely for word sizing. -/

namespace Engine.Library.SparseCrossings
open Engine Engine.Library MachineKit.Control Formalgo.Lib.IR

-- The resource proof unfolds the nested retained stage costs.
set_option maxHeartbeats 3000000

def memberVolume (x : Input) : Nat := FlatRuns.Expand.volume (memberInput x)
def candidateVolume (x : Input) : Nat := FlatRuns.Expand.volume (candidateInput (memberStage x))

private theorem expand_length (x : FlatRuns.Expand.Input) :
    (FlatRuns.Expand.output x).length = FlatRuns.Expand.volume x := by
  rw [FlatRuns.Expand.output_eq,FlatRuns.Expand.expansion_length]
  rfl

theorem member_length (x : Input) : (memberStage x).2.length = memberVolume x :=
  expand_length _

theorem candidate_length (x : Input) :
    (candidateStage (memberStage x)).2.2.2.2.length = candidateVolume x :=
  expand_length _

theorem memberPlan_cost (x : Input) :
    memberPlan.cost x ≤ 3*memberVolume x+14*rowCount x+17 := by
  have h := FlatRuns.Expand.keepPlan_cost (memberInput x)
  have hl : FlatRuns.Expand.len (memberInput x) = rowCount x := by
    simp [FlatRuns.Expand.len,memberInput,memberQueries]
  unfold FlatRuns.Expand.work at h
  rw [hl] at h
  change rowCount x+1+(2*rowCount x+3)+(1+FlatRuns.Expand.keepPlan.cost (memberInput x))+1 ≤ _
  unfold memberVolume
  omega

theorem candidatePlan_cost (x : Input) :
    candidatePlan.cost (memberStage x) ≤ 3*candidateVolume x+14*memberVolume x+17 := by
  let z := memberStage x
  have h := FlatRuns.Expand.plan_cost (candidateInput z)
  have hl : FlatRuns.Expand.len (candidateInput z) = memberVolume x := by
    simp only [FlatRuns.Expand.len,candidateInput,candidateQueries,List.length_map,List.length_range]
    exact member_length x
  change FlatRuns.Expand.plan.cost (candidateInput z) ≤ FlatRuns.Expand.work (candidateInput z) at h
  unfold FlatRuns.Expand.work at h
  rw [hl] at h
  have hvol : FlatRuns.Expand.volume (candidateInput z) = candidateVolume x := rfl
  rw [hvol] at h
  change z.2.length+1+(2*z.2.length+3)+(1+FlatRuns.Expand.plan.cost (candidateInput z))+1 ≤ _
  rw [show z.2.length = memberVolume x from member_length x]
  omega

theorem flagPlan_cost (x : Input) :
    flagPlan.cost (candidateStage (memberStage x)) ≤
      3*candidateVolume x+6+
        ((rowCount x*nodeBase x).log2+1)*(5*(memberVolume x+candidateVolume x)+18)+
        13*(memberVolume x+candidateVolume x)+35 := by
  let z := candidateStage (memberStage x)
  have h := SparseMembership.plan_cost (flagInput z)
  have hl : SparseMembership.len (flagInput z) = memberVolume x+candidateVolume x := by
    unfold SparseMembership.len flagInput oppositeKeys
    change (memberStage x).2.length+_ = _
    rw [List.length_map,member_length,candidate_length]
  have hb : (flagInput z).1 = rowCount x*nodeBase x := rfl
  unfold SparseMembership.work Compression.work Radix.work Radix.bits at h
  rw [hl,hb] at h
  change z.2.2.2.2.length+1+(2*z.2.2.2.2.length+3)+
    (1+SparseMembership.plan.cost (flagInput z))+1 ≤ _
  rw [show z.2.2.2.2.length = candidateVolume x from candidate_length x]
  omega

theorem finalPlan_cost_generic (z : FlagOut) :
    finalPlan.cost z ≤ 16*z.2.2.2.1.length+2*z.2.2.1.1.length+37 := by
  have hf := FlagFilter.plan_cost (z.2.2.2.1,z.2.2.2.2)
  have hlen : (filtered z).length ≤ z.2.2.2.1.length := FlagFilter.output_length_le _
  have hcsr := FlatRuns.CSR.plan_cost_le (z.2.1,z.2.2.1.1.length,strip (filterStage z))
  have hs : (strip (filterStage z)).length = (filtered z).length := by simp [strip,filterStage]
  change FlatRuns.CSR.plan.cost (z.2.1,z.2.2.1.1.length,strip (filterStage z)) ≤
    7*(strip (filterStage z)).length+2*z.2.2.1.1.length+18 at hcsr
  rw [hs] at hcsr
  change 1+FlagFilter.plan.cost (z.2.2.2.1,z.2.2.2.2)+
    ((filtered z).length+1+(2*(filtered z).length+3)+1)+
    (1+FlatRuns.CSR.plan.cost (z.2.1,z.2.2.1.1.length,strip (filterStage z)))+1 ≤ _
  change FlagFilter.plan.cost (z.2.2.2.1,z.2.2.2.2) ≤ 6*z.2.2.2.1.length+11 at hf
  omega

theorem finalPlan_cost (x : Input) :
    finalPlan.cost (flagStage (candidateStage (memberStage x))) ≤
      16*candidateVolume x+2*rowCount x+37 := by
  have h := finalPlan_cost_generic (flagStage (candidateStage (memberStage x)))
  change finalPlan.cost (flagStage (candidateStage (memberStage x))) ≤
    16*(candidateStage (memberStage x)).2.2.2.2.length+2*rowCount x+37 at h
  rwa [candidate_length] at h

def work (x : Input) : Nat :=
  ((rowCount x*nodeBase x).log2+1)*(5*(memberVolume x+candidateVolume x)+18)+
    40*(memberVolume x+candidateVolume x)+20*rowCount x+120

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := memberPlan_cost x
  have h₂ := candidatePlan_cost x
  have h₃ := flagPlan_cost x
  have h₄ := finalPlan_cost x
  change memberPlan.cost x+candidatePlan.cost (memberStage x)+
    flagPlan.cost (candidateStage (memberStage x))+
    finalPlan.cost (flagStage (candidateStage (memberStage x))) ≤ _
  unfold work
  omega

theorem solves_work : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

theorem memberVolume_le (x : Input) : memberVolume x ≤ rowCount x*(members x).2.length := by
  have h := FlatRuns.Expand.volume_le (memberInput x)
  have hl : FlatRuns.Expand.len (memberInput x) = rowCount x := by
    simp [FlatRuns.Expand.len,memberInput,memberQueries]
  rw [hl] at h
  exact h

theorem candidateVolume_le (x : Input) : candidateVolume x ≤ memberVolume x*(incidents x).2.length := by
  have h := FlatRuns.Expand.volume_le (candidateInput (memberStage x))
  have hl : FlatRuns.Expand.len (candidateInput (memberStage x)) = memberVolume x := by
    simp [FlatRuns.Expand.len,candidateInput,candidateQueries,member_length]
  rw [hl] at h
  exact h

instance : Growth work := by
  refine ⟨⟨300,5,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hb : nodeBase x ≤ T := ((WordMetric.nat_iff _ _).mp hx.1).trans (by unfold T; omega)
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hm := (WordMetric.prod_iff _ _ _).mp hz.1
  have hi := (WordMetric.prod_iff _ _ _).mp hz.2
  have hr : rowCount x ≤ T := ((WordMetric.list_iff _ _).mp hm.1).1.trans (by unfold T; omega)
  have hmem : (members x).2.length ≤ T := ((WordMetric.list_iff _ _).mp hm.2).1.trans (by unfold T; omega)
  have hinc : (incidents x).2.length ≤ T := ((WordMetric.list_iff _ _).mp hi.2).1.trans (by unfold T; omega)
  have hmV := (memberVolume_le x).trans (Nat.mul_le_mul hr hmem)
  have hiV := (candidateVolume_le x).trans (Nat.mul_le_mul hmV hinc)
  have hlog := (Nat.log2_le_self (rowCount x*nodeBase x)).trans (Nat.mul_le_mul hr hb)
  unfold work
  calc
    _ ≤ (T*T+1)*(5*(T*T+T*T*T)+18)+40*(T*T+T*T*T)+20*T+120 := by gcongr
    _ ≤ _ := by
      have hpow₀ : 1 ≤ T^5 := Nat.pow_pos (by omega)
      have hpow₁ : T ≤ T^5 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤5)
      have hpow₂ : T^2 ≤ T^5 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow₃ : T^3 ≤ T^5 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow₄ : T^4 ≤ T^5 := Nat.pow_le_pow_right (by omega) (by decide)
      change _ ≤ 300*T^5
      nlinarith

set_option maxHeartbeats 12000000 in
-- This region composes nested sparse expansion and a runtime radix join.
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def tree : InvariantProgram plan.kernel := .infer _

set_option maxHeartbeats 12000000 in
-- Reuse the compiler's retained indexed regions for the wide tuple.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves_work)

end Engine.Library.SparseCrossings
