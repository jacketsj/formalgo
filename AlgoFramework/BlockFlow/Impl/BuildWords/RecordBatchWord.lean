import BlockFlow.Impl.BuildWords.RecordBatch
import Engine.WordMetricRows
import MachineKit.QuoteInvariantProgram

/-! Checked sparse record materialization followed by the previously
compiled rational ratio/magnitude batch. The source row order is
unchanged; each record is allocated and projected a fixed number
of times. -/

namespace BlockFlow.Impl.BuildWords.RecordBatch
open Engine Engine.RationalWords Engine.Library Engine.Library.FlatRuns MachineKit.Control Formalgo.Lib.IR

def volume (x : Input) : Nat := Expand.volume (expandInput x)

theorem expanded_length (x : Input) : crossingCount (expanded x) = volume x := by
  unfold expanded volume crossingCount
  rw [Expand.output_eq,Expand.expansion_length]
  rfl

theorem expandPlan_cost (x : Input) :
    expandPlan.cost x ≤ 3*volume x+14*x.2.2.2.1.1.length+17 := by
  have h := Expand.plan_cost (expandInput x)
  have hl : Expand.len (expandInput x) = x.2.2.2.1.1.length := by simp [Expand.len,expandInput,rowQueries]
  unfold Expand.work at h
  rw [hl] at h
  change x.2.2.2.1.1.length+1+(2*x.2.2.2.1.1.length+3)+
    (1+Expand.plan.cost (expandInput x))+1 ≤ _
  unfold volume
  omega

def arithmeticWork (x : Frame) : Nat := RatioAbsBatch.work (prepare x).1

theorem evalFinish_cost (x : Frame) :
    evalPlan.cost x+finishPlan.cost (evaluate x) ≤ 9*count x+14+arithmeticWork x := by
  have hl : (evaluate x).2.1.length = count x := by
    unfold evaluate prepare metas
    simp
  change (count x+1+(2*count x+3))+(count x+1+(2*count x+3))+1+
    RatioAbsBatch.work (prepare x).1+
      ((evaluate x).2.1.length+1+(2*(evaluate x).2.1.length+3)+1) ≤ _
  rw [hl]
  unfold arithmeticWork
  omega

def work (x : Input) : Nat :=
  3*volume x+14*x.2.2.2.1.1.length+17+9*(count (expanded x))+14+
    arithmeticWork (expanded x)

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have h₁ := expandPlan_cost x
  have h₂ := evalFinish_cost (expanded x)
  change expandPlan.cost x+evalPlan.cost (expanded x)+finishPlan.cost (evaluate (expanded x)) ≤ _
  unfold work
  omega

theorem solves_work : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

private theorem volume_le (x : Input) : volume x ≤ x.2.2.2.1.1.length*x.2.2.2.1.2.length := by
  have h := Expand.volume_le (expandInput x)
  have hl : Expand.len (expandInput x) = x.2.2.2.1.1.length := by simp [Expand.len,expandInput,rowQueries]
  rw [hl] at h
  exact h

instance : Growth work := by
  refine ⟨⟨1200,3,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2≤T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hcap := (WordMetric.nat_iff _ _).mp hx.1
  have h₁ := (WordMetric.prod_iff _ _ _).mp hx.2
  have hm : x.2.1≤T := ((WordMetric.nat_iff _ _).mp h₁.1).trans (by unfold T; omega)
  have h₂ := (WordMetric.prod_iff _ _ _).mp h₁.2
  have h₃ := (WordMetric.prod_iff _ _ _).mp h₂.2
  have hcsr := (WordMetric.prod_iff _ _ _).mp h₃.1
  have hr : x.2.2.2.1.1.length≤T := ((WordMetric.list_iff _ _).mp hcsr.1).1.trans (by unfold T; omega)
  have hp : x.2.2.2.1.2.length≤T := ((WordMetric.list_iff _ _).mp hcsr.2).1.trans (by unfold T; omega)
  have h₄ := (WordMetric.prod_iff _ _ _).mp h₃.2
  have h₅ := (WordMetric.prod_iff _ _ _).mp h₄.2
  have h₆ := (WordMetric.prod_iff _ _ _).mp h₅.2
  have hj : x.2.2.2.2.2.2.2.length≤T := ((WordMetric.list_iff _ _).mp h₆.2).1.trans (by unfold T; omega)
  have hv := (volume_le x).trans (Nat.mul_le_mul hr hp)
  have hc : count (expanded x)≤T*T+2*T := by
    unfold count
    rw [expanded_length]
    change volume x+x.2.1+x.2.2.2.2.2.2.2.length≤_
    omega
  have hmax : Guard.cap x.1≤T := max_le (by omega) (hcap.trans (by unfold T; omega))
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+4≤100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+4≤_
    omega
  unfold work arithmeticWork RatioAbsBatch.work RegisterBatch.buildWork
  change 3*volume x+14*x.2.2.2.1.1.length+17+9*count (expanded x)+14+
    (3*2+4+(4+1)+(count (expanded x)+1)+1+
      count (expanded x)*(2*4+3+2*(Guard.work (x.1,0,zero,zero)+4)+3+5)+3)≤_
  calc
    _ ≤ 3*(T*T)+14*T+17+9*(T*T+2*T)+14+
      (3*2+4+(4+1)+(T*T+2*T+1)+1+(T*T+2*T)*(2*4+3+2*(100*T)+3+5)+3) := by gcongr
    _ ≤ _ := by
      have hp₁ : T≤T^3 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤3)
      have hp₂ : T^2≤T^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hp₀ : 1≤T^3 := Nat.pow_pos (by omega)
      change _≤1200*T^3
      nlinarith

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) (.thenDo (.infer _) (RatioAbsBatch.cachedTree.first BatchSaved))) (.infer _)

set_option maxHeartbeats 12000000 in
-- Compile the sparse expansion and field preparation around the cached ratio batch.
set_option maxRecDepth 8192 in
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves_work)

end BlockFlow.Impl.BuildWords.RecordBatch
