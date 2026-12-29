import BlockFlow.Impl.BuildWords.CutNumeratorBatch
import BlockFlow.Impl.BuildWords.VertexNumeratorCost
import Engine.RationalSegmentCSRCost

/-! The complete physical cut-numerator region is billed for every
actual incidence, cut member, accumulator extraction and CSR header.
The coarse word-size envelope also covers malformed offset tables. -/

namespace BlockFlow.Impl.BuildWords.CutNumeratorBatch
open Engine Engine.RationalWords MachineKit.Control Formalgo.Lib.IR

def extra (x : Input) : Nat :=
  4*VertexNumerator.count x.1+8*x.2.1.length+30+
    SegmentCSR.volume x.2*(Guard.work (x.1.1,0,zero,zero)+4)+
    x.2.1.length*(Guard.work (x.1.1,0,zero,zero)+8)

def work (x : Input) : Nat := VertexNumerator.work x.1+extra x

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hv := VertexNumerator.output_length x.1
  have hs := SegmentCSR.output_length (sumPrepare (valueStage (firstStage x))).1
  have ha := AccTable.plan_cost (firstStage x).1
  have hb := AccTable.plan_cost (sumStage (valueStage (firstStage x))).1.2
  change 1+VertexNumerator.plan.cost x.1+AccTable.plan.cost (firstStage x).1+
    (1+SegmentCSR.plan.cost (sumPrepare (valueStage (firstStage x))).1)+
    (1+AccTable.plan.cost (sumStage (valueStage (firstStage x))).1.2+1) ≤ _
  rw [VertexNumerator.plan_cost,SegmentCSR.plan_cost,SegmentCSR.work_eq]
  change (firstStage x).1.length = VertexNumerator.count x.1 at hv
  change (sumStage (valueStage (firstStage x))).1.2.length = x.2.1.length at hs
  rw [AccTable.work,hv] at ha
  rw [AccTable.work,hs] at hb
  unfold work extra
  change 1+VertexNumerator.work x.1+AccTable.plan.cost (firstStage x).1+
    (1+(4*x.2.1.length+10+SegmentCSR.volume x.2*(Guard.work (x.1.1,0,zero,zero)+4)+
      x.2.1.length*(Guard.work (x.1.1,0,zero,zero)+8)))+
    (1+AccTable.plan.cost (sumStage (valueStage (firstStage x))).1.2+1) ≤ _
  omega

theorem solves_work : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

instance : Growth extra := by
  refine ⟨⟨400,3,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hv := (WordMetric.prod_iff _ _ _).mp hx.1
  have hcap := (WordMetric.nat_iff _ _).mp hv.1
  have hy := (WordMetric.prod_iff _ _ _).mp hv.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hb := ((WordMetric.list_iff _ _).mp hy.1).1
  have he := ((WordMetric.list_iff _ _).mp hz.1).1
  have hcsr := (WordMetric.prod_iff _ _ _).mp hx.2
  have hc : x.2.1.length ≤ T := ((WordMetric.list_iff _ _).mp hcsr.1).1.trans (by unfold T; omega)
  have hp : x.2.2.length ≤ T := ((WordMetric.list_iff _ _).mp hcsr.2).1.trans (by unfold T; omega)
  have hvc : VertexNumerator.count x.1 ≤ 2*T := by
    change x.1.2.1.length + x.1.2.2.1.length ≤ 2*T
    exact (Nat.add_le_add hb he).trans (by unfold T; omega)
  have hvol := (SegmentCSR.volume_le x.2).trans (Nat.mul_le_mul hc hp)
  have hmax : Guard.cap x.1.1 ≤ T := by
    unfold Guard.cap
    exact max_le (by omega) (hcap.trans (by unfold T; omega))
  have hlog := (Nat.log2_le_self (Guard.cap x.1.1)).trans hmax
  have hfee : Guard.work (x.1.1,0,zero,zero)+8 ≤ 100*T := by
    change 24*((Guard.cap x.1.1).log2+1)+71+8 ≤ _
    omega
  have hfee' : Guard.work (x.1.1,0,zero,zero)+4 ≤ 100*T := by omega
  unfold extra
  calc
    _ ≤ 4*(2*T)+8*T+30+T*T*(100*T)+T*(100*T) := by gcongr
    _ ≤ _ := by
      have hpow : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow1 : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 1 ≤ T by omega) (by decide : 1≤3)
      have hpow0 : 1 ≤ T^3 := Nat.pow_pos (by omega)
      change _ ≤ 400*T^3
      nlinarith

instance : Growth work := by
  unfold work
  letI : Growth (fun x : Input => VertexNumerator.work x.1) :=
    Growth.fst VertexNumerator.work
  infer_instance

build_word compiled from (Mobile.certificate code solves_work)

end BlockFlow.Impl.BuildWords.CutNumeratorBatch
