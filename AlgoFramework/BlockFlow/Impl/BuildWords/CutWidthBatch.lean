import Engine.RationalSegmentCSRCost
import Engine.RationalAccTable

/-! Physical cut width accumulation. The two oriented tags of one
half-edge read the same primal word. Materialize that shared tag table
once and sum the actual crossing CSR, preserving it for the coefficient
pass. -/

namespace BlockFlow.Impl.BuildWords.CutWidthBatch
open Engine Engine.RationalWords MachineKit.Control

abbrev CSR := List Nat × List Nat
/-- Rational cap, one primal word per half-edge, ordered oriented events. -/
abbrev Input := Nat × List Words × CSR
abbrev Output := CSR × AccTable.Output

def tags (x : Input) : Nat := 2*x.2.1.length+1

def values (x : Input) : List Words :=
  (List.range (tags x)).map (fun i => (x.2.1[i/2]?).getD zero)

def prepare (x : Input) : SegmentCSR.Input := (x.1,values x,x.2.2)

def preparePlan : Algorithm prepare :=
  (Algorithm.fillRows tags (fun x i => (x.2.1[i/2]?).getD zero)).map
    (fun z => (z.1.1,z.2,z.1.2.2))

def summed (x : Input) : SegmentCSR.Output := SegmentCSR.output (prepare x)

def finish (z : SegmentCSR.Output) : Output := (z.1.2.2,AccTable.output z.2)

def finishPlan : Algorithm finish :=
  ((AccTable.plan.first CSR).prepare (fun z : SegmentCSR.Output => (z.2,z.1.2.2))).map Prod.swap

def output (x : Input) : Output := finish (summed x)

def plan : Algorithm output :=
  (preparePlan.thenDo SegmentCSR.plan).thenDo finishPlan

def work (x : Input) : Nat :=
  3*tags x+4+1+SegmentCSR.work (prepare x)+4*x.2.2.1.length+9

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  have hf := AccTable.plan_cost (summed x).2
  have hl := SegmentCSR.output_length (prepare x)
  change (summed x).2.length = x.2.2.1.length at hl
  change AccTable.plan.cost (summed x).2 ≤ 4*(summed x).2.length+7 at hf
  rw [hl] at hf
  change (tags x+1+(2*tags x+3)+1)+SegmentCSR.plan.cost (prepare x)+
    (1+AccTable.plan.cost (summed x).2+1) ≤ _
  rw [SegmentCSR.plan_cost]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by
  refine ⟨⟨400,3,fun x => ?_⟩⟩
  let T := Formalgo.Lib.IR.inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hcap := (WordMetric.nat_iff _ _).mp hx.1
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have ht : tags x ≤ 2*T+1 := by
    have hlen := ((WordMetric.list_iff _ _).mp hy.1).1
    change 2*x.2.1.length+1≤2*T+1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hlen.trans (by unfold T; omega))) _
  have hr : x.2.2.1.length≤T := ((WordMetric.list_iff _ _).mp hz.1).1.trans (by unfold T; omega)
  have hp : x.2.2.2.length≤T := ((WordMetric.list_iff _ _).mp hz.2).1.trans (by unfold T; omega)
  have hv := (SegmentCSR.volume_le x.2.2).trans (Nat.mul_le_mul hr hp)
  have hmax : Guard.cap x.1 ≤ T := max_le (by omega) (hcap.trans (by unfold T; omega))
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+8 ≤ 100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+8 ≤ _
    omega
  have hfee' : Guard.work (x.1,0,zero,zero)+4 ≤ 100*T := by omega
  unfold work
  rw [SegmentCSR.work_eq]
  change 3*tags x+4+1+
    (4*x.2.2.1.length+10+SegmentCSR.volume x.2.2*(Guard.work (x.1,0,zero,zero)+4)+
      x.2.2.1.length*(Guard.work (x.1,0,zero,zero)+8))+4*x.2.2.1.length+9 ≤ _
  calc
    _ ≤ 3*(2*T+1)+4+1+(4*T+10+T*T*(100*T)+T*(100*T))+4*T+9 := by gcongr
    _ ≤ _ := by
      have hpow : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow1 : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 1≤T by omega) (by decide : 1≤3)
      have hpow0 : 1 ≤ T^3 := Nat.pow_pos (by omega)
      change _ ≤ 400*T^3
      nlinarith

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) SegmentCSR.cachedTree)
    (.thenDo (.thenDo (.infer _) (AccTable.cachedTree.first CSR)) (.infer _))

set_option maxHeartbeats 8000000 in
-- Compose the tag projection, cached segmented reduction and flag extraction.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.CutWidthBatch
