import BlockFlow.Impl.BuildWords.BalanceBatch

/-! The complete batch of balance residual rows uses the shared graph
arrays and one result array. The nested checked invariant controls both
row iterations without requiring their mathematical prefixes as input. -/

namespace BlockFlow.Impl.BuildWords.BalanceBatch
open Engine.RationalWords MachineKit.Control

open Formalgo.Lib.IR

/-- Use a coarse polynomial only for the target word-size selector.
The exposed work theorem still charges the actual incidence volume. -/
instance : Growth buildWork := by
  refine ⟨⟨256, 3, fun x => ?_⟩⟩
  let T := inputMetric x + 2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (Engine.WordMetric.prod_iff (inputMetric x) x.1 x.2).mp
    (Engine.WordMetric.fits_metric x)
  have hcap := (Engine.WordMetric.nat_iff _ _).mp hx.1
  have hy := (Engine.WordMetric.prod_iff (inputMetric x) x.2.1 x.2.2).mp hx.2
  have hg := (Engine.WordMetric.prod_iff (inputMetric x) x.2.1.1 x.2.1.2).mp hy.1
  have hk := (Engine.WordMetric.list_iff _ _).mp hg.2 |>.1
  have hr := (Engine.WordMetric.prod_iff (inputMetric x) x.2.2.1 x.2.2.2).mp hy.2
  have hc := (Engine.WordMetric.nat_iff _ _).mp hr.1
  have hc' : x.2.2.1 ≤ T := by unfold T; omega
  have hk' : x.2.1.2.length ≤ T := by unfold T; omega
  have hmax : Guard.cap x.1 ≤ T := by unfold Guard.cap T; omega
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+8 ≤ 100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+8 ≤ _
    omega
  have hv := (volume_le (allocated x)).trans (Nat.mul_le_mul hc' hk')
  have hpow : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow1 : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 1 ≤ T by omega) (by decide : 1≤3)
  have hpow0 : 1 ≤ T^3 := Nat.pow_pos (by omega)
  rw [buildWork,work_eq]
  change x.2.2.1 + 1 + (RowBatch.volume Balance.size view (allocated x) *
    (Guard.work (x.1,0,zero,zero)+4) + x.2.2.1 * (Guard.work (x.1,0,zero,zero)+8) + 3) ≤ 256*T^3
  calc
    _ ≤ T+1+(T*T*(100*T)+T*(100*T)+3) := by
      have hfee' : Guard.work (x.1,0,zero,zero)+4 ≤ 100*T := by omega
      gcongr
    _ ≤ _ := by nlinarith

attribute [charge_atom] buildWork

noncomputable def tree : InvariantProgram buildPlan.kernel :=
  .thenDo (.infer _) (RowBatch.tree Balance.size Balance.term view restore post (fun _ _ => rfl))

set_option maxHeartbeats 20000000 in
-- The row region is nested in the allocated outer result frame.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- Lower the retained rational row region, lifted into the allocated result frame.
noncomputable def code := compile_invariant_region(tree)

noncomputable def cachedTree : InvariantProgram buildPlan.kernel := .cached code tree

theorem solves : buildPlan.kernel.Solves (fun x y => y = build x) buildWork := buildPlan.correct

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.BalanceBatch
