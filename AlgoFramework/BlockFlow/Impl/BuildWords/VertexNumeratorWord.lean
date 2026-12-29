import BlockFlow.Impl.BuildWords.VertexNumerator

/-! Checked physical region for the shared split-vertex residual table. -/

namespace BlockFlow.Impl.BuildWords.VertexNumerator
open Engine Engine.RationalWords MachineKit.Control Formalgo.Lib.IR

instance : Growth work := by
  refine ⟨⟨600,3,fun x => ?_⟩⟩
  let T := inputMetric x+2
  have hT : 2 ≤ T := by unfold T; omega
  have hx := (WordMetric.prod_iff _ _ _).mp (WordMetric.fits_metric x)
  have hcap := (WordMetric.nat_iff _ _).mp hx.1
  have hy := (WordMetric.prod_iff _ _ _).mp hx.2
  have hz := (WordMetric.prod_iff _ _ _).mp hy.2
  have hb := ((WordMetric.list_iff _ _).mp hy.1).1
  have he := ((WordMetric.list_iff _ _).mp hz.1).1
  have hcsr := (WordMetric.prod_iff _ _ _).mp hz.2
  have hinc := ((WordMetric.list_iff _ _).mp hcsr.2).1
  have hc : count x ≤ 2*T := by
    change x.2.1.length + x.2.2.1.length ≤ 2*T
    exact (Nat.add_le_add hb he).trans (by unfold T; omega)
  have hp : x.2.2.2.2.length ≤ T := hinc.trans (by unfold T; omega)
  have hv := RowBatch.volume_le size view (RowBatch.allocated (prepare x)) x.2.2.2.2.length
    (fun i => (min_le_right _ _).trans (Nat.sub_le _ _))
  have hv' : RowBatch.volume size view (RowBatch.allocated (prepare x)) ≤ (2*T)*T :=
    (show _ ≤ count x*x.2.2.2.2.length from hv).trans (Nat.mul_le_mul hc hp)
  have hmax : Guard.cap x.1 ≤ T := by unfold Guard.cap T; omega
  have hlog := (Nat.log2_le_self (Guard.cap x.1)).trans hmax
  have hfee : Guard.work (x.1,0,zero,zero)+8 ≤ 100*T := by
    change 24*((Guard.cap x.1).log2+1)+71+8 ≤ _
    omega
  unfold work RowBatch.buildWork
  rw [RowBatch.work_eq]
  change 3*count x+6+(count x+1+(RowBatch.volume size view (RowBatch.allocated (prepare x))*
    (Guard.work (x.1,0,zero,zero)+4)+count x*(Guard.work (x.1,0,zero,zero)+8)+3)) ≤ _
  have hfee' : Guard.work (x.1,0,zero,zero)+4 ≤ 100*T := by omega
  calc
    _ ≤ 3*(2*T)+6+(2*T+1+((2*T)*T*(100*T)+(2*T)*(100*T)+3)) := by gcongr
    _ ≤ _ := by
      have hpow : T^2 ≤ T^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow1 : T ≤ T^3 := by simpa using Nat.pow_le_pow_right (show 1 ≤ T by omega) (by decide : 1≤3)
      have hpow0 : 1 ≤ T^3 := Nat.pow_pos (by omega)
      change _ ≤ 600*T^3
      nlinarith

noncomputable def coreTree : InvariantProgram core.kernel :=
  RowBatch.buildTree size term view restore post (fun _ _ => rfl)

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer _) coreTree) (.infer _)

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
-- The guarded reductions run inside the checked row traversal.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.BuildWords.VertexNumerator
