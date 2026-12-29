import BlockFlow.Impl.BuildWords.BuilderTotalCost

/-! Replace the logarithmic fees by public bit bounds. These are
word-RAM operations from the actual guarded arithmetic and sparse
radix sorts. The public power-of-two bound on source volume only
controls address/key width, independently of the arithmetic cap. -/
namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open MachineKit.Control

variable {n₀ m₀ J L K P D W V C₀ : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

private theorem log2_pow_le {v b : Nat} (h : v≤2^b) : v.log2≤b := by
  rw [Nat.log2_eq_log_two,← (Nat.log2_two_pow (n := b)),Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem scalarFee_bits_le {a c : Nat} (h : c≤2^a) : scalarFee c≤200*(a+1) := by
  have hm : Guard.cap c≤2^a := max_le (Nat.pow_pos (by decide)) h
  have hl := log2_pow_le hm
  change 24*((Guard.cap c).log2+1)+71+100≤_
  omega

theorem familyLog_bits_le {b : Nat} (h : sourceSpan x≤2^b) : familyLog x≤2*b+1 := by
  have h₁ : L≤2^b := le_trans (by unfold sourceSpan; omega : L ≤ sourceSpan x) h
  have h₂ : n₀+m₀+1≤2^b := le_trans (by unfold sourceSpan; omega : n₀+m₀+1 ≤ sourceSpan x) h
  have hp : L*(n₀+m₀+1)≤2^(2*b) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul h₁ h₂
  have hl := log2_pow_le hp
  unfold familyLog
  omega

theorem sortLog_bits_le {b : Nat} (h : sourceSpan x≤2^b) : sortLog x≤3*b+4 := by
  have h₁ : L+J+1≤2^b := le_trans (by unfold sourceSpan; omega : L+J+1 ≤ sourceSpan x) h
  have hr : m₀+(m₀+K)+1≤2*sourceSpan x := by unfold sourceSpan; omega
  have h₂ : m₀+(m₀+K)+1≤2^(b+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact hr.trans (Nat.mul_le_mul_left 2 h)
  have hspan : 1 ≤ sourceSpan x := by unfold sourceSpan; omega
  have h₃ : (RecordSpecs.entries x).length+1≤2^(b+2) := by
    have ht := entries_length_le x
    rw [pow_add]
    exact (show (RecordSpecs.entries x).length+1 ≤ sourceSpan x*4 by omega).trans
      (Nat.mul_le_mul_right 4 h)
  have hp : (L+J+1)*(m₀+(m₀+K)+1)*((RecordSpecs.entries x).length+1)≤2^(3*b+3) := by
    calc
      _ ≤ 2^b*2^(b+1)*2^(b+2) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
      _ = 2^(3*b+3) := by rw [← pow_add,← pow_add]; congr 1; omega
  have hl := log2_pow_le hp
  unfold sortLog
  omega

set_option synthInstance.maxSize 16384 in
set_option maxRecDepth 8192 in
/-- The full actual machine charge is linear in the sparse input volume
times the sum of public arithmetic and address exponents. -/
theorem total_pack_bits_le (h : BuildRat.SourceWidth x P D W)
    (hi : ∀ v, (x.inc v).length≤2^W) (hj : ∀ j, (x.members j).length≤2^W)
    (hg : ∀ j, x.groupSize j≤2^W) (hcap : Build.capacity x≤2^V)
    (hc : SufficientCap W V C₀) {a b : Nat} (hA : C₀≤2^a)
    (hB : sourceSpan x≤2^b) :
    total work (pack x C₀) ≤ 400000*sourceSpan x*(a+b+1) := by
  have hfee := scalarFee_bits_le hA
  have hfam := familyLog_bits_le x hB
  have hsort := sortLog_bits_le x hB
  have hprice : scalarFee C₀+familyLog x+sortLog x≤250*(a+b+1) := by omega
  calc
    _ ≤ 1600*sourceSpan x*(scalarFee C₀+familyLog x+sortLog x) := total_pack_le x h hi hj hg hcap hc
    _ ≤ 1600*sourceSpan x*(250*(a+b+1)) := Nat.mul_le_mul_left _ hprice
    _ = _ := by ring

end BlockFlow.Impl.BuildWords.BuilderFrame
