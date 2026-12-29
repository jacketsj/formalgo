import Engine.FixedGridBlockSolve
import Engine.WordMetric

/-! Physical code length and operation budget of the composed sparse
block response. Each supported row has nine integer words, including
the two cached column summaries. Work is linear in the support size
times a word logarithm, plus the bounded scalar bisection. -/

namespace Engine.FixedGrid.BlockSolve
open Formalgo Formalgo.Lib.IR MachineKit

@[simp] theorem code_length (x : Input) :
    (Code.encode (Value := Nat) x).length = 9 * x.1.1.length + 18 := by
  change ((Code.encode (Value := Nat) x.1.1 ++ Code.encode (Value := Nat) x.1.2) ++
    Code.encode (Value := Nat) x.2).length = _
  rw [List.length_append,List.length_append]
  change (Code.encode (Value := Nat) x.1.1).length + 17 = _
  change (x.1.1.length :: x.1.1.flatMap (Code.encode (Value := Nat))).length + 17 = _
  simp only [List.length_cons,List.length_flatMap]
  have h : ∀ r : BlockData.Row, (Code.encode (Value := Nat) r).length = 9 := fun _ => rfl
  simp only [h,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  omega

private theorem log_bound {n b : Nat} (h : n ≤ 2 ^ b) : n.log2 ≤ b := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) b)

private theorem fit_fst {A B : Type} [Code A Nat] [Code B Nat]
    {cap : Nat} {a : A} {b : B} (h : WordMetric.Fits cap (a, b)) : WordMetric.Fits cap a :=
  (WordMetric.prod_iff cap a b).1 h |>.1
private theorem fit_snd {A B : Type} [Code A Nat] [Code B Nat]
    {cap : Nat} {a : A} {b : B} (h : WordMetric.Fits cap (a, b)) : WordMetric.Fits cap b :=
  (WordMetric.prod_iff cap a b).1 h |>.2

/-- Full budget including input words, in terms of the input metric's
bit bound. No assumption is made about the validity of the cached data
or numerical coefficients. -/
theorem work_le_bits (x : Input) {b : Nat} (h : inputMetric x ≤ 2 ^ b) :
    Control.total work x ≤ x.1.1.length * (6 * b + 41) + 8 * b + 67 + (x.2.2.2.2.2.2 + 1) * (12 * b + 31) := by
  let A := (2 : Nat) ^ b
  have hA : 0 < A := by positivity
  have hf : WordMetric.Fits A x := fun w hw => (le_inputMetric x hw).trans h
  have hblock := fit_fst hf
  have hparams := fit_snd hblock
  have hhead := fit_fst hparams
  have hcappair := fit_snd hparams
  have hS : (BlockData.baseHeader x.1).1 ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst hhead)
  have hP : BlockData.priceCap x.1 ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst hcappair)
  have hNum : BlockData.numeratorCap x.1 ≤ A := (WordMetric.nat_iff _ _).1 (fit_snd hcappair)
  have hbase := fit_fst (fit_snd hhead)
  have hv1 : (BlockData.baseHeader x.1).2.1.1 ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst hbase)
  have hv2 : (BlockData.baseHeader x.1).2.1.2 ≤ A := (WordMetric.nat_iff _ _).1 (fit_snd hbase)
  have hRoot : x.2.2.2.1 ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst (fit_snd (fit_snd (fit_snd hf))))
  have hcapLog := log_bound hP
  have hnLog : (2 * BlockData.numeratorCap x.1 + (BlockData.baseHeader x.1).1).log2 ≤ b + 2 := by
    apply log_bound
    change _ ≤ (2 : Nat) ^ (b + 2)
    rw [pow_add]
    omega
  have hvLog : ((BlockData.baseHeader x.1).2.1.1 + (BlockData.baseHeader x.1).2.1.2+
      (BlockData.baseHeader x.1).1).log2 ≤ b + 2 := by
    apply log_bound
    change _ ≤ (2 : Nat) ^ (b + 2)
    rw [pow_add]
    omega
  have hfee : BlockData.fee x.1 ≤ 6 * b + 29 := by unfold BlockData.fee; omega
  have hhWork : Price.hWork (BlockData.baseHeader x.1).1 (BlockData.baseHeader x.1).2.1 ≤ 4 * b + 17 := by
    unfold Price.hWork
    omega
  have hresponse : BlockData.responseWork x.1 ≤ x.1.1.length * (6 * b + 32) + 4 * b + 26 := by
    have ht := Nat.mul_le_mul_left x.1.1.length (Nat.add_le_add_right hfee 3)
    have heq : 6 * b + 29 + 3 = 6 * b + 32 := by omega
    rw [heq] at ht
    unfold BlockData.responseWork
    omega
  have hRootLog := log_bound hRoot
  let s := (BlockData.baseHeader x.1).1
  let cap := x.2.2.2.1
  have hrootPow : 2 * s * s * cap + s * cap + s ≤ 2 ^ (3 * b + 2) := by
    calc
      _ ≤ 2 * A * A * A + A * A + A := by gcongr
      _ ≤ 4 * A ^ 3 := by
        have h₂ : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right hA (by decide)
        have h₁ : A ≤ A ^ 3 := by simpa using Nat.pow_le_pow_right hA (show 1 ≤ 3 by decide)
        nlinarith
      _ = _ := by unfold A; rw [Nat.mul_comm 3 b,pow_add,pow_mul]; ring
  have hrlog := log_bound hrootPow
  let n := x.2.2.2.2.2.2
  have hterm : (n + 1) * (4 * (2 * s * s * cap + s * cap + s).log2 + 23) ≤ (n + 1) * (12 * b + 31) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold Control.total Control.words
  rw [code_length]
  change BlockData.responseWork x.1 + 2 + 4 * (cap.log2 + 1) + 9 +
    (n + 1) * (4 * (2 * s * s * cap + s * cap + s).log2 + 23) + 7 + (9 * x.1.1.length + 18) + 1 ≤ _
  change cap.log2 ≤ b at hRootLog
  change _ ≤ x.1.1.length * (6 * b + 41) + 8*b + 67 + (n+1)*(12*b+31)
  rw [show x.1.1.length * (6 * b + 41) = x.1.1.length * (6*b+32) + 9*x.1.1.length by ring]
  omega

end Engine.FixedGrid.BlockSolve
