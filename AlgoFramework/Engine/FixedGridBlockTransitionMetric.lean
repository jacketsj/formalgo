import Engine.FixedGridBlockTransition
import Engine.WordMetric

/-! Metric and word-work account for the composed selected block. Each
row includes the two additional write fields (column index and fixed
coefficient sum), so the full input code pays eleven words per row. -/

namespace Engine.FixedGrid.BlockTransition
open Formalgo Formalgo.Lib.IR MachineKit

@[simp] theorem code_length (x : Input) : (Code.encode (Value := Nat) x).length=11*x.1.length+18 := by
  change (Code.encode (Value := Nat) x.1 ++ Code.encode (Value := Nat) x.2).length = _
  rw [List.length_append]
  change (x.1.length :: x.1.flatMap (Code.encode (Value := Nat))).length+17 = _
  simp only [List.length_cons,List.length_flatMap]
  have h : ∀ r : Updates.Row, (Code.encode (Value := Nat) r).length=11 := fun _ => rfl
  simp only [h,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.cast_id]
  omega

private theorem log_bound {n b : Nat} (h : n ≤ 2^b) : n.log2 ≤ b := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) b)

private theorem fit_fst {X Y : Type} [Code X Nat] [Code Y Nat]
    {cap : Nat} {x : X} {y : Y} (h : WordMetric.Fits cap (x,y)) : WordMetric.Fits cap x :=
  (WordMetric.prod_iff cap x y).1 h |>.1
private theorem fit_snd {X Y : Type} [Code X Nat] [Code Y Nat]
    {cap : Nat} {x : X} {y : Y} (h : WordMetric.Fits cap (x,y)) : WordMetric.Fits cap y :=
  (WordMetric.prod_iff cap x y).1 h |>.2

/-- Work including input words; n support entries cost O(n b) and
scalar search costs O(nBis b), in the public metric-bit parameter. -/
theorem work_le_bits (x : Input) {b : Nat} (h : inputMetric x ≤ 2^b) :
    Control.total work x  ≤  x.1.length*(12*b+77)+8*b+80+
      (x.2.2.2.2.2.2.2.2.2+1)*(12*b+31) := by
  let A := (2 : Nat)^b
  let a := x.2
  let S := a.1.1
  let pc := a.2.1
  let nc := a.2.2.1
  let cap := a.2.2.2.2.2.1
  let bis := a.2.2.2.2.2.2.2.2
  have hA : 0<A := by positivity
  have hf : WordMetric.Fits A x := fun w hw => (le_inputMetric x hw).trans h
  have hc : WordMetric.Fits A a := (WordMetric.prod_iff A x.1 a).1 hf |>.2
  have hhead := fit_fst hc
  have hbase := fit_fst (fit_snd hhead)
  have hS : S ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst hhead)
  have hv1 : a.1.2.1.1 ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst hbase)
  have hv2 : a.1.2.1.2 ≤ A := (WordMetric.nat_iff _ _).1 (fit_snd hbase)
  have hpc : pc ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst (fit_snd hc))
  have hnc : nc ≤ A := (WordMetric.nat_iff _ _).1 (fit_fst (fit_snd (fit_snd hc)))
  have hcap : cap ≤ A := (WordMetric.nat_iff _ _).1
    (fit_fst (fit_snd (fit_snd (fit_snd (fit_snd (fit_snd hc))))))
  have hlogP := log_bound hpc
  have hlogCap := log_bound hcap
  have hlogN : (2*nc+S).log2 ≤ b+2 := by
    apply log_bound
    rw [pow_add]
    omega
  have hlogV : (a.1.2.1.1+a.1.2.1.2+S).log2 ≤ b+2 := by
    apply log_bound
    rw [pow_add]
    omega
  have hfee : 4*(2*nc+S).log2+2*(pc.log2+1)+22 ≤ 6*b+32 := by omega
  have hH : Price.hWork S a.1.2.1 ≤ 4*b+17 := by unfold Price.hWork; omega
  have hrootPow : 2*S*S*cap+S*cap+S ≤ 2^(3*b+2) := by
    calc
      _  ≤  2*A*A*A+A*A+A := by gcongr
      _  ≤  4*A^3 := by
        have h₂ : A^2 ≤ A^3 := Nat.pow_le_pow_right hA (by decide)
        have h₁ : A ≤ A^3 := by simpa using Nat.pow_le_pow_right hA (show 1 ≤ 3 by decide)
        nlinarith
      _ = _ := by unfold A; rw [Nat.mul_comm 3 b,pow_add,pow_mul]; ring
  have hlRoot := log_bound hrootPow
  have hterm : (bis+1)*(4*(2*S*S*cap+S*cap+S).log2+23)  ≤  (bis+1)*(12*b+31) :=
    Nat.mul_le_mul_left _ (by omega)
  have hrow := Nat.mul_le_mul_left x.1.length hfee
  unfold Control.total Control.words
  rw [code_length]
  change 2*x.1.length+5 + (x.1.length*(4*(2*nc+S).log2+2*(pc.log2+1)+22) +
    Price.hWork S a.1.2.1 + 11 + 4*(cap.log2+1)+9+
    (bis+1)*(4*(2*S*S*cap+S*cap+S).log2+23)+7)+1+
    x.1.length*(4*(2*nc+S).log2+2*(pc.log2+1)+22)+4+3+
    (11*x.1.length+18)+1  ≤  x.1.length*(12*b+77)+8*b+80+(bis+1)*(12*b+31)
  rw [show x.1.length*(12*b+77)=2*(x.1.length*(6*b+32))+13*x.1.length by ring]
  omega

end Engine.FixedGrid.BlockTransition
