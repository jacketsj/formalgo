import Engine.FixedGridCoordinateBounds
import Engine.FixedGridFlatTrialMetric

/-!
# Selected work depends only on live coordinate numerators

The maintained dot caches and sampler masses are not evaluated to
choose the selected transition's work estimate. Use the proved
coordinate invariant and immutable scalar caps. This makes the cost
bound valid uniformly over raw flat-tape trajectories.
-/

namespace Engine.FixedGrid.Storage

open Formalgo Formalgo.Lib.IR MachineKit.Control Engine.WordMetric

private theorem fitFst {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a, b)) : Fits C a :=
  (prod_iff C a b).mp h |>.1

private theorem fitSnd {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a, b)) : Fits C b :=
  (prod_iff C a b).mp h |>.2

private theorem logBound {b m : Nat} (h : m ≤ 2 ^ b) : m.log2 ≤ b := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) b)

private theorem sumLog_bound {b a c d : Nat} (ha : a ≤ 2 ^ b) (hc : c ≤ 2 ^ b) (hd : d ≤ 2 ^ b) :
    (a+c+d).log2 ≤ b+2 := by
  apply logBound
  rw [pow_add]
  omega

theorem selectedWork_le_coordinate_bits (x : SelectedInput) {b : Nat}
    (hp : Fits (2^b) x.2.1) (ht : CoordinatesWithin (2^b) x.2.2.2.1.1) :
    selectedWork x ≤
      rowCount x.1 (selectedBlock x)*(12*b+93+4*(x.2.2.1.2.2.1+1))+
      (x.2.1.2.2.2.2.2.2.2.2+1)*(12*b+31)+14*b+130+6*(x.2.2.1.2.2.1+1) := by
  let C := (2 : Nat)^b
  let p := x.2.1
  let t := x.2.2.2.1.1
  let a := x.2.2.1
  let m := rowCount x.1 (selectedBlock x)
  let bis := p.2.2.2.2.2.2.2.2
  let y := selectedPriceInput x
  let z := gather (blockRequest x)
  have hs : p.1≤C := (nat_iff _ _).mp (fitFst hp)
  have hpc : p.2.2.1≤C := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd hp)))
  have hnc : p.2.2.2.1≤C := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd (fitSnd hp))))
  have hcap : p.2.2.2.2.2.1≤C := (nat_iff _ _).mp
    (fitFst (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hp))))))
  have hr := ht.readPrimal (blockCoordinate x)
  have hv := ht.readPrice x.2.2.2.2
  have hlogR : ((Storage.read t.1 (blockCoordinate x)).1+
      (Storage.read t.1 (blockCoordinate x)).2+p.1).log2 ≤ b+2 := by
    apply logBound
    rw [pow_add]
    change (Storage.read t.1 (blockCoordinate x)).1 +
      (Storage.read t.1 (blockCoordinate x)).2 ≤ C at hr
    omega
  have hlogV : ((Storage.read t.2.1 x.2.2.2.2).1.1+
      (Storage.read t.2.1 x.2.2.2.2).1.2+p.1).log2 ≤ b+2 := by
    apply logBound
    rw [pow_add]
    change (Storage.read t.2.1 x.2.2.2.2).1.1 +
      (Storage.read t.2.1 x.2.2.2.2).1.2 ≤ C at hv
    omega
  have hlogP := logBound hpc
  have hlogCap := logBound hcap
  have hlogN : (2*p.2.2.2.1+p.1).log2 ≤ b+2 := by
    rw [two_mul]
    exact sumLog_bound hnc hnc hs
  have hrootPow : 2*p.1*p.1*p.2.2.2.2.2.1+p.1*p.2.2.2.2.2.1+p.1 ≤ 2^(3*b+2) := by
    have hC : 0<C := by positivity
    calc
      _ ≤ 2*C*C*C+C*C+C := by gcongr
      _ ≤ 4*C^3 := by
        have h₂ : C^2≤C^3 := Nat.pow_le_pow_right hC (by decide)
        have h₁ : C≤C^3 := by simpa using Nat.pow_le_pow_right hC (show 1≤3 by decide)
        nlinarith
      _ = _ := by unfold C; rw [Nat.mul_comm 3 b,pow_add,pow_mul]; ring
  have hlogRoot := logBound hrootPow
  have hrow : m*(4*(2*p.2.2.2.1+p.1).log2+2*(p.2.2.1.log2+1)+22) ≤ m*(6*b+32) :=
    Nat.mul_le_mul_left m (by omega)
  have hbis :
      (bis+1)*(4*(2*p.1*p.1*p.2.2.2.2.2.1+p.1*p.2.2.2.2.2.1+p.1).log2+23) ≤
        (bis+1)*(12*b+31) := Nat.mul_le_mul_left _ (by omega)
  have hlen : z.1.length=m := gather_length _
  have hb : BlockTransition.work z ≤ m*(12*b+66)+8*b+61+(bis+1)*(12*b+31) := by
    unfold BlockTransition.work
    rw [hlen]
    change 2*m+5+(m*(4*(2*p.2.2.2.1+p.1).log2+2*(p.2.2.1.log2+1)+22)+
      Price.hWork p.1 (Storage.read t.1 (blockCoordinate x))+11+
      4*(p.2.2.2.2.2.1.log2+1)+9+
      (bis+1)*(4*(2*p.1*p.1*p.2.2.2.2.2.1+p.1*p.2.2.2.2.2.1+p.1).log2+23)+7)+
      1+m*(4*(2*p.2.2.2.1+p.1).log2+2*(p.2.2.1.log2+1)+22)+4+3≤_
    unfold Price.hWork
    rw [show m*(12*b+66)=2*(m*(6*b+32))+2*m by ring]
    omega
  have hvfee : Updates.priceWork y ≤ 6*b+29 := by
    change Price.hWork p.1 (Storage.read t.2.1 x.2.2.2.2).1+
      2*(p.2.2.1.log2+1)+8+2≤_
    unfold Price.hWork
    omega
  have hbs : blockStepWork x ≤
      m*(12*b+93+4*(a.2.2.1+1))+(bis+1)*(12*b+31)+8*b+82+2*(a.2.2.1+1) := by
    change (8*m+7)+BlockTransition.work z+2*(a.2.2.1+1)+12+m*(priceWriteWork a+4)+2≤_
    rw [show m*(12*b+93+4*(a.2.2.1+1)) =
      m*(12*b+66)+8*m+m*(priceWriteWork a+4) by unfold priceWriteWork; ring]
    omega
  have hps : priceStepWork x ≤ 6*b+46+4*(a.2.2.1+1) := by
    change Updates.priceWork y+priceWriteWork a+2≤_
    unfold priceWriteWork
    omega
  unfold selectedWork
  change max (priceStepWork x) (blockStepWork x)+2≤
    m*(12*b+93+4*(a.2.2.1+1))+(bis+1)*(12*b+31)+14*b+130+6*(a.2.2.1+1)
  omega


end Engine.FixedGrid.Storage
