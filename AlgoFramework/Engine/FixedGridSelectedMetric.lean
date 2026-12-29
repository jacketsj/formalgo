import Engine.FixedGridSelectedStep
import Engine.WordMetric
import MachineKit.Growth

/-!
# Uniform selected-step work

The cost of a selected block depends on its support count and the
public arithmetic budgets, plus logarithms of the grid, primal
numerator and scalar caps. These values are primitive stored words.
No metric bound on a precomputed coefficient or root is assumed.
The current price logarithm is bounded in the same way.
-/

namespace Engine.FixedGrid.Storage

open Formalgo Formalgo.Lib.IR MachineKit.Control
open Engine.WordMetric

private theorem fitFst {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a, b)) : Fits C a :=
  (prod_iff C a b).mp h |>.1

private theorem fitSnd {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a, b)) : Fits C b :=
  (prod_iff C a b).mp h |>.2

private theorem fitRead {A : Type} [Code A Nat] [Inhabited A] {C : Nat}
    {xs : List A} (h : Fits C xs) (hzero : Fits C (default : A)) (i : Nat) :
    Fits C (Storage.read xs i) := by
  unfold Storage.read Engine.Coordinates.read
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact (list_iff C xs).mp h |>.2 _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : xs.length ≤ i)]
    exact hzero

private theorem partsZero (C : Nat) : Fits C (default : Parts) :=
  prod (nat (Nat.zero_le C)) (nat (Nat.zero_le C))

private theorem cacheZero (C : Nat) : Fits C (default : ColumnState) :=
  prod (partsZero C) (prod (partsZero C) (nat (Nat.zero_le C)))

private theorem logBound {b m : Nat} (h : m ≤ 2 ^ b) : m.log2 ≤ b := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) b)

private theorem sumLog_bound {b a c d : Nat} (ha : a ≤ 2 ^ b) (hc : c ≤ 2 ^ b) (hd : d ≤ 2 ^ b) :
    (a+c+d).log2 ≤ b+2 := by
  apply logBound
  rw [pow_add]
  omega

/-- The selected support count is bounded by the physical coefficient
table length, even for a malformed header. -/
theorem rowCount_le_length (s : Static) (i : Nat) : rowCount s i ≤ s.2.1.length := by
  unfold rowCount
  exact (min_le_right _ _).trans (Nat.sub_le _ _)

/-- Upper bound on the internal work for one selected option, in terms
of a metric-bit bound and the actual selected support count. -/
theorem selectedWork_le_bits (x : SelectedInput) {b : Nat} (hx : inputMetric x ≤ 2 ^ b) :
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
  have hfit : Fits C x := fun w hw => (le_inputMetric x hw).trans hx
  have hp : Fits C p := fitFst (fitSnd hfit)
  have ht : Fits C t := fitFst (fitFst (fitSnd (fitSnd (fitSnd hfit))))
  have hs : p.1≤C := (nat_iff _ _).mp (fitFst hp)
  have hpc : p.2.2.1≤C := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd hp)))
  have hnc : p.2.2.2.1≤C := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd (fitSnd hp))))
  have hcap : p.2.2.2.2.2.1≤C := (nat_iff _ _).mp
    (fitFst (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hp))))))
  have hr := fitRead (fitFst ht) (partsZero C) (blockCoordinate x)
  have hv := fitFst (fitRead (fitFst (fitSnd ht)) (cacheZero C) x.2.2.2.2)
  have hr1 := (nat_iff _ _).mp (fitFst hr)
  have hr2 := (nat_iff _ _).mp (fitSnd hr)
  have hv1 := (nat_iff _ _).mp (fitFst hv)
  have hv2 := (nat_iff _ _).mp (fitSnd hv)
  have hlogR : ((Storage.read t.1 (blockCoordinate x)).1+
      (Storage.read t.1 (blockCoordinate x)).2+p.1).log2 ≤ b+2 := sumLog_bound hr1 hr2 hs
  have hlogV : ((Storage.read t.2.1 x.2.2.2.2).1.1+
      (Storage.read t.2.1 x.2.2.2.2).1.2+p.1).log2 ≤ b+2 := sumLog_bound hv1 hv2 hs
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

/-- A coarser polynomial envelope is only used to discharge the
machine publisher's existence of a word-size bound; the precise
selected-work expression remains the time bound of the theorem. -/
instance selectedWorkGrowth : Growth selectedWork := by
  refine ⟨⟨400,2,fun x => ?_⟩⟩
  let M := inputMetric x+2
  let b := (inputMetric x).log2+1
  let h := x.2.2.1.2.2.1
  let bis := x.2.1.2.2.2.2.2.2.2.2
  let m := rowCount x.1 (selectedBlock x)
  have hf := fits_metric x
  have hdata := fitFst hf
  have hs := fitFst (fitSnd (fitSnd hf))
  have hp := fitFst (fitSnd hf)
  have hlen := (list_iff (inputMetric x) x.1.2.1).mp (fitFst (fitSnd hdata)) |>.1
  have hm : m≤M := (rowCount_le_length _ _).trans (hlen.trans (Nat.le_add_right _ _))
  have hh : h+1≤M := by
    have hh : h ≤ inputMetric x := (nat_iff _ _).mp (fitFst (fitSnd (fitSnd hs)))
    unfold M
    omega
  have hbis : bis+1≤M := by
    have hb : bis ≤ inputMetric x := (nat_iff _ _).mp
      (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd (fitSnd hp))))))))
    unfold M
    omega
  have hb : b≤M := by
    unfold b M
    have := Nat.log2_le_self (inputMetric x)
    omega
  have he : selectedWork x ≤ m*(12*b+93+4*(h+1))+(bis+1)*(12*b+31)+14*b+130+6*(h+1) :=
    selectedWork_le_bits x (by
      unfold b
      rw [Nat.log2_eq_log_two]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (inputMetric x)).le)
  calc
    selectedWork x ≤ _ := he
    _ ≤ M*(12*M+93+4*M)+M*(12*M+31)+14*M+130+6*M := by gcongr
    _ ≤ 400*M^2 := by
      have hM : 2≤M := by unfold M; omega
      have hM' : M≤M^2 := by
        simpa [pow_two] using Nat.le_mul_of_pos_left M (by omega : 0<M)
      nlinarith
end Engine.FixedGrid.Storage
