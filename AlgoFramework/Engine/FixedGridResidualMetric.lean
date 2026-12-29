import Engine.FixedGridResidualCheck
import Engine.WordMetric
import MachineKit.Growth

/-!
# Work and metric of the finite residual scan

The work is linear in the number of price and block records times
a word logarithm, with an additional indexed visit for each supported
coefficient. On malformed inputs the row clamp bounds every requested
interval by the entire stored coefficient table.
-/

namespace Engine.FixedGrid.Residual
open Formalgo Formalgo.Lib.IR MachineKit.Control Engine.WordMetric Engine.FixedGrid.Storage

private theorem fitFst {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a,b)) : Fits C a :=
  (prod_iff C a b).mp h |>.1

private theorem fitSnd {A B : Type} [Code A Nat] [Code B Nat]
    {C : Nat} {a : A} {b : B} (h : Fits C (a,b)) : Fits C b :=
  (prod_iff C a b).mp h |>.2

private theorem fitRead {A : Type} [Code A Nat] [Inhabited A] {C : Nat}
    {xs : List A} (h : Fits C xs) (hz : Fits C (default : A)) (i : Nat) :
    Fits C (Storage.read xs i) := by
  unfold Storage.read Engine.Coordinates.read
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact (list_iff C xs).mp h |>.2 _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : xs.length ≤ i)]
    exact hz

private theorem partsZero (C : Nat) : Fits C (default : Parts) :=
  prod (nat (Nat.zero_le C)) (nat (Nat.zero_le C))

private theorem colZero (C : Nat) : Fits C (default : ColumnState) :=
  prod (partsZero C) (prod (partsZero C) (nat (Nat.zero_le C)))

private theorem hWork_le {n : Nat} {p : Parts} {b : Nat}
    (hn : n ≤ 2^b) (hp : Fits (2^b) p) : Price.hWork n p ≤ 4*b+17 := by
  have h₁ := (nat_iff _ _).mp (fitFst hp)
  have h₂ := (nat_iff _ _).mp (fitSnd hp)
  have h : p.1+p.2+n ≤ 2^(b+2) := by rw [pow_add]; omega
  have hl : (p.1+p.2+n).log2 ≤ b+2 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)
  unfold Price.hWork
  omega

theorem priceFee_le {x : CheckInput} {b : Nat} (hx : inputMetric x ≤ 2^b) (j : Nat) :
    priceFee x j ≤ 4*b+21 := by
  have hf : Fits (2^b) x := fun w hw => (le_inputMetric x hw).trans hx
  have hp := fitFst (fitSnd hf)
  have ht := fitFst (fitSnd (fitSnd hf))
  have hn := (nat_iff _ _).mp (fitFst hp)
  have hv := fitFst (fitRead (fitFst (fitSnd ht)) (colZero (2^b)) j)
  have hh : Price.hWork x.2.1.1 (Storage.read x.2.2.1.2.1 j).1 ≤ 4*b+17 :=
    hWork_le hn hv
  change Price.hWork x.2.1.1 (Storage.read x.2.2.1.2.1 j).1+2+2 ≤ _
  omega

theorem primalFee_le {x : CheckInput} {b : Nat} (hx : inputMetric x ≤ 2^b) (i : Nat) :
    primalFee x i ≤ 2*rowCount x.1 i+4*b+29 := by
  have hf : Fits (2^b) x := fun w hw => (le_inputMetric x hw).trans hx
  have hp := fitFst (fitSnd hf)
  have ht := fitFst (fitSnd (fitSnd hf))
  have hn := (nat_iff _ _).mp (fitFst hp)
  have hv := fitRead (fitFst ht) (partsZero (2^b)) (blockAt x.1 i).1
  have hh : Price.hWork x.2.1.1 (Storage.read x.2.2.1.1 (blockAt x.1 i).1) ≤ 4*b+17 :=
    hWork_le hn hv
  change 2*rowCount x.1 i+(Price.hWork x.2.1.1
    (Storage.read x.2.2.1.1 (blockAt x.1 i).1)+2)+10 ≤ _
  omega

/-- Aggregate the actual sparse support lengths. -/
def storedSupport (s : Static) : Nat :=
  ((List.range s.1.length).map (rowCount s)).sum

theorem checkWork_le_bits (x : CheckInput) {b : Nat} (hx : inputMetric x ≤ 2^b) :
    checkWork x ≤ 2*storedSupport x.1+x.1.2.2.length*(4*b+24)+x.1.1.length*(4*b+32)+9 := by
  have hp (is : List Nat) : (is.map fun j => priceFee x j+3).sum ≤ is.length*(4*b+24) := by
    induction is with
    | nil => simp
    | cons j rest ih =>
      have h := priceFee_le hx j
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]
      omega
  have hb (is : List Nat) :
      (is.map fun i => primalFee x i+3).sum ≤ 2*(is.map (rowCount x.1)).sum+is.length*(4*b+32) := by
    induction is with
    | nil => simp
    | cons i rest ih =>
      have h := primalFee_le hx i
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]
      omega
  have h₁ := hp (List.range x.1.2.2.length)
  have h₂ := hb (List.range x.1.1.length)
  rw [List.length_range] at h₁ h₂
  unfold checkWork storedSupport
  omega

private theorem support_le_table (s : Static) : storedSupport s ≤ s.1.length*s.2.1.length := by
  have h (is : List Nat) : (is.map (rowCount s)).sum ≤ is.length*s.2.1.length := by
    induction is with
    | nil => simp
    | cons i rest ih =>
      have hrow : rowCount s i ≤ s.2.1.length := (min_le_right _ _).trans (Nat.sub_le _ _)
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul]
      omega
  unfold storedSupport
  simpa only [List.length_range] using h (List.range s.1.length)

/-- The compiler may use this coarse polynomial envelope to choose
a word width. Its published time expression remains checkWork. -/
instance checkWorkGrowth : Growth checkWork := by
  refine ⟨⟨200,2,fun x => ?_⟩⟩
  let M := inputMetric x+2
  let b := (inputMetric x).log2+1
  have hf := fits_metric x
  have hs := fitFst hf
  have hr : x.1.1.length ≤ M :=
    ((list_iff _ _).mp (fitFst hs)).1.trans (Nat.le_add_right _ _)
  have he : x.1.2.1.length ≤ M :=
    ((list_iff _ _).mp (fitFst (fitSnd hs))).1.trans (Nat.le_add_right _ _)
  have hc : x.1.2.2.length ≤ M :=
    ((list_iff _ _).mp (fitSnd (fitSnd hs))).1.trans (Nat.le_add_right _ _)
  have hb : b ≤ M := by
    unfold b M
    have := Nat.log2_le_self (inputMetric x)
    omega
  have hmet : inputMetric x ≤ 2^b := by
    unfold b
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hsup : storedSupport x.1 ≤ M*M := (support_le_table _).trans (Nat.mul_le_mul hr he)
  calc
    checkWork x ≤ _ := checkWork_le_bits x hmet
    _ ≤ 2*(M*M)+M*(4*M+24)+M*(4*M+32)+9 := by gcongr
    _ ≤ 200*M^2 := by
      have hM : 2 ≤ M := by unfold M; omega
      have hM' : M ≤ M^2 := by simpa [pow_two] using Nat.le_mul_of_pos_left M (by omega : 0<M)
      nlinarith

end Engine.FixedGrid.Residual
