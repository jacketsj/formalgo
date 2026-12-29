import BlockFlow.Ipm.Nonlinear.CostTable.Arithmetic
import BlockFlow.Core.Problem

/-! # Combined structural and scalar price of a full call

The charged fold accounts for each actual local invocation and
its scalar queries, as well as the row input and gradient scatter.
The disjoint layout's total payload is J. Thus the full price is
linear in J and K plus the sum of the local provider prices. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding Finset

variable {J K : Nat} {V : Type}

-- Sketch: Combine the one local provider's measured bill with
-- both actual local vector traversals and a single scalar add.
theorem stepM_accounts (L : Layout J K) (calls : Calls L V) (x : Fin J→V) (zero : V)
    (acc : Acc V J) (B : Fin K) (hCost T : Nat)
    (hc : ∀ z,(calls B z).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ T)) :
    (stepM L calls x zero acc B).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ 10*width L B+3+T) := by
  unfold stepM
  dsimp only
  rw [Method.accounts_bind]
  refine (hc _).weaken ?_
  intro z t hz
  rw [Method.accounts_bind]
  refine (Method.within_ask (R:=OpRet V) (.add acc.1 z.value.1) (opFee hCost)).weaken ?_
  intro total u hu
  have hin := inputPlan_cost L B x zero
  have hout := scatterPlan_cost L B z.value.2 acc.2
  change (inputPlan L B x zero).cost+z.cost+(scatterPlan L B z.value.2 acc.2).cost+2+(t+u) ≤ _
  change u ≤ 1 at hu
  omega

-- Sketch: Measured fold induction, adding the current callback's
-- scalar and indexed-work bill to the tail's bill. The recorded
-- state cost carries all earlier visits, so no callback fee is lost.
private theorem fold_accounts {Q A U : Type} {R : Q→Type} (price : Q→Nat)
    (f : U→A→Method R (Charged U)) (xs : List A) (seed : Charged U) (fee : A→Nat)
    (hf : ∀ s a,(f s a).Accounts price (fun z t=>z.cost+t ≤ fee a)) :
    (Method.foldWork f xs seed).Accounts price (fun z t=>z.cost+t ≤ seed.cost+(xs.map fun a=>fee a+1).sum) := by
  induction xs generalizing seed with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [Method.foldWork,Method.accounts_bind,List.map_cons,List.sum_cons]
    refine (hf seed.value a).weaken ?_
    intro z t hz
    exact (ih ⟨z.value,seed.cost+z.cost+1⟩).weaken fun _ _ htail=>by
      simp only at htail
      omega

/-- Combined allowance, including the initial global gradient,
local extraction/scatter work, and all scalar/provider work. -/
def fullFee (J K T : Nat) := 11*J+5*K+K*T+3

-- Sketch: Each callback contributes its own bounded total fee
-- and linear row work. Summing over the exact partition gives
-- total row width J, even if there are empty cost blocks.
theorem fullCountedM_accounts_sum {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (calls : Calls L V) (x : Fin J→V) (hCost : Nat) (fee : Fin K→Nat)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ fee B)) :
    (fullCountedM L calls x).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ 11*J+5*K+(∑ B,fee B)+3) := by
  unfold fullCountedM
  rw [Method.accounts_bind]
  refine (Method.within_ask (R:=OpRet V) (.const 0) (opFee hCost)).weaken ?_
  intro zero t ht
  change t ≤ 1 at ht
  rw [Method.accounts_bind]
  have hf := fold_accounts (opFee hCost) (stepM L calls x (zero:V)) (List.finRange K)
    (Charged.pay (J+K+1) ((zero:V),Vector.replicate J zero)) (fun B=>10*width L B+3+fee B)
    (fun s B=>stepM_accounts L calls x zero s B hCost (fee B) (hc B))
  refine hf.weaken ?_
  intro z u hz
  simp only [Charged.pay_cost,Buckets.sum_finRange,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin] at hz
  rw [← Finset.mul_sum,width_sum h] at hz
  simp only [nsmul_eq_mul,Nat.cast_id] at hz
  change z.cost+1+(t+u) ≤ _
  omega

theorem fullCountedM_accounts {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (calls : Calls L V) (x : Fin J→V) (hCost T : Nat)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ T)) :
    (fullCountedM L calls x).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ fullFee J K T) := by
  simpa [fullFee,nsmul_eq_mul] using fullCountedM_accounts_sum h calls x hCost (fun _=>T) hc

-- Sketch: Erase the recorded result cost, which is nonnegative;
-- the same bound also covers the scalar requests of the ordinary
-- provider used by the IPM's numerical methods.
theorem fullM_within {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key)
    (calls : Calls L V) (x : Fin J→V) (hCost T : Nat)
    (hc : ∀ B z,(calls B z).Accounts (opFee hCost) (fun r t=>r.cost+t ≤ T)) :
    (fullM L calls x).Within (opFee hCost) (fullFee J K T) := by
  have hf := fullCountedM_accounts h calls x hCost T hc
  have hwithin : (fullCountedM L calls x).Within (opFee hCost) (fullFee J K T) :=
    hf.weaken (fun _ _ h=>by omega)
  exact Method.Within.map hwithin Charged.value

-- Sketch: Every load group has an original edge, so the number
-- of groups is at most m. The explicit fee is consequently bounded
-- by one linear input-size factor times (1+T).
theorem fullFee_le (I : BlockInstance) (T : Nat) :
    fullFee I.J I.K T ≤ 20*(I.m+I.K+1)*(1+T) := by
  have hg : Function.Surjective I.group := I.group_nonempty
  have hj : I.J ≤ I.m := by simpa using Fintype.card_le_of_surjective I.group hg
  have ht : I.K*T ≤ (I.m+I.K+1)*T := Nat.mul_le_mul_right _ (by omega)
  unfold fullFee
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 20 (I.m+I.K+1) T]
  omega

end BlockFlow.Ipm.Nonlinear.CostTable
