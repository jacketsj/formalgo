import BlockFlow.Ipm.Nonlinear.Parameters.Root
import BlockFlow.Ipm.Nonlinear.Parameters.Ceiling
import BlockFlow.Gen.BregGrid.Regularizer

/-! # Bounded comparison searches for regularizer branches

Find a dyadic magnitude level by searching a bounded integer
interval, using repeated squaring for its scalar powers. The search
fuel is the logarithm of the maximum allowed exponent. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Gen Parameters BlockFlow.Applications.Power.Arithmetic

variable {V : Type}

def exponentCap (f : Nat) : Nat := 2^f

/-- A test always evaluates a power within the public exponent cap,
even if used separately with an arbitrary natural candidate. -/
def powerTestM (x : V) (f j : Nat) : Method (OpRet V) Bool := do
  let p ← powerTwoM (V := V) (min j (exponentCap f))
  Method.ask (R := OpRet V) (.le x p)

theorem bits_cap (f j : Nat) : bits (min j (exponentCap f)) ≤ f+1 := by
  unfold bits exponentCap
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h1 := min_le_right j (2^f)
  have h2 : 0 < (2:Nat)^f := by positivity
  omega

theorem powerTestM_within (x : V) (f j hCost : Nat) :
    (powerTestM x f j).Within (opFee hCost) (2*f+5) := by
  unfold powerTestM
  refine ((powerTwoM_within (V := V) _ hCost).bind
    (fun p => Method.within_ask (R := OpRet V) (.le x p) (opFee hCost))).mono ?_
  have h := bits_cap f j
  change 2+2*bits (min j (exponentCap f))+1 ≤ _
  omega

def dyadicM (x : V) (f : Nat) : Method (OpRet V) (Option Nat) :=
  ceilingM (powerTestM x f) f

theorem dyadicM_eval (x : ℝ) (f : Nat) (hx : x ≤ (2:ℝ)^exponentCap f) :
    evalExact (dyadicM x f) = some (scaleBits x) := by
  have hcap := (scaleBits_le_iff x _).mpr hx
  unfold dyadicM
  rw [ceilingM_eval _ (scaleBits x) ?_ f]
  · exact if_pos hcap
  · intro j
    unfold powerTestM
    rw [evalExact_bind]
    change decide (x ≤ evalExact (powerTwoM (min j (exponentCap f)))) = _
    rw [powerTwoM_eval]
    by_cases h : scaleBits x ≤ j
    · have h' := (scaleBits_le_iff x _).mp (le_min h hcap)
      simp [h,h']
    · have h' : ¬ x ≤ (2:ℝ)^min j (exponentCap f) := fun hp =>
        h (((scaleBits_le_iff x _).mpr hp).trans (min_le_left _ _))
      simp [h,h']

theorem dyadicM_within (x : V) (f hCost : Nat) :
    (dyadicM x f).Within (opFee hCost) ((f+2)*(2*f+5)) :=
  ceilingM_within _ f hCost _ (fun j => powerTestM_within x f j hCost)

/-- A successful search at magnitude x+1 selects the preceding
affine branch. At a breakpoint the two adjacent formulas agree. -/
theorem dyadic_branch {x : ℝ} (hx : 0 ≤ x) :
    let j := scaleBits (x+1)-1
    (2:ℝ)^j ≤ x+1 ∧ x+1 ≤ (2:ℝ)^(j+1) := by
  let k := scaleBits (x+1)
  change (2:ℝ)^(k-1) ≤ x+1 ∧ x+1 ≤ (2:ℝ)^(k-1+1)
  constructor
  · by_cases hk : k = 0
    · simp [hk,hx]
    · have hlt : k-1 < k := by omega
      exact (lt_of_not_ge (fun h => (not_le_of_gt hlt)
        ((scaleBits_le_iff (x+1) _).mpr h))).le
  · exact ((scaleBits_le_iff (x+1) _).mp (show k ≤ k-1+1 by omega))

theorem inverse_branch {x : ℝ} (hx : 0 ≤ x) :
    let j := ⌈x⌉₊-1
    (j:ℝ) ≤ x ∧ x ≤ (j:ℝ)+1 := by
  let k := ⌈x⌉₊
  change ((k-1:Nat):ℝ) ≤ x ∧ x ≤ ((k-1:Nat):ℝ)+1
  constructor
  · by_cases hk : k=0
    · simp [hk,hx]
    · have hlt : k-1 < k := by omega
      exact (lt_of_not_ge (fun h => (not_le_of_gt hlt) (Nat.ceil_le.mpr h))).le
  · have h : k ≤ k-1+1 := by omega
    calc
      _ ≤ (k:ℝ) := Nat.le_ceil x
      _ ≤ _ := by exact_mod_cast h

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
