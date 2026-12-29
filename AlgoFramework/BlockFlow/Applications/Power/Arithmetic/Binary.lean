import BlockFlow.Spec.Eval

/-! # Repeated squaring over an opaque scalar service

Each recursive call halves a positive natural exponent. The
returned half power is squared once, and multiplied by the base
once more for an odd exponent. The scalar one is supplied as a
represented literal. No multiplication on the scalar type is
available outside the service.
-/
namespace BlockFlow.Applications.Power.Arithmetic

open Engine BlockFlow.Spec

variable {V : Type}

def bits (e : ℕ) : ℕ := Nat.clog 2 (e+1)

-- Sketch: The ceiling logarithm bounds e+1 by a power of two.
-- Halving e uses at most half that power for the new e+1.
theorem bits_half {e : ℕ} (he : 0 < e) : bits (e/2)+1 ≤ bits e := by
  have hp : 0 < bits e := Nat.clog_pos (by decide) (by omega)
  have hpow : e+1 ≤ 2^(bits e) := Nat.le_pow_clog (by decide) _
  have hshift : 2^(bits e) = 2^(bits e-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [hshift] at hpow
  have hh : e/2+1 ≤ 2^(bits e-1) := by omega
  have hle := Nat.clog_le_of_le_pow hh
  unfold bits at *
  omega

theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b :=
  Nat.clog_mono_right _ (by omega)

theorem bits_log (e : ℕ) : bits e ≤ e.log2 + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) e
  omega

def powM (one x : V) (e : ℕ) : Method (OpRet V) V :=
  if h : e = 0 then pure one
  else do
    let z ← powM one x (e/2)
    let q ← Method.ask (R := OpRet V) (.mul z z)
    if e % 2 = 0 then pure q
    else Method.ask (R := OpRet V) (.mul q x)
termination_by e
decreasing_by omega

-- Sketch: In exact arithmetic the recursive value is x^(e/2).
-- The two parity cases give the correct exponent by squaring.
theorem powM_exact (x : ℝ) (e : ℕ) : evalExact (powM 1 x e) = x^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powM]
    split
    · rename_i h
      simp [h]
    · rename_i h
      have hi := ih (e/2) (by omega)
      simp only [evalExact_bind,evalExact_ask,evalOp]
      split_ifs with hm
      · change evalExact (powM 1 x (e/2)) * evalExact (powM 1 x (e/2)) = x^e
        rw [hi,← pow_add,show e/2+e/2=e by omega]
      · change evalExact (powM 1 x (e/2)) * evalExact (powM 1 x (e/2)) * x = x^e
        rw [hi,← pow_add,← pow_succ,show e/2+e/2+1=e by omega]

-- Sketch: The two calls after the recursive half power consume
-- at most two units. The bit measure decreases at every call.
theorem powM_work (one x : V) (e hCost : ℕ) :
    (powM one x e).Within (opFee hCost) (2*bits e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powM]
    split
    · exact Method.within_pure _ _
    · rename_i he
      have hm (z : V) : (Method.ask (R := OpRet V) (.mul z z)).Within (opFee hCost) 1 :=
        Method.within_ask _ _
      have hc (q : V) : (if e % 2 = 0 then pure q else
          Method.ask (R := OpRet V) (.mul q x)).Within (opFee hCost) 1 := by
        split_ifs
        · exact Method.within_pure _ _
        · exact Method.within_ask _ _
      have hs := bits_half (e := e) (by omega)
      have hrun : (do
          let z ← powM one x (e/2)
          let q ← Method.ask (R := OpRet V) (.mul z z)
          if e % 2 = 0 then pure q else Method.ask (R := OpRet V) (.mul q x)
        ).Within (opFee hCost) (2*bits (e/2)+ (1+1)) :=
        (ih (e/2) (by omega)).bind fun z => (hm z).bind hc
      exact hrun.mono (by omega)

end BlockFlow.Applications.Power.Arithmetic
