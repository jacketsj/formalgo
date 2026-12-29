import BlockFlow.Applications.Power.Arithmetic.ValueGrad
import Engine.MethodComposeWork

/-! # Measured repeated squaring and scalar power derivative

The numerical methods use the existing repeated-squaring service.
Meter the actual recursive control, parity check, scalar operand
handling, and returned record at each recursion. Both computations
erase to their original scalar request tree.
-/
namespace BlockFlow.Applications.Power.Services
open Engine BlockFlow.Spec Arithmetic
variable {V : Type}

/-- Charge one constant-size control step and the local operand
and result handling surrounding the recursive half-power call. -/
def powerM (one x : V) (e : Nat) : Method (OpRet V) (Charged V) :=
  if h : e=0 then pure (Charged.pay 1 one)
  else Method.addWork 5 <|
    Method.bindWork (powerM one x (e/2)) fun z=>
    Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.mul z z))) fun q=>
      if e%2=0 then pure (Charged.pay 1 q)
      else Method.localWork 2 (Method.ask (R:=OpRet V) (.mul q x))
termination_by e
decreasing_by omega

-- Sketch: The measured recursion halves the same exponent and
-- takes the same parity branch as the original scalar method.
theorem powerM_erase (one x : V) (e : Nat) :
    Charged.value <$> powerM one x e = powM one x e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powerM,powM]
    split
    · simp
    · rename_i h
      have hi := ih (e/2) (by omega)
      simp only [Method.addWork_erase,Method.bindWork_erase,Method.localWork_erase,hi]
      congr 1
      funext z
      congr 1
      funext q
      split <;> simp

-- Sketch: The bit length decreases at every positive recursive
-- call, and eight local operations pay one recursion level.
theorem powerM_cost (one x : V) (e : Nat) :
    (powerM one x e).Ensures (fun z=>z.cost ≤ 8*bits e+1) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powerM]
    split
    · exact Nat.le_add_left _ _
    · rename_i h
      have hb := bits_half (e:=e) (by omega)
      refine (Method.addWork_cost 5 _ _ (Method.bindWork_cost _ _ (8*bits (e/2)+1) (1+2)
        (ih (e/2) (by omega)) (fun z=>?_))).weaken ?_
      · refine Method.bindWork_cost _ _ 1 2 (Method.localWork_cost ..) ?_
        intro q
        split
        · exact (by decide : (1:Nat)≤2)
        · exact Method.localWork_cost ..
      · intro z hz
        omega

/-- Compute a power value and derivative, sharing the same
measured half-power computation. -/
def valueGradWorkM (p : Nat) (x : V) : Method (OpRet V) (Charged (V×V)) :=
  Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.const 1))) fun one=>
    if p=0 then
      Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.const 0))) fun zero=>
        pure (Charged.pay 2 (one,zero))
    else
      Method.bindWork (powerM one x (p-1)) fun prev=>
      Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.mul prev x))) fun v=>
      Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.const (p:ℚ)))) fun q=>
      Method.bindWork (Method.localWork 1 (Method.ask (R:=OpRet V) (.mul q prev))) fun g=>
        pure (Charged.pay 2 (v,g))

theorem valueGradWorkM_erase (p : Nat) (x : V) :
    Charged.value <$> valueGradWorkM p x = valueGradM p x := by
  simp only [valueGradWorkM,valueGradM,Method.bindWork_erase,Method.localWork_erase]
  congr 1
  funext one
  split
  · simp only [Method.bindWork_erase,Method.localWork_erase]
    rfl
  · simp only [Method.bindWork_erase,Method.localWork_erase,powerM_erase]
    rfl

-- Sketch: One recursive power call at exponent p-1, and only
-- five other constant-size scalar/record steps.
theorem valueGradWorkM_cost (p : Nat) (x : V) :
    (valueGradWorkM p x).Ensures (fun z=>z.cost ≤ 8*bits p+10) := by
  unfold valueGradWorkM
  refine (Method.bindWork_cost _ _ 1 (8*bits p+9) (Method.localWork_cost ..) ?_).weaken
    (fun _ h=>by omega)
  intro one
  split
  · exact (Method.bindWork_cost _ _ 1 2 (Method.localWork_cost ..) fun _=>le_rfl).weaken
      (fun _ h=>by omega)
  · have hb := bits_mono (Nat.sub_le p 1)
    refine (Method.bindWork_cost _ _ (8*bits (p-1)+1) (1+(1+(1+2)))
      (powerM_cost one x (p-1)) (fun prev=>?_)).weaken (fun _ h=>by omega)
    exact Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun v=>
      Method.bindWork_cost _ _ 1 _ (Method.localWork_cost ..) fun q=>
        Method.bindWork_cost _ _ 1 2 (Method.localWork_cost ..) fun _=>le_rfl

end BlockFlow.Applications.Power.Services
