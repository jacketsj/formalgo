import BlockFlow.Applications.Circuit.Reverse.Tables
import BlockFlow.Applications.Circuit.Basic

/-! # Reverse updates for a single circuit gate

A gate receives one adjoint and distributes it to its operands.
Two contributions to a shared predecessor are applied as two
successive writes to the current table. The division rule uses
the saved forward values and takes five scalar service calls.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec

variable {J n : ℕ} {V : Type}

def backwardGateM (g : Gate J n) (v a : Vector V n) (b : Vector V J) (t : V) :
    Method (OpRet V) (Vector V n × Vector V J) :=
  match g with
  | .input j => do
    let b' ← addAtM b j t
    pure (a,b')
  | .constant _ _ => pure (a,b)
  | .add i j => do
    let a' ← addAtM a i t
    let a'' ← addAtM a' j t
    pure (a'',b)
  | .mul i j => do
    let q ← Method.ask (R := OpRet V) (.mul t v[j.val])
    let r ← Method.ask (R := OpRet V) (.mul t v[i.val])
    let a' ← addAtM a i q
    let a'' ← addAtM a' j r
    pure (a'',b)
  | .div i j => do
    let q ← Method.ask (R := OpRet V) (.div t v[j.val])
    let r ← Method.ask (R := OpRet V) (.div v[i.val] v[j.val])
    let z ← Method.ask (R := OpRet V) (.mul q r)
    let a' ← addAtM a i q
    let a'' ← subAtM a' j z
    pure (a'',b)

/-- Directional tangent of one gate from the predecessor tangents. -/
noncomputable def tangent (g : Gate J n) (v : Vector ℝ n) (h : Fin J → ℝ)
    (d : Fin n → ℝ) : ℝ :=
  match g with
  | .input j => h j
  | .constant _ _ => 0
  | .add i j => d i + d j
  | .mul i j => d i * v[j.val] + v[i.val] * d j
  | .div i j => (d i - (v[i.val] / v[j.val]) * d j) / v[j.val]

-- Sketch: Each additive table update contributes its increment
-- times the corresponding tangent. The identity holds even when
-- predecessor indices coincide, because dot_addAtM and dot_subAtM
-- apply to the updated table as well.
theorem backwardGateM_pair (g : Gate J n) (v a : Vector ℝ n) (b : Vector ℝ J)
    (t : ℝ) (d : Fin n → ℝ) (h : Fin J → ℝ) :
    let r := evalExact (backwardGateM g v a b t)
    dot r.1 d + dot r.2 h = dot a d + dot b h + t * tangent g v h d := by
  cases g <;>
    simp only [backwardGateM,tangent,evalExact_bind,evalExact_ask,evalExact_pure,evalOp,
      dot_addAtM,dot_subAtM,div_eq_mul_inv] <;> ring

theorem backwardGateM_work (g : Gate J n) (v a : Vector V n) (b : Vector V J)
    (t : V) (hCost : ℕ) :
    (backwardGateM g v a b t).Within (opFee hCost) 5 := by
  cases g with
  | input j =>
    exact ((addAtM_work b j t hCost).bind (m := 0) fun _ => Method.within_pure _ _).mono (by decide)
  | constant c hc => exact Method.within_pure _ _
  | add i j =>
    exact ((addAtM_work a i t hCost).bind fun a' =>
      (addAtM_work a' j t hCost).bind (m := 0) fun _ => Method.within_pure _ _).mono (by decide)
  | mul i j =>
    have hq : (Method.ask (R := OpRet V) (.mul t v[j.val])).Within (opFee hCost) 1 :=
      Method.within_ask _ _
    have hr : (Method.ask (R := OpRet V) (.mul t v[i.val])).Within (opFee hCost) 1 :=
      Method.within_ask _ _
    exact (hq.bind fun q => hr.bind fun r => (addAtM_work a i q hCost).bind fun a' =>
      (addAtM_work a' j r hCost).bind (m := 0) fun _ =>
        Method.within_pure _ _).mono (by decide)
  | div i j =>
    have hq : (Method.ask (R := OpRet V) (.div t v[j.val])).Within (opFee hCost) 1 :=
      Method.within_ask _ _
    have hr : (Method.ask (R := OpRet V) (.div v[i.val] v[j.val])).Within (opFee hCost) 1 :=
      Method.within_ask _ _
    have hz (q r : V) : (Method.ask (R := OpRet V) (.mul q r)).Within (opFee hCost) 1 :=
      Method.within_ask _ _
    exact hq.bind fun q => hr.bind fun r =>
      (hz q r).bind fun z => (addAtM_work a i q hCost).bind fun a' =>
      (subAtM_work a' j z hCost).bind (m := 0) fun _ => Method.within_pure _ _

end BlockFlow.Applications.Circuit.Reverse
