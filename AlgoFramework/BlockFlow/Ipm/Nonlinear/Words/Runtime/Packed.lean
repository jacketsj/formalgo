import BlockFlow.Ipm.Nonlinear.Words.CappedSelect
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Retry

/-! # Execute one capped selection, then its local transaction

The physical sampler checks the maintained stopping numerator,
consumes at most one block fuel unit, and returns the same static
and dynamic buffers. The recursive loop dispatches on that returned
code, rather than reevaluating the selector or pricing an idle
step. The cap run correspondence holds on arbitrary inputs. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Ipm.Nonlinear.Cap.Stored

variable {D : Nat}

def Layout.env (a : Layout) (p q D : Nat) : CappedSelect.Env :=
  (a.shape p q,a.tables,(a.B,D,a.H),a.stop)

def Layout.ofEnv (e : CappedSelect.Env) : Layout :=
  ⟨e.1.2.2.1,e.1.2.2.2,e.2.2.1.1,e.2.2.1.2.2,e.2.2.2,e.2.1⟩

@[simp] theorem Layout.ofEnv_env (a : Layout) (p q D : Nat) :
    Layout.ofEnv (a.env p q D)=a := by cases a; rfl

def Layout.packed (a : Layout) (p q : Nat) (z : Mutable) (b : Nat) (x : Draw D) : CappedSelect.Input :=
  (a.env p q D,b,z,x.1.val,x.2.val)

theorem Layout.packed_retained (a : Layout) (p q : Nat) (z : Mutable) (b : Nat) (x : Draw D) :
    (CappedSelect.output (a.packed p q z b x)).2=(a.env p q D,z) :=
  CappedSelect.retained _

-- Sketch: A successful local option is identified by its original
-- index. The fee is one for the block interval and zero for prices
-- and idle. The stopped test is performed before the sampler.
theorem Layout.packed_result (a : Layout) (p q : Nat) (z : Mutable) (b : Nat) (x : Draw D) :
    (CappedSelect.output (a.packed p q z b x)).1 =
      if a.stop ≤ z.1.2.2 then (p+q+1,b) else
      match a.pick p q z x with
      | none => (p+q,b)
      | some l => if a.fee p q z x ≤ b then (l.val,b-a.fee p q z x) else (p+q+2,b) := by
  let u := a.packed p q z b x
  let j := sample (CappedSelect.request u)
  have hopt : CappedSelect.options u.1=p+q := rfl
  have hp : u.1.1.1=p := rfl
  have hfuel : u.2.1=b := rfl
  by_cases hstop : a.stop ≤ z.1.2.2
  · have he := CappedSelect.stopped u (show CappedSelect.hitStop u from hstop)
    simpa only [if_pos hstop,CappedSelect.stopCode,hopt,hfuel] using he
  have hlive : ¬CappedSelect.hitStop u := hstop
  rw [if_neg hstop]
  have hPick : a.pick p q z x=(if hj : j<p+q then some ⟨j,hj⟩ else none) := rfl
  by_cases hj : j<p+q
  · rw [hPick,dif_pos hj]
    dsimp only
    by_cases hpr : j<p
    · have hfee : a.fee p q z x=0 := by simp [Layout.fee,hPick,hj,not_le.mpr hpr]
      rw [hfee,if_pos (Nat.zero_le _),Nat.sub_zero]
      exact CappedSelect.price u hlive hpr
    · have hfee : a.fee p q z x=1 := by simp [Layout.fee,hPick,hj,le_of_not_gt hpr]
      rw [hfee]
      by_cases hb : 0 < b
      · rw [if_pos (show 1≤b from hb)]
        exact CappedSelect.block u hlive (le_of_not_gt hpr) hj hb
      · have hb0 : b=0 := by omega
        rw [if_neg (by omega : ¬1≤b)]
        have he := CappedSelect.rejected u hlive (le_of_not_gt hpr) hj hb0
        change (CappedSelect.output u).1 = _
        rw [he,CappedSelect.rejectCode,hopt,hb0]
  · rw [hPick,dif_neg hj]
    have he := CappedSelect.idle u hlive (le_of_not_gt hj)
    simpa only [CappedSelect.idleCode,hopt,hfuel] using he

/-- One physical selector response is read per tick. The retained
layout and state feed exactly one affordable recognized transaction.
Only the selected local handler is called. -/
def Handlers.packedRun (f : Handlers) (p q : Nat) : List (Draw D) → Layout → Mutable → Nat → Option Mutable
  | [], _, z, _ => some z
  | x::xs, a, z, b =>
    let y := CappedSelect.output (a.packed p q z b x)
    let a' := Layout.ofEnv y.2.1
    let z' := y.2.2
    let j := y.1.1
    let b' := y.1.2
    if j=p+q+1 then some z' else
    if j=p+q+2 then none else
    if hj : j<p+q then f.packedRun p q xs a' (f.act a' p q z' ⟨j,hj⟩) b'
    else f.packedRun p q xs a' z' b'

-- Sketch: The packed output law gives the original cap's branch,
-- fuel and unchanged buffers, and the active option supplies exactly
-- the transition obtained by Handlers.update. Induct on the tape.
theorem Handlers.packedRun_eq (f : Handlers) (a : Layout) (p q : Nat)
    (xs : List (Draw D)) (z : Mutable) (b : Nat) :
    f.packedRun p q xs a z b=Cap.run (f.process a p q D) (a.fee p q) xs z b := by
  induction xs generalizing z b with
  | nil => rfl
  | cons x xs ih =>
    unfold Handlers.packedRun Cap.run
    dsimp only
    rw [a.packed_retained p q z b x,a.packed_result p q z b x]
    simp only [Layout.ofEnv_env,Handlers.process]
    by_cases hstop : a.stop ≤ z.1.2.2
    · simp [hstop]
    · simp only [hstop,if_false,decide_false,Bool.false_eq_true]
      cases hp : a.pick p q z x with
      | none =>
        have hf : a.fee p q z x=0 := by simp [Layout.fee,hp]
        simp only [hf,Nat.zero_le,if_true,Nat.sub_zero,Handlers.update,hp]
        simp [ih,Handlers.process]
      | some l =>
        by_cases hf : a.fee p q z x ≤ b
        · simp only [hf,if_true,Handlers.update,hp]
          have h1 : l.val ≠ p+q+1 := by have := l.isLt; omega
          have h2 : l.val ≠ p+q+2 := by have := l.isLt; omega
          simp only [h1,h2,if_false,l.isLt,dif_pos]
          exact ih _ _
        · simp only [hf,if_false]
          simp

end BlockFlow.Ipm.Nonlinear.Words.Runtime
