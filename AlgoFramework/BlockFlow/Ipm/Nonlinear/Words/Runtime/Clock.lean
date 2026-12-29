import BlockFlow.Ipm.Nonlinear.Words.Runtime.Packed
import BlockFlow.Ipm.Nonlinear.Words.Update.Plan

/-! # Charge the actual packed capped trial

Each recognized branch pays for its locally produced transaction
and the concrete scatter plan. The separate supplied fees concern
only the handler producing the sparse payload. The selector charge
is the existing certified CappedSelect.plan.cost. The source clock
also pays an explicit fixed dispatch/entry allowance and a final
unit charge, including paths ending at stop or rejection. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Ipm.Nonlinear.Cap.Stored

variable {D : Nat}

structure HandlerFees where
  price : Mutable → Nat → Nat
  block : Mutable → Nat → Nat

/-- One actual local transaction together with its full scalar
handler allowance and existing scatter work. Its payload is
computed once and retained through the local write. -/
def Handlers.chargedAct (f : Handlers) (fees : HandlerFees) (a : Layout) (p q : Nat)
    (z : Mutable) (l : Fin (p+q)) : Mutable × Nat :=
  Fin.addCases (motive := fun _ => Mutable × Nat)
    (fun j => let u := f.price z j.val
              (applyPrice (a.shape p q) z u,fees.price z j.val+applyPricePlan.cost (a.shape p q,z,u)))
    (fun i => let u := f.block z i.val
              let x : Update.Input := (a.shape p q,i.val,u.1,u.2,z)
              (Update.apply x,fees.block z i.val+Update.plan.cost x)) l

theorem Handlers.chargedAct_eq (f : Handlers) (fees : HandlerFees) (a : Layout) (p q : Nat)
    (z : Mutable) (l : Fin (p+q)) : (f.chargedAct fees a p q z l).1=f.act a p q z l := by
  induction l using Fin.addCases with
  | left j => simp [Handlers.chargedAct,Handlers.act]
  | right i => simp [Handlers.chargedAct,Handlers.act]

/-- In addition to the selector and local transaction kernels,
charge up to twelve source actions for preparing the request,
reading the reply, restoring the retained layout, testing the
three dispatch conditions, and entering the next call. -/
def packedDispatchFee : Nat := 12

def Handlers.chargedRun (f : Handlers) (fees : HandlerFees) (p q : Nat) :
    List (Draw D) → Layout → Mutable → Nat → Option Mutable × Nat
  | [], _, z, _ => (some z,1)
  | x::xs, a, z, b =>
    let arg := a.packed p q z b x
    let y := CappedSelect.output arg
    let base := CappedSelect.plan.cost arg+packedDispatchFee
    let a' := Layout.ofEnv y.2.1
    let z' := y.2.2
    let j := y.1.1
    let b' := y.1.2
    if j=p+q+1 then (some z',base+1) else
    if j=p+q+2 then (none,base+1) else
    if hj : j<p+q then
      let u := f.chargedAct fees a' p q z' ⟨j,hj⟩
      let out := f.chargedRun fees p q xs a' u.1 b'
      (out.1,base+u.2+out.2)
    else
      let out := f.chargedRun fees p q xs a' z' b'
      (out.1,base+out.2)

/-- Adding the clock does not change any deterministic output or
select an extra option. -/
theorem Handlers.chargedRun_eq (f : Handlers) (fees : HandlerFees) (a : Layout) (p q : Nat)
    (xs : List (Draw D)) (z : Mutable) (b : Nat) :
    (f.chargedRun fees p q xs a z b).1=f.packedRun p q xs a z b := by
  induction xs generalizing a z b with
  | nil => rfl
  | cons x xs ih =>
    unfold Handlers.chargedRun Handlers.packedRun
    dsimp only
    split_ifs <;> simp [ih,Handlers.chargedAct_eq]

def tickFee (a : Layout) : Nat := 2*a.h+2*a.H+26+packedDispatchFee

theorem Layout.selector_cost (a : Layout) (p q : Nat) (z : Mutable) (b : Nat) (x : Draw D) :
    CappedSelect.plan.cost (a.packed p q z b x)+packedDispatchFee ≤ tickFee a :=
  Nat.add_le_add_right (CappedSelect.plan_cost _) _

/-- The source clock pays at most one price allowance per draw and
at most b block allowances. Only the current invariant/live state
needs the local call prices. No price is assumed for a stopped,
idle, or unaffordable branch. -/
theorem Handlers.chargedRun_cost (f : Handlers) (fees : HandlerFees) (a : Layout) (p q : Nat)
    (priceFee blockFee : Nat) (Inv : Mutable → Prop)
    (hkeep : ∀ z, Inv z → z.1.2.2<a.stop → ∀ l : Fin (p+q), Inv (f.act a p q z l))
    (hprice : ∀ z, Inv z → z.1.2.2<a.stop → ∀ l : Fin (p+q), l.val<p →
      (f.chargedAct fees a p q z l).2 ≤ priceFee)
    (hblock : ∀ z, Inv z → z.1.2.2<a.stop → ∀ l : Fin (p+q), p≤l.val →
      (f.chargedAct fees a p q z l).2 ≤ blockFee)
    (xs : List (Draw D)) (z : Mutable) (b : Nat) (hz : Inv z) :
    (f.chargedRun fees p q xs a z b).2 ≤ xs.length*(tickFee a+priceFee)+b*blockFee+1 := by
  let F := tickFee a+priceFee
  change _ ≤ xs.length*F+b*blockFee+1
  induction xs generalizing z b with
  | nil => simp [Handlers.chargedRun]
  | cons x xs ih =>
    have hsel := a.selector_cost p q z b x
    unfold Handlers.chargedRun
    dsimp only
    rw [a.packed_retained p q z b x,a.packed_result p q z b x]
    simp only [Layout.ofEnv_env,List.length_cons,Nat.succ_mul]
    by_cases hstop : a.stop ≤ z.1.2.2
    · simp only [hstop,if_true]
      omega
    · have hl := lt_of_not_ge hstop
      simp only [hstop,if_false]
      cases hp : a.pick p q z x with
      | none =>
        dsimp only
        simp
        have hnext := ih z b hz
        omega
      | some l =>
        by_cases hf : a.fee p q z x ≤ b
        · simp only [hf,if_true]
          have h1 : l.val≠p+q+1 := by have := l.isLt; omega
          have h2 : l.val≠p+q+2 := by have := l.isLt; omega
          simp only [h1,h2,if_false,l.isLt,dif_pos]
          let u := f.chargedAct fees a p q z l
          have hu : Inv u.1 := by rw [Handlers.chargedAct_eq]; exact hkeep z hz hl l
          by_cases hpr : l.val<p
          · have hzero : a.fee p q z x=0 := by simp [Layout.fee,hp,not_le.mpr hpr]
            have hnext := ih u.1 b hu
            have hwork := hprice z hz hl l hpr
            change CappedSelect.plan.cost (a.packed p q z b x)+packedDispatchFee+u.2+
              (f.chargedRun fees p q xs a u.1 (b-a.fee p q z x)).2 ≤ _
            rw [hzero,Nat.sub_zero]
            change u.2 ≤ priceFee at hwork
            omega
          · have hpr' := le_of_not_gt hpr
            have hone : a.fee p q z x=1 := by simp [Layout.fee,hp,hpr']
            have hb : 1 ≤ b := by simpa [hone] using hf
            have hnext := ih u.1 (b-1) hu
            have hwork := hblock z hz hl l hpr'
            change CappedSelect.plan.cost (a.packed p q z b x)+packedDispatchFee+u.2+
              (f.chargedRun fees p q xs a u.1 (b-a.fee p q z x)).2 ≤ _
            rw [hone]
            change u.2 ≤ blockFee at hwork
            have he : (b-1)*blockFee+blockFee=b*blockFee := by
              calc
                _ = (b-1+1)*blockFee := by ring
                _ = _ := by rw [Nat.sub_add_cancel hb]
            omega
        · simp only [hf,if_false]
          have h1 : p+q+2≠p+q+1 := by omega
          simp only [h1,if_false,if_true]
          omega

end BlockFlow.Ipm.Nonlinear.Words.Runtime
