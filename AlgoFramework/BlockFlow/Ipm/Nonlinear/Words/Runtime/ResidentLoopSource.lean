import BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentTickWords
import Engine.MeteredCountdown
import MachineKit.Guarded

/-! # Exact resident trial countdown and funded source clock
The body is a deterministic abstract call for the already compiled
resident tick. The call price is the actual local sufficient work.
Each successful iteration pays one call and one guard event. Only
recognized blocks debit the retained block fuel. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident.Loop
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR

set_option synthInstance.maxSize 16384

variable {f : Answer.Provider} (provider : VerifiedRegion (fun s : Selected => (s,f s)))

def body : Kernel State State := Kernel.during more (Kernel.call (activeStep f) (activeWork provider))
def controller : Kernel State State := Kernel.loop more (body provider)
def output (f : Answer.Provider) : State → State := Countdown.output remaining status (activeStep f)
def meter (x : State) : Nat := Countdown.metered remaining status (activeStep f) (activeWork provider) x

theorem more_eq : Countdown.more remaining status=more := by
  funext x
  apply propext
  unfold Countdown.more remaining more
  omega

theorem decrement (x : State) (h : more x) : remaining (activeStep f x)=remaining x-1 := by
  have h' := active_remaining (f:=f) x h
  omega

theorem body_run (x : State) (h : more x) :
    (body provider).run x (activeStep f x) (activeWork provider x+1) :=
  ⟨h,Kernel.call_run _ _ x⟩

theorem body_eq {x y : State} {j : Nat} (h : (body provider).run x y j) :
    more x ∧ y=activeStep f x := ⟨h.1,h.2.1⟩

theorem solves : (controller provider).Solves (fun x y => y=output f x) (meter provider) := by
  have h := Countdown.solves_metered remaining status (activeStep f) (activeWork provider)
    (fun x hx => decrement x (more_eq ▸ hx))
  change (Kernel.loop (Countdown.more remaining status) (Kernel.call (activeStep f) (activeWork provider))).Solves _ _ at h
  rw [more_eq] at h
  intro x
  obtain ⟨y,j,hr,hy,hj⟩ := h x
  exact ⟨y,j,Kernel.Repeat.during hr,hy,hj⟩

-- The mathematical countdown always leaves a terminal state or an
-- exhausted horizon. Its original arrays and remaining fuel agree
-- with the sequence of actual resident body operations.
theorem output_properties (f : Answer.Provider) (x : State) :
    ¬more (output f x) ∧ (output f x).1=x.1 ∧ (output f x).2.2.2=x.2.2.2 ∧
    horizon (output f x)=horizon x ∧ fuel (output f x)≤fuel x := by
  suffices h : ∀ k x, remaining x=k →
      let y := Countdown.run status (activeStep f) k x
      ¬more y ∧ y.1=x.1 ∧ y.2.2.2=x.2.2.2 ∧ horizon y=horizon x ∧ fuel y≤fuel x by
    exact h (remaining x) x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    change ¬more x ∧ _
    have hn : ¬more x := by
      intro hm
      have hh := hm.2
      unfold remaining at hx
      omega
    exact ⟨hn,rfl,rfl,rfl,le_rfl⟩
  | succ k ih =>
    intro x hx
    by_cases hs : status x=0
    · have hm : more x := by
        refine ⟨hs,?_⟩
        unfold remaining at hx
        omega
      have hr := active_remaining (f:=f) x hm
      have he : remaining (activeStep f x)=k := by omega
      obtain ⟨hstop,hfix,htape,hh,hfuel⟩ := ih (activeStep f x) he
      simp only [Countdown.run,hs,if_true]
      exact ⟨hstop,hfix.trans (active_fixed x),htape.trans (active_tape x),hh.trans (active_horizon x),
        hfuel.trans (active_fuel x)⟩
    · simp [Countdown.run,hs,more]

-- The stopping guard inside the actual selector excludes funded
-- local operations at a state whose maintained norm reached cutoff.
def stateLive (x : State) : Prop := x.2.2.1.1.2.2<x.1.1.2.2.2

theorem price_live (x : State) (h : priceHit (select (request x),[])) : stateLive x := by
  by_contra hn
  have hh : CappedSelect.hitStop (request x).1 := Nat.le_of_not_gt hn
  have he := CappedSelect.stopped (request x).1 hh
  change (CappedSelect.output (request x).1).1.1<(CappedSelect.output (request x).1).2.1.1.1 at h
  rw [he,CappedSelect.retained] at h
  change CappedSelect.stopCode (request x).1.1 < (request x).1.1.1.1 at h
  unfold CappedSelect.stopCode CappedSelect.options at h
  omega

theorem block_live (x : State) (h : Answer.activeBlock (select (request x))) : stateLive x := by
  by_contra hn
  have hh : CappedSelect.hitStop (request x).1 := Nat.le_of_not_gt hn
  have he := CappedSelect.stopped (request x).1 hh
  change (CappedSelect.output (request x).1).2.1.1.1 ≤ (CappedSelect.output (request x).1).1.1 ∧
    (CappedSelect.output (request x).1).1.1<CappedSelect.options (CappedSelect.output (request x).1).2.1 at h
  rw [he,CappedSelect.retained] at h
  change (request x).1.1.1.1 ≤ CappedSelect.stopCode (request x).1.1 ∧
    CappedSelect.stopCode (request x).1.1 < CappedSelect.options (request x).1.1 at h
  unfold CappedSelect.stopCode at h
  omega

/-- The numerical invariant is required only along the actual source
path. Price and block fees depend on the retained fixed parameters;
on a block branch its fee includes the verified local response. -/
structure Funded (Inv : State → Prop) (P B : Fixed → Nat) : Prop where
  keep : ∀ x, Inv x → more x → Inv (activeStep f x)
  price : ∀ x, Inv x → more x → stateLive x → priceHit (select (request x),[]) →
    PriceTransactionWords.work (priceArgs (select (request x),[]))≤P x.1
  block : ∀ x, Inv x → more x → stateLive x → Answer.activeBlock (select (request x)) →
    provider.plan.cost (select (request x))+
      GlobalBlockTable.Transaction.work (blockArgs (select (request x),f (select (request x))))≤B x.1

def selectorFee (s : Fixed) : Nat := 2*s.1.1.2.2.1+2*s.1.2.2.1.2.2+26

theorem selector_fee (x : State) : CappedSelect.work (request x).1=selectorFee x.1 := rfl

def allowance (P B : Fixed → Nat) (x : State) : Nat :=
    remaining x*(selectorFee x.1+P x.1+10)+fuel x*B x.1+1

-- Charge the actual successful guard, call and body from the
-- remaining tape and block-fuel credit. This works for arbitrary
-- stop/reject paths and does not require a callback price there.
theorem meter_funded {Inv : State → Prop} {P B : Fixed → Nat}
    (h : Funded provider Inv P B) (x : State) (hx : Inv x) : meter provider x≤ allowance P B x := by
  suffices hbound : ∀ k x, remaining x=k → Inv x →
      Countdown.charge status (activeStep f) (activeWork provider) k x≤ allowance P B x by
    exact hbound (remaining x) x rfl hx
  intro k
  induction k with
  | zero => intro x hx hi; simp [Countdown.charge,allowance]
  | succ k ih =>
    intro x hx hi
    by_cases hs : status x=0
    · have hm : more x := by refine ⟨hs,?_⟩; unfold remaining at hx; omega
      have hrem := active_remaining (f:=f) x hm
      have hnext : remaining (activeStep f x)=k := by omega
      have hr := ih (activeStep f x) hnext (h.keep x hi hm)
      have hw := activeWork_le provider x (P x.1) (B x.1)
        (fun hp => h.price x hi hm (price_live x hp) hp)
        (fun hb => h.block x hi hm (block_live x hb) hb)
      rw [selector_fee] at hw
      have hf := active_fuel_charge (f:=f) x
      let u := Answer.activeBlock (select (request x))
      have hf' : (if u then B x.1 else 0)+fuel (activeStep f x)*B x.1 = fuel x*B x.1 := by
        by_cases hb : u
        · have hf1 : 1+fuel (activeStep f x)=fuel x := by simpa [u,hb] using hf
          rw [if_pos hb,← hf1,Nat.add_mul,Nat.one_mul]
        · have hf0 : fuel (activeStep f x)=fuel x := by simpa [u,hb] using hf
          simp [hb,hf0]
      unfold allowance at hr ⊢
      rw [active_fixed,hnext] at hr
      rw [Countdown.charge,if_pos hs,hx,Nat.succ_mul]
      change activeWork provider x+2+Countdown.charge status (activeStep f) (activeWork provider) k (activeStep f x)≤_
      change activeWork provider x≤ selectorFee x.1+P x.1+8+(if u then B x.1 else 0) at hw
      omega
    · simp [Countdown.charge,hs,allowance]

theorem output_inv {Inv : State → Prop} {P B : Fixed → Nat}
    (h : Funded provider Inv P B) (x : State) (hx : Inv x) : Inv (output f x) := by
  suffices hbound : ∀ k x, remaining x=k → Inv x → Inv (Countdown.run status (activeStep f) k x) by
    exact hbound (remaining x) x rfl hx
  intro k
  induction k with
  | zero => intro x _ hx; exact hx
  | succ k ih =>
    intro x hx hi
    by_cases hs : status x=0
    · have hm : more x := by refine ⟨hs,?_⟩; unfold remaining at hx; omega
      have hrem := active_remaining (f:=f) x hm
      have hnext : remaining (activeStep f x)=k := by omega
      simp only [Countdown.run,hs,if_true]
      exact ih _ hnext (h.keep x hi hm)
    · simpa [Countdown.run,hs] using hi

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident.Loop
