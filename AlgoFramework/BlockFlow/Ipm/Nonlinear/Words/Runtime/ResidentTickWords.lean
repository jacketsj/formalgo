import BlockFlow.Ipm.Nonlinear.Words.Runtime.TickAnswerWords
import MachineKit.VerifiedRegionWork

/-! # One tick on a resident trial tape
The tape, immutable solver frames and mutable numerical state are
stored once. An active tick reads exactly one draw pair at its cursor,
uses the addressable selector and the funded response callback, and
updates the state, fuel and terminal status. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

set_option synthInstance.maxSize 16384

abbrev DrawWord := Nat × Nat
abbrev Fixed := CappedSelect.Env × Static
/-- Cursor, remaining block fuel, terminal status (0 running,
1 stopped, 2 rejected), and the resident tape horizon. -/
abbrev Control := Nat × Nat × Nat × Nat
abbrev State := Fixed × Control × Mutable × List DrawWord
abbrev TapeFrame := List DrawWord × Nat × Nat
abbrev RequestFrame := SelectInput × TapeFrame
abbrev ReplyFrame := Selected × TapeFrame

def cursor (x : State) := x.2.1.1
def fuel (x : State) := x.2.1.2.1
def status (x : State) := x.2.1.2.2.1
def horizon (x : State) := x.2.1.2.2.2
def more (x : State) : Prop := status x=0 ∧ cursor x<horizon x
instance (x : State) : Decidable (more x) := by unfold more; infer_instance

/-- Initialize the count from the actual resident tape, at a single
charged frame action. Future guard tests read only scalar controls. -/
abbrev Initial := Fixed × Nat × Mutable × List DrawWord

def init (x : Initial) : State := (x.1,(0,x.2.1,0,x.2.2.2.length),x.2.2.1,x.2.2.2)

noncomputable def initRegion : VerifiedRegion init := verified_action(init)

theorem init_horizon (x : Initial) : horizon (init x)=(init x).2.2.2.length := rfl

def request (x : State) : SelectInput :=
  ((x.1.1,fuel x,x.2.2.1,Storage.read x.2.2.2 (cursor x)),x.1.2)

def prepare (x : State) : RequestFrame := (request x,x.2.2.2,cursor x,horizon x)

def terminal (s : Selected) : Nat :=
  if s.1.1.1=CappedSelect.stopCode s.1.2.1 then 1 else
  if s.1.1.1=CappedSelect.rejectCode s.1.2.1 then 2 else 0

def finish (x : ReplyFrame) : State :=
  ((x.1.1.2.1,x.1.2),(x.2.2.1+1,x.1.1.1.2,terminal x.1,x.2.2.2),x.1.1.2.2,x.2.1)

variable {f : Answer.Provider} (provider : VerifiedRegion (fun s : Selected => (s,f s)))

def activeStep (f : Answer.Provider) (x : State) : State :=
  finish (Answer.tick f (request x),x.2.2.2,cursor x,horizon x)

noncomputable def prepareRegion : VerifiedRegion prepare := verified_action(prepare)
noncomputable def finishRegion : VerifiedRegion finish := verified_action(finish)
noncomputable def activeRegion : VerifiedRegion (activeStep f) :=
  ((prepareRegion.thenDo ((Answer.region provider).first TapeFrame)).thenDo finishRegion).congr (fun _ => rfl)

def activeWork (x : State) : Nat := Answer.work provider (request x)+2

theorem active_cost (x : State) : (activeRegion provider).plan.cost x=activeWork provider x := by
  change 1+(Answer.region provider).plan.cost (request x)+1=_
  rw [Answer.region_cost]
  unfold activeWork
  omega

def step (f : Answer.Provider) (x : State) : State := if more x then activeStep f x else x
noncomputable def probe : CheckedProbe more := compile_checked_probe(more)
noncomputable def noOp : VerifiedRegion (fun x : State => x) := verified_action(fun x : State => x)
noncomputable def region : VerifiedRegion (step f) := VerifiedRegion.branch more probe (activeRegion provider) noOp

def work (x : State) : Nat := if more x then activeWork provider x+1 else 2

theorem region_cost (x : State) : (region provider).plan.cost x=work provider x := by
  unfold region work
  rw [VerifiedRegion.branch_cost,active_cost]
  change 1+(if more x then activeWork provider x else 1)=_
  split <;> omega

-- This guard and activeRegion also support a resident loop without a
-- repeated stopped/cursor test inside its body.
theorem active_cursor (x : State) : cursor (activeStep f x)=cursor x+1 := rfl

theorem active_tape (x : State) : (activeStep f x).2.2.2=x.2.2.2 := rfl

theorem active_fixed (x : State) : (activeStep f x).1=x.1 := by
  unfold activeStep finish Answer.tick
  rw [Answer.complete_retained (select (request x))]
  change ((select (request x)).1.2.1,(select (request x)).2)=_
  unfold select
  rw [CappedSelect.retained]
  rfl

theorem active_selected (x : State) :
    (fuel (activeStep f x),status (activeStep f x)) =
      ((CappedSelect.output (request x).1).1.2,terminal (select (request x))) := by
  unfold activeStep finish fuel status Answer.tick terminal
  rw [Answer.complete_retained (select (request x))]
  rfl

-- The charged block count follows the sampler debit exactly, even
-- on the rejected and stopped branches.
private theorem debit_credit (e : CappedSelect.Env) (b j : Nat) :
    (if e.1.1 ≤ CappedSelect.code e b j ∧ CappedSelect.code e b j < CappedSelect.options e then 1 else 0)+
      CappedSelect.debit e b j=b := by
  by_cases hp : j<e.1.1
  · have hnp : ¬e.1.1≤j := Nat.not_le.mpr hp
    simp [CappedSelect.code,CappedSelect.debit,hp,hnp]
  by_cases hb : j<CappedSelect.options e
  · by_cases hf : b=0
    · simp [CappedSelect.code,CappedSelect.debit,hp,hb,hf,CappedSelect.rejectCode]
    · have hge : e.1.1≤j := Nat.le_of_not_gt hp
      simp [CappedSelect.code,CappedSelect.debit,hp,hb,hf,hge]
      omega
  · simp [CappedSelect.code,CappedSelect.debit,hp,hb,CappedSelect.idleCode]

private theorem selector_credit (x : CappedSelect.Input) (s : Static) :
    (if Answer.activeBlock (CappedSelect.output x,s) then 1 else 0)+(CappedSelect.output x).1.2=x.2.1 := by
  unfold CappedSelect.output
  split
  · simp [Answer.activeBlock,CappedSelect.stoppedOutput,CappedSelect.stopCode]
  · exact debit_credit x.1 x.2.1 (sample (CappedSelect.request x))

theorem active_fuel_charge (x : State) :
    (if Answer.activeBlock (select (request x)) then 1 else 0)+fuel (activeStep f x)=fuel x := by
  have h := congrArg Prod.fst (active_selected (f:=f) x)
  change fuel (activeStep f x)=(CappedSelect.output (request x).1).1.2 at h
  rw [h]
  exact selector_credit (request x).1 (request x).2

theorem active_fuel (x : State) : fuel (activeStep f x)≤fuel x :=
  (Nat.le_add_left _ _).trans_eq (active_fuel_charge (f:=f) x)

theorem active_horizon (x : State) : horizon (activeStep f x)=horizon x := rfl

def remaining (x : State) : Nat := horizon x-cursor x

theorem active_remaining (x : State) (h : more x) : remaining (activeStep f x)+1=remaining x := by
  have hi : cursor x<horizon x := h.2
  unfold remaining
  rw [active_horizon,active_cursor]
  omega

theorem step_inactive (x : State) (h : ¬more x) : step f x=x := by simp [step,h]

theorem step_active (x : State) (h : more x) : step f x=activeStep f x := by simp [step,h]

theorem step_cursor (x : State) : cursor x≤cursor (step f x) := by
  unfold step
  split
  · rw [active_cursor]
    omega
  · rfl

theorem step_fixed (x : State) : (step f x).1=x.1 := by
  unfold step
  split
  · exact active_fixed x
  · rfl

theorem step_tape (x : State) : (step f x).2.2.2=x.2.2.2 := by
  unfold step
  split <;> rfl

theorem step_horizon (x : State) : horizon (step f x)=horizon x := by
  unfold step
  split <;> rfl

theorem horizon_preserved (x : State) (h : horizon x=x.2.2.2.length) :
    horizon (step f x)=(step f x).2.2.2.length := by rw [step_horizon,step_tape,h]

theorem step_fuel (x : State) : fuel (step f x)≤fuel x := by
  unfold step
  split
  · exact active_fuel x
  · rfl

-- The public block allowance covers both the actual answer call
-- and the selected global transaction. It is needed only on the
-- branch that consumes one unit of block fuel.
theorem activeWork_le (x : State) (P B : Nat)
    (hp : priceHit (select (request x),[]) → PriceTransactionWords.work (priceArgs (select (request x),[]))≤P)
    (hb : Answer.activeBlock (select (request x)) →
      provider.plan.cost (select (request x))+
        GlobalBlockTable.Transaction.work (blockArgs (select (request x),f (select (request x))))≤B) :
    activeWork provider x≤CappedSelect.work (request x).1+P+8+
      (if Answer.activeBlock (select (request x)) then B else 0) := by
  let s := select (request x)
  change CappedSelect.work (request x).1+Answer.completeWork provider s+2≤
    CappedSelect.work (request x).1+P+8+(if Answer.activeBlock s then B else 0)
  by_cases h : Answer.activeBlock s
  · have hu := hb h
    change provider.plan.cost s+GlobalBlockTable.Transaction.work (blockArgs (s,f s))≤B at hu
    rw [Answer.completeWork_block provider s h,if_pos h]
    omega
  · rw [if_neg h]
    by_cases hpr : priceHit (s,[])
    · have hu := hp hpr
      change PriceTransactionWords.work (priceArgs (s,[]))≤P at hu
      rw [Answer.completeWork_price provider s hpr]
      omega
    · have hopt : CappedSelect.options s.1.2.1 ≤ s.1.1.1 := by
        apply Nat.le_of_not_gt
        intro hz
        exact h ((Answer.active_iff s []).mpr ⟨hpr,hz⟩)
      rw [Answer.completeWork_idle provider s hopt]
      omega

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : State) (y : State) => y=step f x⟩ (fun x => C*total (work provider) x) := by
  obtain ⟨C,h⟩ := (region provider).word
  exact ⟨C,by simpa only [show (region provider).plan.cost=work provider from funext (region_cost provider)] using h⟩

theorem empty_word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : State) (y : State) => y=step (fun _ => []) x⟩ (fun x => C*total (work Answer.emptyRegion) x) :=
  word Answer.emptyRegion
#machine_check empty_word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Resident
