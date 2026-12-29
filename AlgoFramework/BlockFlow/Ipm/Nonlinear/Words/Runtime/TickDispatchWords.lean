import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceTransactionWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTransaction
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Packed
import MachineKit.VerifiedRegionWork

/-! # Physical capped selection followed by a local transaction
The selector returns its existing addressable code and debited fuel
before a local response is required. On a supplied response, dispatch
uses exactly one compiled transaction. Idle, stopped and rejected
codes leave the original mutable state unchanged. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

set_option synthInstance.maxSize 8192

abbrev Static := GlobalBlockTable.Table × PriceTable × Nat
abbrev SelectInput := CappedSelect.Input × Static
abbrev Selected := CappedSelect.Output × Static
abbrev Input := Selected × List Parts
abbrev TickInput := SelectInput × List Parts

def select (x : SelectInput) : Selected := (CappedSelect.output x.1,x.2)
noncomputable def selectRegion : VerifiedRegion select := CappedSelect.region.first Static

def result (x : Input) : CappedSelect.Result := x.1.1.1
def code (x : Input) : Nat := (result x).1
def fuel (x : Input) : Nat := (result x).2
def env (x : Input) : CappedSelect.Env := x.1.1.2.1
def state (x : Input) : Mutable := x.1.1.2.2

def withState (x : Input) (z : Mutable) : Input := (((result x,env x,z),x.1.2),x.2)

def priceHit (x : Input) : Prop := code x<(env x).1.1
instance (x : Input) : Decidable (priceHit x) := inferInstanceAs (Decidable (_<_))
def blockHit (x : Input) : Prop := code x<CappedSelect.options (env x)
instance (x : Input) : Decidable (blockHit x) := inferInstanceAs (Decidable (_<_))
def blockIndex (x : Input) : Nat := code x-(env x).1.1

def priceArgs (x : Input) : PriceTransactionWords.Input :=
  ((x.1.2.2.1,x.1.2.2.2,state x,code x),(env x).1)
def blockArgs (x : Input) : GlobalBlockTable.Transaction.Input :=
  ((x.1.2.1,blockIndex x),x.1.2.2.1,x.1.2.2.2,(env x).1,state x,x.2)

def priceStep (x : Input) : Input := withState x (PriceTransactionWords.output (priceArgs x)).1
def blockStep (x : Input) : Input := withState x (GlobalBlockTable.Transaction.output (blockArgs x)).1

abbrev PriceRest := CappedSelect.Result × CappedSelect.Env × GlobalBlockTable.Table × List Parts
abbrev PriceFrame := PriceTransactionWords.Input × PriceRest
abbrev PriceOut := (Mutable × PriceTransactionWords.Retained) × PriceRest

def priceFrame (x : Input) : PriceFrame := (priceArgs x,result x,env x,x.1.2.1,x.2)
def priceFinish (x : PriceOut) : Input :=
  (((x.2.1,x.2.2.1,x.1.1),x.2.2.2.1,x.1.2.1,x.1.2.2.1),x.2.2.2.2)

noncomputable def priceFrameRegion : VerifiedRegion priceFrame := verified_action(priceFrame)
noncomputable def priceFinishRegion : VerifiedRegion priceFinish := verified_action(priceFinish)
noncomputable def priceRegion : VerifiedRegion priceStep :=
  ((priceFrameRegion.thenDo (PriceTransactionWords.region.first PriceRest)).thenDo priceFinishRegion).congr
    (fun _ => rfl)

theorem price_cost (x : Input) : priceRegion.plan.cost x=PriceTransactionWords.work (priceArgs x)+2 := by
  change 1+PriceTransactionWords.work (priceArgs x)+1=_
  omega

abbrev BlockRest := CappedSelect.Result × CappedSelect.Env
abbrev BlockFrame := GlobalBlockTable.Transaction.Input × BlockRest
abbrev BlockOut := (Mutable × GlobalBlockTable.Transaction.Retained) × BlockRest

def blockFrame (x : Input) : BlockFrame := (blockArgs x,result x,env x)
def blockFinish (x : BlockOut) : Input :=
  let k := x.1.2
  (((x.2.1,x.2.2,x.1.1),k.1.1,k.2.1,k.2.2.1),k.2.2.2.2)

noncomputable def blockFrameRegion : VerifiedRegion blockFrame := verified_action(blockFrame)
noncomputable def blockFinishRegion : VerifiedRegion blockFinish := verified_action(blockFinish)
noncomputable def blockRegion : VerifiedRegion blockStep :=
  ((blockFrameRegion.thenDo (GlobalBlockTable.Transaction.region.first BlockRest)).thenDo blockFinishRegion).congr
    (fun _ => rfl)

theorem block_cost (x : Input) : blockRegion.plan.cost x=GlobalBlockTable.Transaction.work (blockArgs x)+2 := by
  change 1+GlobalBlockTable.Transaction.region.plan.cost (blockArgs x)+1=_
  rw [GlobalBlockTable.Transaction.region_cost]
  omega

def dispatch (x : Input) : Input := if priceHit x then priceStep x else if blockHit x then blockStep x else x
noncomputable def priceProbe : CheckedProbe priceHit := compile_checked_probe(priceHit)
noncomputable def blockProbe : CheckedProbe blockHit := compile_checked_probe(blockHit)
noncomputable def noOp : VerifiedRegion (fun x : Input => x) := verified_action(fun x : Input => x)

noncomputable def dispatchRegion : VerifiedRegion dispatch :=
  VerifiedRegion.branch priceHit priceProbe priceRegion
    (VerifiedRegion.branch blockHit blockProbe blockRegion noOp)

def dispatchWork (x : Input) : Nat :=
  if priceHit x then PriceTransactionWords.work (priceArgs x)+3
  else if blockHit x then GlobalBlockTable.Transaction.work (blockArgs x)+4 else 3

theorem dispatch_cost (x : Input) : dispatchRegion.plan.cost x=dispatchWork x := by
  unfold dispatchRegion dispatchWork
  rw [VerifiedRegion.branch_cost]
  by_cases hp : priceHit x
  · simp only [hp,if_true,price_cost]
    omega
  · rw [if_neg hp,if_neg hp,VerifiedRegion.branch_cost]
    by_cases hb : blockHit x
    · simp only [hb,if_true,block_cost]
      omega
    · rw [if_neg hb,if_neg hb]
      rfl

def tick (x : TickInput) : Input := dispatch (select x.1,x.2)
noncomputable def region : VerifiedRegion tick := (selectRegion.first (List Parts)).thenDo dispatchRegion

def work (x : TickInput) : Nat := CappedSelect.work x.1.1+dispatchWork (select x.1,x.2)

theorem region_cost (x : TickInput) : region.plan.cost x=work x := by
  change CappedSelect.work x.1.1+dispatchRegion.plan.cost (select x.1,x.2)=_
  rw [dispatch_cost]
  rfl

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : TickInput) (y : Input) => y=tick x⟩ (fun x => C*total work x) := by
  obtain ⟨C,h⟩ := region.word
  exact ⟨C,by simpa only [show region.plan.cost=work from funext region_cost] using h⟩
#machine_check word

-- Selection code, residual fuel, immutable tables and answer are the
-- same on every dispatch path. Only the live mutable state changes.
theorem dispatch_retained (x : Input) : dispatch x=withState x (state (dispatch x)) := by
  unfold dispatch
  split
  · simp [priceStep,withState,state]
  · split
    · simp [blockStep,withState,state]
    · rfl

theorem dispatch_price (x : Input) (hp : priceHit x) :
    state (dispatch x)=applyPrice (env x).1 (state x) (x.1.2.2.1.update x.1.2.2.2 (state x) (code x)) := by
  rw [dispatch,if_pos hp]
  rfl

theorem dispatch_block (y : CappedSelect.Output) (rows : List LocalBlock.Data)
    (pt : PriceTable) (n : Nat) (ans : List Parts)
    (hp : ¬priceHit ((y,GlobalBlockTable.pack rows,pt,n),ans))
    (hb : blockHit ((y,GlobalBlockTable.pack rows,pt,n),ans))
    (hi : blockIndex ((y,GlobalBlockTable.pack rows,pt,n),ans)<rows.length) :
    let x : Input := ((y,GlobalBlockTable.pack rows,pt,n),ans)
    state (dispatch x)=Update.apply ((env x).1,blockIndex x,
      (LocalBlock.emit pt n rows[blockIndex x] (state x) ans).1,
      (LocalBlock.emit pt n rows[blockIndex x] (state x) ans).2,state x) := by
  dsimp only
  rw [dispatch,if_neg hp,if_pos hb]
  exact GlobalBlockTable.Transaction.state_of rows hi pt n y.2.1.1 y.2.2 ans

theorem dispatch_idle (x : Input) (h : CappedSelect.options (env x) ≤ code x) : dispatch x=x := by
  have hp : ¬priceHit x := by unfold priceHit CappedSelect.options at *; omega
  have hb : ¬blockHit x := Nat.not_lt.mpr h
  simp [dispatch,hp,hb]

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords
