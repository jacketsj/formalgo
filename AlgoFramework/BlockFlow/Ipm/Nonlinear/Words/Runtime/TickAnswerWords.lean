import BlockFlow.Ipm.Nonlinear.Words.Runtime.TickDispatchLaws
import Engine.PlanAllocation
import MachineKit.VerifiedRegionWork
import MachineKit.MovingRegion

/-! # Call the local answer only after a funded block selection
The callback receives the addressable result with its original
static and dynamic frames. The callback's returned array is retained
through the local transaction and then released. Non-block branches
allocate an explicitly charged empty answer instead. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Answer
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open MachineKit.Control Formalgo Formalgo.Lib.IR MachineKit.Portable

set_option synthInstance.maxSize 8192

abbrev Provider := Selected → List Parts

def activeBlock (s : Selected) : Prop := s.1.2.1.1.1 ≤ s.1.1.1 ∧ s.1.1.1 < CappedSelect.options s.1.2.1
instance (s : Selected) : Decidable (activeBlock s) := by unfold activeBlock; infer_instance

noncomputable def activeProbe : CheckedProbe activeBlock := compile_checked_probe(activeBlock)

def answer (f : Provider) (s : Selected) : List Parts := if activeBlock s then f s else []

def emptyPlan : Algorithm (fun s : Selected => (s,([] : List Parts))) :=
  Algorithm.appendRowsDefault Parts (fun _ : Selected => 0)

theorem empty_cost (s : Selected) : emptyPlan.cost s ≤ 1 := Nat.le_refl 1

noncomputable def emptyRegion : VerifiedRegion (fun s : Selected => (s,([] : List Parts))) :=
  verified_bounded(emptyPlan,(fun _ : Selected => 1),empty_cost)

variable {f : Provider} (provider : VerifiedRegion (fun s : Selected => (s,f s)))

noncomputable def answerRegion : VerifiedRegion (fun s : Selected => (s,answer f s)) :=
  (VerifiedRegion.branch activeBlock activeProbe provider emptyRegion).congr (fun s => by
    unfold answer
    split <;> rfl)

def complete (f : Provider) (s : Selected) : Selected := (dispatch (s,answer f s)).1

noncomputable def finishCode := compile_moving_region((Algorithm.act (fun x : Input => x.1)).kernel)

noncomputable def finishRegion : VerifiedRegion (fun x : Input => x.1) :=
  VerifiedRegion.action (fun x : Input => x.1) finishCode

noncomputable def completeRegion : VerifiedRegion (complete f) :=
  (((answerRegion provider).thenDo dispatchRegion).thenDo finishRegion).congr (fun _ => rfl)

def completeWork (s : Selected) : Nat :=
  1+(if activeBlock s then provider.plan.cost s else 1)+dispatchWork (s,answer f s)+1

theorem answer_cost (s : Selected) : (answerRegion provider).plan.cost s =
    1+(if activeBlock s then provider.plan.cost s else 1) := by
  unfold answerRegion
  rw [VerifiedRegion.congr_cost,VerifiedRegion.branch_cost]
  rfl

theorem complete_cost (s : Selected) : (completeRegion provider).plan.cost s=completeWork provider s := by
  unfold completeRegion
  simp only [VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,answer_cost,dispatch_cost]
  rfl

-- The eligible block branch agrees with the two dispatch tests,
-- independently of the contents or length of the answer array.
theorem active_iff (s : Selected) (ans : List Parts) :
    activeBlock s ↔ ¬priceHit (s,ans) ∧ blockHit (s,ans) := by
  change (s.1.2.1.1.1≤ s.1.1.1 ∧ s.1.1.1< CappedSelect.options s.1.2.1) ↔
    (¬s.1.1.1< s.1.2.1.1.1 ∧ s.1.1.1< CappedSelect.options s.1.2.1)
  omega

theorem complete_price (s : Selected) (h : priceHit (s,[])) :
    complete f s=(priceStep (s,[])).1 := by
  have hn : ¬activeBlock s := fun hb => (active_iff s []).mp hb |>.1 h
  simp [complete,answer,hn,dispatch,h]

theorem complete_block (s : Selected) (h : activeBlock s) :
    complete f s=(blockStep (s,f s)).1 := by
  obtain ⟨hp,hb⟩ := (active_iff s (f s)).mp h
  simp [complete,answer,h,dispatch,hp,hb]

theorem complete_idle (s : Selected) (h : CappedSelect.options s.1.2.1 ≤ s.1.1.1) : complete f s=s := by
  have hn : ¬activeBlock s := by unfold activeBlock; omega
  have hw : dispatch (s,([] : List Parts))=(s,[]) := dispatch_idle _ h
  simp [complete,answer,hn,hw]

theorem completeWork_price (s : Selected) (h : priceHit (s,[])) :
    completeWork provider s=PriceTransactionWords.work (priceArgs (s,[]))+6 := by
  have hn : ¬activeBlock s := fun hb => (active_iff s []).mp hb |>.1 h
  simp [completeWork,answer,hn,dispatchWork,h]
  omega

theorem completeWork_block (s : Selected) (h : activeBlock s) :
    completeWork provider s=provider.plan.cost s+GlobalBlockTable.Transaction.work (blockArgs (s,f s))+6 := by
  obtain ⟨hp,hb⟩ := (active_iff s (f s)).mp h
  simp [completeWork,answer,h,dispatchWork,hp,hb]
  omega

theorem completeWork_idle (s : Selected) (h : CappedSelect.options s.1.2.1 ≤ s.1.1.1) :
    completeWork provider s=6 := by
  have hn : ¬activeBlock s := by unfold activeBlock; omega
  have hb : ¬blockHit (s,[]) := Nat.not_lt.mpr h
  have hp : ¬priceHit (s,[]) := by
    change ¬s.1.1.1< s.1.2.1.1.1
    unfold CappedSelect.options at h
    omega
  simp [completeWork,answer,hn,dispatchWork,hp,hb]

-- Every completed branch retains the selector result and immutable
-- source data. The mutable state is the only field allowed to change.
theorem complete_retained (s : Selected) : complete f s =
    ((s.1.1,s.1.2.1,(complete f s).1.2.2),s.2) := by
  unfold complete
  have he := congrArg Prod.fst (dispatch_retained (s,answer f s))
  exact he

def tick (f : Provider) (x : SelectInput) : Selected := complete f (select x)

noncomputable def region : VerifiedRegion (tick f) := selectRegion.thenDo (completeRegion provider)

def work (x : SelectInput) : Nat := CappedSelect.work x.1+completeWork provider (select x)

theorem region_cost (x : SelectInput) : (region provider).plan.cost x=work provider x := by
  change CappedSelect.work x.1+(completeRegion provider).plan.cost (select x)=_
  rw [complete_cost]
  rfl

theorem word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : SelectInput) (y : Selected) => y=tick f x⟩ (fun x => C*total (work provider) x) := by
  obtain ⟨C,h⟩ := (region provider).word
  exact ⟨C,by simpa only [show (region provider).plan.cost=work provider from funext (region_cost provider)] using h⟩
-- A closed instantiation checks the concrete reusable controller.
theorem empty_word : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : SelectInput) (y : Selected) => y=tick (fun _ => []) x⟩ (fun x => C*total (work emptyRegion) x) :=
  word emptyRegion
#machine_check empty_word

end BlockFlow.Ipm.Nonlinear.Words.Runtime.TickWords.Answer
