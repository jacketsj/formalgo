import Engine.Library.ShortcutControlPair
import Engine.Countdown

/-! The complete microstep dispatch charges the actual inspected pairing and heap subprograms. -/

namespace Engine.Library.ShortcutControlWords
open Engine Engine.Library.ShortcutStoreWords

def endPhase (x : State) : State := phaseChange x (if remaining x=0 then 1 else 0) 1

def skipNotify (x : State) : State := plain x 0 3 (vertex x) (remaining x) (notificationCount x)
    (notificationCursor x+1) (pairs x) (skipped x) (store x) (active x) (touched x)

def plainPlan : Algorithm plainStep := Algorithm.branch (fun x : State => phase x=0) (Algorithm.act endPhase)
  (Algorithm.branch (fun x : State => phase x=1) (Algorithm.act (fun x => phaseChange x 2 1))
    (Algorithm.branch (fun x : State => phase x=2) pairPlan
      (Algorithm.branch (fun x : State => notificationCursor x<notificationCount x) (Algorithm.act skipNotify) (Algorithm.act endPhase))))

def pushPlan : Algorithm pushStep := ((HeapWords.pushPlan.first Meta).prepare pushPrepare).map pushFinish

def popPlan : Algorithm popStep := ((HeapWords.popPlan.first Meta).prepare id).map popFinish

abbrev StepFrame := State × Nat × Nat

def stepFrame (x : State) : StepFrame := (x,if needPush x then 1 else 0,if needPop x then 1 else 0)

def stepPlan : Algorithm step :=
  ((Algorithm.branch (fun z : StepFrame => z.2.1=1) (pushPlan.prepare (fun z : StepFrame => z.1))
    (Algorithm.branch (fun z : StepFrame => z.2.2=1) (popPlan.prepare (fun z : StepFrame => z.1))
      (plainPlan.prepare (fun z : StepFrame => z.1)))).prepare stepFrame).congr
      (by
        intro x
        by_cases hp : needPush x
        · simp only [stepFrame, hp, if_true,step]
        · by_cases hq : needPop x
          · simp only [stepFrame,hp,hq,if_false,if_true,step,Nat.zero_ne_one]
          · simp only [stepFrame,hp,hq,if_false,step,Nat.zero_ne_one])

def fee (x : State) : Nat := 4*x.1.1+96

def controllerFull := Countdown.controller fuel flag step fee

def fullWork (x : State) : Nat := Countdown.work fuel fee x

-- Sketch: The local splice uses sixteen metered actions;
-- branch guards add constant overhead. Both heap calls use
-- the two original fixed-depth passes, and every branch
-- fits the same public padded fee.
set_option maxHeartbeats 10000000 in
-- Unfold only the constant-depth plan cost expression.
theorem step_cost (x : State) : stepPlan.cost x ≤ fee x := by
  have hbound (z : HeapWords.Input) : HeapWords.countedPlan.cost z ≤ HeapWords.countedWork z := by
    change (1+(2*HeapWords.depth z+3+1))+(1+(1+(2*HeapWords.depth (HeapWords.descended z).1+3+1)))+1 ≤ _
    rw [HeapWords.descended_depth]
    unfold HeapWords.countedWork
    omega
  have hpush : pushPlan.cost x ≤ 4*x.1.1+16 := by
    change 1+(1+HeapWords.countedPlan.cost (HeapWords.pushPrepare (pushPrepare x).1)+1)+1 ≤ _
    have h := hbound (HeapWords.pushPrepare (pushPrepare x).1)
    change HeapWords.countedPlan.cost (HeapWords.pushPrepare (pushPrepare x).1) ≤ 4*x.1.1+12 at h
    omega
  have hpop : popPlan.cost x ≤ 4*x.1.1+16 := by
    change 1+(1+HeapWords.countedPlan.cost (HeapWords.popPrepare x.1).1+1)+1 ≤ _
    have h := hbound (HeapWords.popPrepare x.1).1
    change HeapWords.countedPlan.cost (HeapWords.popPrepare x.1).1 ≤ 4*x.1.1+12 at h
    omega
  have hplain : plainPlan.cost x ≤ 62 := by
    change 1+max 1 (1+max 1 (1+max (pairPlan.cost x) (1+max 1 1))) ≤ _
    have h := pair_cost x
    omega
  change 1+(1+max (1+pushPlan.cost x) (1+max (1+popPlan.cost x) (1+plainPlan.cost x))) ≤ _
  unfold fee
  omega

theorem full_solves : controllerFull.Solves (fun x y => y=result x) fullWork := by
  apply Countdown.solves
  · intro x _; exact step_fuel x
  · intro x _; unfold fee; rw [step_depth]

end Engine.Library.ShortcutControlWords
