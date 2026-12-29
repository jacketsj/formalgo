import Engine.Library.ShortcutControlInspect

/-! The inspected pairing branches use only the cached head records and the shared splice plan. -/

namespace Engine.Library.ShortcutControlWords
open Engine Engine.Library.ShortcutStoreWords

def splicePrepare (z : Inspect) : SpliceInput × PairSaved :=
  let x := z.1
  ((store x,z.2.1,z.2.2.1),x.1,counts x,active x,touched x,tail z.2.2.2.1.2.1,head z.2.2.2.2.1.2.1)

def spliceFinish (y : ShortcutStoreWords.Store × PairSaved) : State :=
  let x : State := (y.2.1,y.2.2.1,y.1,y.2.2.2.1,y.2.2.2.2.1)
  let u := y.2.2.2.2.2.1
  let v := y.2.2.2.2.2.2
  let ts := ((touched x).set (notificationCount x) u).set (notificationCount x+1) v
  plain x 0 2 (vertex x) (remaining x) (notificationCount x+2) 0 (pairs x+1) (skipped x) (store x) (active x) ts

def spliceStep (z : Inspect) : State := spliceFinish (splice (splicePrepare z).1.1 (splicePrepare z).1.2.1 (splicePrepare z).1.2.2,(splicePrepare z).2)

def spliceStepPlan : Algorithm spliceStep := ((splicePlan.first PairSaved).prepare splicePrepare).map spliceFinish

def roomPair (z : Inspect) : Prop := used (store z.1)+2 ≤ z.2.2.2.2.2 ∧ notificationCount z.1+2 ≤ (touched z.1).length
instance (z : Inspect) : Decidable (roomPair z) := inferInstanceAs (Decidable (_ ∧ _))

def skipInspectedIn (z : Inspect) : State :=
  let x := z.1
  let s := store x
  let s' : ShortcutStoreWords.Store := (used s,slots s,(inHeads s).set (vertex x) z.2.2.2.1.2.2.1,outHeads s,degrees s)
  plain x 0 2 (vertex x) (remaining x) (notificationCount x) 0 (pairs x) (skipped x+1) s' (active x) (touched x)

def skipInspectedOut (z : Inspect) : State :=
  let x := z.1
  let s := store x
  let s' : ShortcutStoreWords.Store := (used s,slots s,inHeads s,(outHeads s).set (vertex x) z.2.2.2.2.1.2.2.2,degrees s)
  plain x 0 2 (vertex x) (remaining x) (notificationCount x) 0 (pairs x) (skipped x+1) s' (active x) (touched x)

def pairInspected (z : Inspect) : State :=
  if degree (store z.1) (vertex z.1)=0 then donePair z.1
  else if z.2.1=0 then phaseChange z.1 2 2
  else if z.2.2.2.1.1=0 then skipInspectedIn z
  else if z.2.2.1=0 then phaseChange z.1 2 2
  else if z.2.2.2.2.1.1=0 then skipInspectedOut z
  else if roomPair z then spliceStep z else phaseChange z.1 2 2

def inspectedPlan : Algorithm pairInspected :=
  Algorithm.branch (fun z : Inspect => degree (store z.1) (vertex z.1)=0) (Algorithm.act (fun z : Inspect => donePair z.1))
    (Algorithm.branch (fun z : Inspect => z.2.1=0) (Algorithm.act (fun z : Inspect => phaseChange z.1 2 2))
      (Algorithm.branch (fun z : Inspect => z.2.2.2.1.1=0) (Algorithm.act skipInspectedIn)
        (Algorithm.branch (fun z : Inspect => z.2.2.1=0) (Algorithm.act (fun z : Inspect => phaseChange z.1 2 2))
          (Algorithm.branch (fun z : Inspect => z.2.2.2.2.1.1=0) (Algorithm.act skipInspectedOut)
            (Algorithm.branch roomPair spliceStepPlan (Algorithm.act (fun z : Inspect => phaseChange z.1 2 2)))))))

def pairPlan : Algorithm pairStep := (inspectPlan.thenDo inspectedPlan).congr (by intro x; rfl)


-- Sketch: Six guarded choices precede at most one full
-- splice. The extra framing actions retain endpoint labels.
theorem inspected_cost (z : Inspect) : inspectedPlan.cost z ≤ 48 := by
  change 1+max 1 (1+max 1 (1+max 1 (1+max 1 (1+max 1 (1+max (1+splicePlan.cost (splicePrepare z).1+1) 1))))) ≤ 48
  have h := splice_cost (splicePrepare z).1
  omega

theorem pair_cost (x : State) : pairPlan.cost x ≤ 59 := by
  change inspectPlan.cost x+inspectedPlan.cost (inspect x) ≤ _
  exact Nat.add_le_add (inspect_cost x) (inspected_cost _)

end Engine.Library.ShortcutControlWords
