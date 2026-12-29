import Engine.Library.ShortcutControlLive
import Engine.Library.ShortcutStorePlans
import Engine.Countdown

/-! Split the controller's nonheap branch into individual
indexed regions, using the real guarded splice plan for
its last successful branch. The widened fee includes all
branch and framing actions. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library.ShortcutStoreWords

abbrev PairSaved := HeapWords.QueueState × Counts × List Nat × List Nat × Nat × Nat

def pairIn (x : State) : Nat := inHead (store x) (vertex x)
def pairOut (x : State) : Nat := outHead (store x) (vertex x)

def donePair (x : State) : State :=
  plain x 0 3 (vertex x) (remaining x-1) (notificationCount x) 0 (pairs x) (skipped x)
    (store x) ((active x).set (vertex x) 0) (touched x)

def skipInStep (x : State) : State := plain x 0 2 (vertex x) (remaining x) (notificationCount x) 0
    (pairs x) (skipped x+1) (skipIn (store x) (vertex x)) (active x) (touched x)

def skipOutStep (x : State) : State := plain x 0 2 (vertex x) (remaining x) (notificationCount x) 0
    (pairs x) (skipped x+1) (skipOut (store x) (vertex x)) (active x) (touched x)

abbrev InspectSaved := HeapWords.QueueState × Counts × List Nat × List Nat
abbrev Inspect := State × Nat × Nat × Slot × Slot × Nat

def inspectPrepare (x : State) : SpliceInput × InspectSaved :=
  ((store x,pairIn x,pairOut x),x.1,counts x,active x,touched x)

def inspectFinish (z : (SpliceInput × Slot × Slot) × InspectSaved) : Inspect :=
  ((z.2.1,z.2.2.1,z.1.1.1,z.2.2.2.1,z.2.2.2.2),z.1.1.2.1,z.1.1.2.2,z.1.2.1,z.1.2.2,(slots z.1.1.1).length)

def inspect (x : State) : Inspect := inspectFinish (readBoth (inspectPrepare x).1,(inspectPrepare x).2)

def inspectPlan : Algorithm inspect := ((readBothPlan.first InspectSaved).prepare inspectPrepare).map inspectFinish


-- Sketch: Two fixed-index head reads are retained through two
-- framing actions and one final projection.
theorem inspect_cost (x : State) : inspectPlan.cost x ≤ 11 := by
  change 1+readBothPlan.cost (inspectPrepare x).1+1 ≤ 11
  have h : readBothPlan.cost (inspectPrepare x).1 ≤ 9 := by change 9 ≤ 9; omega
  omega

end Engine.Library.ShortcutControlWords
