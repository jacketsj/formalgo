import Engine.Library.HeapQueueWords
import Engine.Library.ShortcutStoreWords
import Engine.Countdown

/-! # Sparse shortcut elimination microsteps

The controller retains one heap arena, one linked incidence store,
one active-bit vector and one notification buffer. Each step
performs just one heap operation, one dead-head skip, one splice,
or a constant number of scalar and indexed actions. In particular
it never pads an adjacency sweep to the degree of every vertex or
scans all active vertices to find a minimum. A public countdown
makes the control total on malformed inputs. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library.ShortcutStoreWords
open Engine.Library.HeapWords (QueueState Item pushResult popResult queueWork)

/-- Remaining fuel, terminal flag (1 success, 2 failure), phase
(0 seed, 1 select, 2 pair, 3 notify), selected vertex, vertex
count, remaining vertices, seed cursor, notification count,
notification cursor, pairs, skipped, pushes, pops, comparisons. -/
abbrev Counts := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Meta := Counts × Store × List Nat × List Nat
abbrev State := QueueState × Meta

def counts (x : State) : Counts := x.2.1
def fuel (x : State) : Nat := (counts x).1
def flag (x : State) : Nat := (counts x).2.1
def phase (x : State) : Nat := (counts x).2.2.1
def vertex (x : State) : Nat := (counts x).2.2.2.1
def vertices (x : State) : Nat := (counts x).2.2.2.2.1
def remaining (x : State) : Nat := (counts x).2.2.2.2.2.1
def seedCursor (x : State) : Nat := (counts x).2.2.2.2.2.2.1
def notificationCount (x : State) : Nat := (counts x).2.2.2.2.2.2.2.1
def notificationCursor (x : State) : Nat := (counts x).2.2.2.2.2.2.2.2.1
def pairs (x : State) : Nat := (counts x).2.2.2.2.2.2.2.2.2.1
def skipped (x : State) : Nat := (counts x).2.2.2.2.2.2.2.2.2.2.1
def pushes (x : State) : Nat := (counts x).2.2.2.2.2.2.2.2.2.2.2.1
def pops (x : State) : Nat := (counts x).2.2.2.2.2.2.2.2.2.2.2.2.1
def comparisons (x : State) : Nat := (counts x).2.2.2.2.2.2.2.2.2.2.2.2.2

def store (x : State) : Store := x.2.2.1
def active (x : State) : List Nat := x.2.2.2.1
def touched (x : State) : List Nat := x.2.2.2.2

def activeAt (x : State) (v : Nat) : Prop := v < vertices x ∧ Coordinates.read (active x) v = 1
instance (x : State) (v : Nat) : Decidable (activeAt x v) := inferInstanceAs (Decidable (_ ∧ _))

def notification (x : State) : Nat := Coordinates.read (touched x) (notificationCursor x)

def needPush (x : State) : Prop := (phase x = 0 ∧ seedCursor x < vertices x) ∨
  (phase x = 3 ∧ notificationCursor x < notificationCount x ∧ activeAt x (notification x))
instance (x : State) : Decidable (needPush x) := inferInstanceAs (Decidable (_ ∨ _))

def needPop (x : State) : Prop := phase x = 1 ∧ x.1.2.1 ≠ 0
instance (x : State) : Decidable (needPop x) := inferInstanceAs (Decidable (_ ∧ _))

def pushPrepare (x : State) : (QueueState × Item) × Meta :=
  let v := if phase x = 0 then seedCursor x else notification x
  ((x.1,(v,degree (store x) v)),x.2)

def pushFinish (z : HeapWords.PushOutput × Meta) : State :=
  let x : State := (z.1.1,z.2)
  (x.1,(fuel x-1,flag x,phase x,vertex x,vertices x,remaining x,
    if phase x=0 then seedCursor x+1 else seedCursor x,notificationCount x,
    if phase x=3 then notificationCursor x+1 else notificationCursor x,
    pairs x,skipped x,pushes x+1,pops x,comparisons x+z.1.2),store x,active x,touched x)

def pushStep (x : State) : State := pushFinish (pushResult (pushPrepare x).1,x.2)

def popFinish (z : HeapWords.PopOutput × Meta) : State :=
  let x : State := (z.1.1,z.2)
  let v := z.1.2.1.1
  let d := z.1.2.1.2
  let good := if activeAt x v then if degree (store x) v=d then 1 else 0 else 0
  (x.1,(fuel x-1,flag x,if good=1 then 2 else 1,if good=1 then v else vertex x,
    vertices x,remaining x,seedCursor x,0,0,pairs x,skipped x,pushes x,pops x+1,comparisons x+z.1.2.2),
    store x,active x,touched x)

def popStep (x : State) : State := popFinish (popResult x.1,x.2)

def plain (x : State) (f p v rem tc ti a b : Nat) (s : Store) (on ts : List Nat) : State :=
  (x.1,(fuel x-1,f,p,v,vertices x,rem,seedCursor x,tc,ti,a,b,pushes x,pops x,comparisons x),s,on,ts)

def phaseChange (x : State) (f p : Nat) : State :=
  plain x f p (vertex x) (remaining x) (notificationCount x) (notificationCursor x)
    (pairs x) (skipped x) (store x) (active x) (touched x)

def pairStep (x : State) : State :=
  let s := store x
  let v := vertex x
  if degree s v = 0 then
    plain x 0 3 v (remaining x-1) (notificationCount x) 0 (pairs x) (skipped x) s ((active x).set v 0) (touched x)
  else
    let i := inHead s v
    let j := outHead s v
    if i=0 then phaseChange x 2 2 else
    if (slot s i).1 = 0 then
      plain x 0 2 v (remaining x) (notificationCount x) 0 (pairs x) (skipped x+1) (skipIn s v) (active x) (touched x)
    else if j=0 then phaseChange x 2 2 else
    if (slot s j).1 = 0 then
      plain x 0 2 v (remaining x) (notificationCount x) 0 (pairs x) (skipped x+1) (skipOut s v) (active x) (touched x)
    else if used s+2 ≤ (slots s).length ∧ notificationCount x+2 ≤ (touched x).length then
      let a := (slot s i).2.1
      let b := (slot s j).2.1
      let ts := ((touched x).set (notificationCount x) (tail a)).set (notificationCount x+1) (head b)
      plain x 0 2 v (remaining x) (notificationCount x+2) 0 (pairs x+1) (skipped x) (splice s i j) (active x) ts
    else phaseChange x 2 2

def plainStep (x : State) : State :=
  if phase x = 0 then phaseChange x (if remaining x=0 then 1 else 0) 1
  else if phase x = 1 then phaseChange x 2 1
  else if phase x = 2 then pairStep x
  else if notificationCursor x < notificationCount x then
    plain x 0 3 (vertex x) (remaining x) (notificationCount x) (notificationCursor x+1)
      (pairs x) (skipped x) (store x) (active x) (touched x)
  else phaseChange x (if remaining x=0 then 1 else 0) 1

def step (x : State) : State := if needPush x then pushStep x else if needPop x then popStep x else plainStep x

def stepFee (x : State) : Nat := 4*x.1.1+20

def result (x : State) : State := Countdown.output fuel flag step x
def controller := Countdown.controller fuel flag step stepFee

def work (x : State) : Nat := Countdown.work fuel stepFee x

-- Sketch: Every branch performs one microstep and consumes
-- exactly one countdown unit. The public merge depth never
-- changes, so the same fee is valid for every iteration.
theorem step_fuel (x : State) : fuel (step x) = fuel x-1 := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · unfold plainStep
      split_ifs <;> try rfl
      unfold pairStep
      dsimp only
      split_ifs <;> rfl

theorem step_depth (x : State) : (step x).1.1 = x.1.1 := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · unfold plainStep
      split_ifs <;> try rfl
      unfold pairStep
      dsimp only
      split_ifs <;> rfl

theorem solves : controller.Solves (fun x y => y = result x) work := by
  apply Countdown.solves
  · intro x _; exact step_fuel x
  · intro x _; unfold stepFee; rw [step_depth]

end Engine.Library.ShortcutControlWords
