import Engine.Library.ShortcutStoreLive
import Engine.Algorithm

/-! Explicit guarded store regions avoid unfolding the
complete piecewise splice into every destination field.
They expose each slot, link, and degree update once. -/

namespace Engine.Library.ShortcutStoreWords

open Engine

abbrev InsertInput := Store × Record
abbrev EraseInput := Store × Nat

def hasRoom (x : InsertInput) : Prop := used x.1 < (slots x.1).length
instance (x : InsertInput) : Decidable (hasRoom x) := inferInstanceAs (Decidable (_ < _))

def insertFresh (x : InsertInput) : Store :=
  let s := x.1
  let r := x.2
  let h := used s+1
  (h,(slots s).set (used s) (1,r,inHead s (head r),outHead s (tail r)),
    (inHeads s).set (head r) h,(outHeads s).set (tail r) h,incDeg (degrees s) r)

def insertFrame (x : InsertInput) : InsertInput × Nat := (x,(slots x.1).length)

def frameRoom (x : InsertInput × Nat) : Prop := used x.1.1 < x.2
instance (x : InsertInput × Nat) : Decidable (frameRoom x) := inferInstanceAs (Decidable (_ < _))

def insertPlan : Algorithm (fun x : InsertInput => insert x.1 x.2) :=
  (Algorithm.branch frameRoom (Algorithm.act (fun x : InsertInput × Nat => insertFresh x.1)) (Algorithm.act (fun x : InsertInput × Nat => x.1.1))).prepare insertFrame

def slotPlan : Algorithm (fun x : EraseInput => (x,slot x.1 x.2)) :=
  (Algorithm.branch (fun x : EraseInput => x.2=0) (Algorithm.act (fun x : EraseInput => (x,(default : Slot))))
    (Algorithm.branch (fun x : EraseInput => x.2 ≤ used x.1)
      (Algorithm.act (fun x : EraseInput => (x,Coordinates.read (slots x.1) (x.2-1))))
      (Algorithm.act (fun x : EraseInput => (x,(default : Slot)))))).congr
        (by intro x; unfold slot; split_ifs <;> rfl)

def isLive (x : EraseInput × Slot) : Prop := x.2.1 = 1
instance (x : EraseInput × Slot) : Decidable (isLive x) := inferInstanceAs (Decidable (_ = _))

def eraseLive (x : EraseInput × Slot) : Store :=
  let s := x.1.1
  let r := x.2
  (used s,(slots s).set (x.1.2-1) (0,r.2),inHeads s,outHeads s,decDeg (degrees s) r.2.1)

def erasePreparedPlan : Algorithm (fun x : EraseInput × Slot => if isLive x then eraseLive x else x.1.1) :=
  Algorithm.branch isLive (Algorithm.act eraseLive) (Algorithm.act (fun x : EraseInput × Slot => x.1.1))

def erasePlan : Algorithm (fun x : EraseInput => erase x.1 x.2) := slotPlan.thenDo erasePreparedPlan

def joinPlan : Algorithm (fun x : Store × Record × Record × Nat => insertJoin x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  Algorithm.branch (fun x : Store × Record × Record × Nat => tail x.2.1 = head x.2.2.1) (Algorithm.act Prod.fst)
    (insertPlan.prepare (fun x : Store × Record × Record × Nat => (x.1,tail x.2.1,head x.2.2.1,x.2.2.2)))

abbrev SpliceInput := Store × Nat × Nat
abbrev AfterErase := Store × Record × Record

/-- Read both selected slots before erasing either one. -/
def readBoth (x : SpliceInput) : SpliceInput × Slot × Slot :=
  (x,slot x.1 x.2.1,slot x.1 x.2.2)

def readBothPlan : Algorithm readBoth :=
  (((slotPlan.first Nat).prepare (fun x : SpliceInput => ((x.1,x.2.1),x.2.2))).thenDo
    ((slotPlan.first (Nat × Slot)).prepare (fun z : (EraseInput × Slot) × Nat => ((z.1.1.1,z.2),z.1.1.2,z.1.2)))).map
      (fun z => ((z.1.1.1,z.2.1,z.1.1.2),z.2.2,z.1.2))

def eraseBoth (x : SpliceInput) : AfterErase := (erase (erase x.1 x.2.1) x.2.2,(slot x.1 x.2.1).2.1,(slot x.1 x.2.2).2.1)

def eraseRead (z : SpliceInput × Slot × Slot) : AfterErase :=
  (erase (erase z.1.1 z.1.2.1) z.1.2.2,z.2.1.2.1,z.2.2.2.1)

def eraseReadPlan : Algorithm eraseRead :=
  ((erasePlan.first (Nat × Record × Record)).prepare (fun z : SpliceInput × Slot × Slot => ((z.1.1,z.1.2.1),z.1.2.2,z.2.1.2.1,z.2.2.2.1))).thenDo
    ((erasePlan.first (Record × Record)).prepare (fun z : Store × Nat × Record × Record => ((z.1,z.2.1),z.2.2)))

def eraseBothPlan : Algorithm eraseBoth := readBothPlan.thenDo eraseReadPlan

def lowJoin (z : AfterErase) : Store × Record × Record := (insertJoin z.1 z.2.1 z.2.2 (amount z.2.1),z.2)
def highJoin (z : AfterErase) : Store × Record × Record := (insertJoin z.1 z.2.1 z.2.2 (amount z.2.2),z.2)

def lowJoinPlan : Algorithm lowJoin := (joinPlan.first (Record × Record)).prepare (fun z : AfterErase => ((z.1,z.2.1,z.2.2,amount z.2.1),z.2))
def highJoinPlan : Algorithm highJoin := (joinPlan.first (Record × Record)).prepare (fun z : AfterErase => ((z.1,z.2.1,z.2.2,amount z.2.2),z.2))

def lowResidual (z : AfterErase) : Store := if amount z.2.2 ≤ amount z.2.1 then z.1 else insert z.1 (tail z.2.2,head z.2.2,amount z.2.2-amount z.2.1)
def highResidual (z : AfterErase) : Store := insert z.1 (tail z.2.1,head z.2.1,amount z.2.1-amount z.2.2)

def lowResidualPlan : Algorithm lowResidual := Algorithm.branch (fun z : AfterErase => amount z.2.2 ≤ amount z.2.1)
  (Algorithm.act Prod.fst) (insertPlan.prepare (fun z : AfterErase => (z.1,tail z.2.2,head z.2.2,amount z.2.2-amount z.2.1)))
def highResidualPlan : Algorithm highResidual := insertPlan.prepare (fun z : AfterErase => (z.1,tail z.2.1,head z.2.1,amount z.2.1-amount z.2.2))

def splicePlan : Algorithm (fun x : SpliceInput => splice x.1 x.2.1 x.2.2) :=
  eraseBothPlan.thenDo (Algorithm.branch (fun z : AfterErase => amount z.2.1 ≤ amount z.2.2)
    (lowJoinPlan.thenDo lowResidualPlan) (highJoinPlan.thenDo highResidualPlan))

-- Sketch: Each basic store region uses one explicit guard
-- and at most one indexed action. The complete splice
-- performs two erasures and at most two insertions.
theorem splice_cost (x : SpliceInput) : splicePlan.cost x ≤ 40 := by change 33 ≤ 40; omega

end Engine.Library.ShortcutStoreWords
