import Engine.Coordinates

/-! # Preallocated sparse shortcut store

A live record is a directed edge with a nonnegative numerator
on the shared matching grid. An allocated row has two immutable
next-incidence pointers and a live bit. Erasure changes only that
bit and two degree cells; dead stack heads may be dropped one at
a time. Every new record uses the next free slot, preserving the
exact newest-first handle and adjacency order.
-/

namespace Engine.Library.ShortcutStoreWords

open Engine

abbrev Record := Nat × Nat × Nat
/-- Live flag, arc record, next incoming handle, next outgoing handle. -/
abbrev Slot := Nat × Record × Nat × Nat
/-- Occupied slot count, allocated records, in/out heads, live degrees. -/
abbrev Store := Nat × List Slot × List Nat × List Nat × List Nat

def used (s : Store) : Nat := s.1
def slots (s : Store) : List Slot := s.2.1
def inHeads (s : Store) : List Nat := s.2.2.1
def outHeads (s : Store) : List Nat := s.2.2.2.1
def degrees (s : Store) : List Nat := s.2.2.2.2

def tail (r : Record) : Nat := r.1
def head (r : Record) : Nat := r.2.1
def amount (r : Record) : Nat := r.2.2

def slot (s : Store) (h : Nat) : Slot := if h = 0 then default else if h ≤ used s then Coordinates.read (slots s) (h-1) else default

def inHead (s : Store) (v : Nat) : Nat := Coordinates.read (inHeads s) v
def outHead (s : Store) (v : Nat) : Nat := Coordinates.read (outHeads s) v
def degree (s : Store) (v : Nat) : Nat := Coordinates.read (degrees s) v

def empty (vertices capacity : Nat) : Store :=
  (0,List.replicate capacity default,List.replicate vertices 0,List.replicate vertices 0,List.replicate vertices 0)

def incDeg (ds : List Nat) (r : Record) : List Nat :=
  let a := ds.set (tail r) (Coordinates.read ds (tail r)+1)
  a.set (head r) (Coordinates.read a (head r)+1)

def decDeg (ds : List Nat) (r : Record) : List Nat :=
  let a := ds.set (tail r) (Coordinates.read ds (tail r)-1)
  a.set (head r) (Coordinates.read a (head r)-1)

/-- Allocate one fresh handle and prepend it to its two
endpoint incidence stacks. A full malformed arena is totalized. -/
def insert (s : Store) (r : Record) : Store :=
  if used s < (slots s).length then
    let h := used s+1
    (h,(slots s).set (used s) (1,r,inHead s (head r),outHead s (tail r)),
      (inHeads s).set (head r) h,(outHeads s).set (tail r) h,incDeg (degrees s) r)
  else s

/-- Erasing a live record retains both of its original
link pointers for later amortized dead-head cleanup. -/
def erase (s : Store) (h : Nat) : Store :=
  let r := slot s h
  if r.1 = 1 then
    (used s,(slots s).set (h-1) (0,r.2),inHeads s,outHeads s,decDeg (degrees s) r.2.1)
  else s

def skipIn (s : Store) (v : Nat) : Store :=
  let h := inHead s v
  (used s,slots s,(inHeads s).set v (slot s h).2.2.1,outHeads s,degrees s)

def skipOut (s : Store) (v : Nat) : Store :=
  let h := outHead s v
  (used s,slots s,inHeads s,(outHeads s).set v (slot s h).2.2.2,degrees s)

/-- Join the matched portion unless it is a loop. Original
splice inserts the join before the leftover, which makes the
leftover the newer of the replacement handles. -/
def insertJoin (s : Store) (a b : Record) (q : Nat) : Store :=
  if tail a = head b then s else insert s (tail a,head b,q)

def splice (s : Store) (i j : Nat) : Store :=
  let a := (slot s i).2.1
  let b := (slot s j).2.1
  let t := erase (erase s i) j
  if amount a ≤ amount b then
    let u := insertJoin t a b (amount a)
    if amount b ≤ amount a then u else insert u (tail b,head b,amount b-amount a)
  else
    let u := insertJoin t a b (amount b)
    insert u (tail a,head a,amount a-amount b)

-- Sketch: Every operation uses replacement rather than list
-- growth in the preallocated tables.
theorem insert_lengths (s : Store) (r : Record) :
    (slots (insert s r)).length = (slots s).length ∧
    (inHeads (insert s r)).length = (inHeads s).length ∧
    (outHeads (insert s r)).length = (outHeads s).length ∧
    (degrees (insert s r)).length = (degrees s).length := by
  unfold insert
  split <;> simp [slots,inHeads,outHeads,degrees,incDeg]

theorem erase_lengths (s : Store) (h : Nat) :
    (slots (erase s h)).length = (slots s).length ∧
    (inHeads (erase s h)).length = (inHeads s).length ∧
    (outHeads (erase s h)).length = (outHeads s).length ∧
    (degrees (erase s h)).length = (degrees s).length := by
  unfold erase
  dsimp only
  split <;> simp [slots,inHeads,outHeads,degrees,decDeg]

-- Sketch: At most two fresh handles are allocated per pairing.
theorem insert_used (s : Store) (r : Record) : used (insert s r) ≤ used s+1 := by unfold insert; split <;> simp [used]
theorem erase_used (s : Store) (h : Nat) : used (erase s h) = used s := by unfold erase; dsimp only; split <;> rfl

theorem join_used (s : Store) (a b : Record) (q : Nat) : used (insertJoin s a b q) ≤ used s+1 := by
  unfold insertJoin
  split
  · omega
  · exact insert_used _ _

theorem splice_used (s : Store) (i j : Nat) : used (splice s i j) ≤ used s+2 := by
  unfold splice
  dsimp only
  split
  · split
    · have h := join_used (erase (erase s i) j) (slot s i).2.1 (slot s j).2.1 (amount (slot s i).2.1)
      rw [erase_used,erase_used] at h
      omega
    · have h := insert_used (insertJoin (erase (erase s i) j) (slot s i).2.1 (slot s j).2.1 (amount (slot s i).2.1))
        (tail (slot s j).2.1,head (slot s j).2.1,amount (slot s j).2.1-amount (slot s i).2.1)
      have h' := join_used (erase (erase s i) j) (slot s i).2.1 (slot s j).2.1 (amount (slot s i).2.1)
      rw [erase_used,erase_used] at h'
      omega
  · have h := insert_used (insertJoin (erase (erase s i) j) (slot s i).2.1 (slot s j).2.1 (amount (slot s j).2.1))
      (tail (slot s i).2.1,head (slot s i).2.1,amount (slot s i).2.1-amount (slot s j).2.1)
    have h' := join_used (erase (erase s i) j) (slot s i).2.1 (slot s j).2.1 (amount (slot s j).2.1)
    rw [erase_used,erase_used] at h'
    omega

end Engine.Library.ShortcutStoreWords
