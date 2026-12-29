import Engine.Library.ShortcutStoreWords
import BlockFlow.Gen.Shortcut.Store.Peek

/-! # Linked incidence stacks represent the exact indexed shortcut store

A physical handle is its logical index plus one. Zero is an empty
stack pointer. The two immutable links of each allocated slot retain
the newest-first adjacency lists even when their records become dead.
All record numerators use a single positive denominator. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

def endpointHead (s : Store) (dir : Bool) (v : Nat) : Nat := if dir then inHead s v else outHead s v

def next (s : Store) (dir : Bool) (h : Nat) : Nat :=
  if dir then (slot s h).2.2.1 else (slot s h).2.2.2

def ArcRep (D : Nat) (idx : V ↪ Fin k) (r : Record) (a : Arc V) : Prop :=
  tail r = (idx a.tail).val ∧ head r = (idx a.head).val ∧ (amount r : ℝ)/(D:ℝ) = a.amount

inductive Chain (s : Store) (dir : Bool) : Nat → List Nat → Prop
  | nil : Chain s dir 0 []
  | cons (i : Nat) (xs : List Nat) (hi : i < used s) (ht : Chain s dir (next s dir (i+1)) xs) :
      Chain s dir (i+1) (i::xs)

-- Sketch: A chain starts at a real live or stale slot; only
-- the empty chain uses the distinguished null pointer.
theorem Chain.head_eq {s : Store} {dir : Bool} {h : Nat} {xs : List Nat} (c : Chain s dir h xs) :
    h = (xs.head?.map (·+1)).getD 0 := by cases c <;> rfl

-- Sketch: Retaining immutable links and growing the occupied
-- prefix transports every chain of old handles verbatim.
theorem Chain.transport {s t : Store} {dir : Bool} {h : Nat} {xs : List Nat} (c : Chain s dir h xs)
    (hu : used s ≤ used t) (hn : ∀ i < used s, next t dir (i+1) = next s dir (i+1)) : Chain t dir h xs := by
  induction c with
  | nil => exact .nil
  | cons i xs hi ht ih => exact .cons i xs (hi.trans_le hu) (hn i hi ▸ ih)

def SlotRep (D : Nat) (idx : V ↪ Fin k) (r : Slot) (a : Option (Arc V)) : Prop :=
  match a with
  | none => r.1 = 0
  | some a => r.1 = 1 ∧ ArcRep D idx r.2.1 a

structure Rep (D : Nat) (idx : V ↪ Fin k) (s : Store) (t : ArcStore V) : Prop where
  cursor : used s = t.slots.next
  room : used s ≤ (slots s).length
  inLength : (inHeads s).length = k
  outLength : (outHeads s).length = k
  degreeLength : (degrees s).length = k
  records : ∀ i < used s, SlotRep D idx (slot s (i+1)) (t.slots.get i)
  adj : ∀ dir v, Chain s dir (endpointHead s dir (idx v).val) (t.adj dir v)
  deg : ∀ v, degree s (idx v).val = t.degrees v

-- Sketch: Before insertion all pointers and degrees are
-- identically zero and no slot has been allocated.
theorem empty_rep (D C : Nat) (idx : V ↪ Fin k) : Rep D idx (empty k C) ArcStore.empty := by
  refine ⟨rfl,by simp [used,slots,empty],by simp [inHeads,empty],by simp [outHeads,empty],by simp [degrees,empty],?_,?_,?_⟩
  · intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  · intro dir v
    have h : (idx v).val < k := (idx v).isLt
    cases dir <;> simp [endpointHead,inHead,outHead,empty,inHeads,outHeads,Coordinates.read,h,ArcStore.empty] <;> exact .nil
  · intro v
    simp [Engine.Library.ShortcutStoreWords.degree,degrees,empty,Coordinates.read,(idx v).isLt,ArcStore.empty]

-- Sketch: At any occupied handle the guarded slot read is
-- just the indexed row read, including when the row is dead.
theorem slot_at (s : Store) (i : Nat) (hi : i < used s) : slot s (i+1) = Coordinates.read (slots s) i := by
  unfold slot
  simp [show i+1 ≤ used s by omega]

-- Sketch: The live flag and record of a logical live handle
-- follow directly from the represented slot lookup.
theorem Rep.live {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} (h : Rep D idx s t)
    {i : Nat} {a : Arc V} (hi : i < t.slots.next) (ha : t.slots.get i = some a) :
    (slot s (i+1)).1 = 1 ∧ ArcRep D idx (slot s (i+1)).2.1 a := by
  have hr := h.records i (h.cursor.symm ▸ hi)
  rw [ha] at hr
  exact hr

-- Sketch: A logical dead allocated handle has physical live
-- bit zero, irrespective of its retained link pointers.
theorem Rep.dead {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} (h : Rep D idx s t)
    {i : Nat} (hi : i < t.slots.next) (ha : t.slots.get i = none) : (slot s (i+1)).1 = 0 := by
  have hr := h.records i (h.cursor.symm ▸ hi)
  rw [ha] at hr
  exact hr

end BlockFlow.Impl.Shortcut.StoreWords
