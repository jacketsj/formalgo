import Engine.NativeRealScalar

/-!
# Mutable indexed real RAM storage

A segment is a contiguous array of arbitrary real values. Its
base and an index reside in ordinary scalar cells as exact natural
values. Two native instructions implement a dynamic indexed read
or write. Their physical frame theorem identifies exactly the cells
that may change; in particular the proof does not charge a copy of
the surrounding state.
-/
namespace Engine.NativeReal
open Formalgo

/-- Address interval of an allocated contiguous segment. -/
structure Segment where
  base : Nat
  length : Nat

namespace Segment

variable (s : Segment)

/-- The cell of an indexed array entry. -/
def addr (j : Fin s.length) : Nat := s.base+j.val

def contains (a : Nat) : Prop := s.base ≤ a ∧ a < s.base+s.length

-- Sketch: A legal offset lies in its segment, and distinct indices
-- have distinct physical addresses.
theorem contains_addr (j : Fin s.length) : s.contains (s.addr j) := by
  unfold contains addr
  constructor <;> omega

theorem addr_injective : Function.Injective s.addr := by
  intro a b h
  apply Fin.ext
  unfold addr at h
  omega

/-- Physical representation of a real array in this segment. -/
def Rep (xs : Fin s.length → ℝ) (t : Memory) : Prop := ∀ j, t.read (s.addr j) = xs j

end Segment

/-- Outside its listed writable cells a fragment preserves the
original physical memory, including unrelated large arrays. -/
def PreservesOutside (t u : Memory) (writes : Nat → Prop) : Prop :=
  ∀ a, ¬writes a → u.read a = t.read a

namespace PreservesOutside

-- Sketch: Compose frame laws using the union of both write sets.
theorem trans {t u v : Memory} {P Q : Nat → Prop}
    (h₁ : PreservesOutside t u P) (h₂ : PreservesOutside u v Q) :
    PreservesOutside t v (fun a => P a ∨ Q a) := by
  intro a ha
  exact (h₂ a (fun h => ha (.inr h))).trans (h₁ a (fun h => ha (.inl h)))

-- Sketch: A primitive memory write changes only its designated cell.
theorem write (t : Memory) (a : Nat) (v : ℝ) :
    PreservesOutside t (t.write a v) (fun b => b=a) := by
  intro b hb
  simp [Tape.write,hb]

-- Sketch: Enlarge a permitted write set without changing execution.
theorem mono {t u : Memory} {P Q : Nat → Prop}
    (h : PreservesOutside t u P) (hp : ∀ a, P a → Q a) : PreservesOutside t u Q :=
  fun a ha => h a (fun h => ha (hp a h))

-- Sketch: A represented read-only segment retains its array values
-- if the writable cells are outside it.
theorem rep {t u : Memory} {P : Nat → Prop} {s : Segment} {xs : Fin s.length → ℝ}
    (h : PreservesOutside t u P) (hs : s.Rep xs t) (hdis : ∀ a, s.contains a → ¬P a) :
    s.Rep xs u := fun j => (h (s.addr j) (hdis _ (s.contains_addr j))).trans (hs j)

end PreservesOutside

/-- Compute an indexed address into the scratch pointer, then
load one arbitrary real value. -/
def indexedLoad (dst base index pointer : Nat) : Code :=
  (binary .add pointer base index).thenDo (load dst pointer)

-- Sketch: Addition of exact natural cells yields the desired
-- physical address. The load writes only the destination after
-- the scratch address has been computed.
theorem indexedLoad_runs (t : Memory) (dst base index pointer B j : Nat)
    (hb : t.read base = (B : ℝ)) (hj : t.read index = (j : ℝ))
    (hp : pointer ≠ B+j) :
    ∃ u, (indexedLoad dst base index pointer).Runs sem t u 2 ∧
      u.read dst = t.read (B+j) ∧
      PreservesOutside t u (fun a => a=pointer ∨ a=dst) := by
  let t₁ := t.write pointer ((B+j:Nat):ℝ)
  have h₁ : (binary .add pointer base index).Runs sem t t₁ 1 := by
    simpa [t₁,evalOp,hb,hj,Nat.cast_add] using binary_runs t .add pointer base index
  have hptr : t₁.read pointer = ((B+j:Nat):ℝ) := by simp [t₁,Tape.write]
  let u := t₁.write dst (t₁.read (B+j))
  refine ⟨u,h₁.thenDo (load_runs t₁ dst pointer (B+j) hptr),?_,?_⟩
  · simp [u,t₁,Tape.write,Ne.symm hp]
  · exact (PreservesOutside.write t pointer _).trans (PreservesOutside.write t₁ dst _)

/-- Compute an indexed address and overwrite one array entry.
The source scalar lives in a separate register from the address
scratch. -/
def indexedStore (base index pointer src : Nat) : Code :=
  (binary .add pointer base index).thenDo (store pointer src)

-- Sketch: Compute the address and perform the native indirect
-- store. The source scalar is preserved during address computation.
theorem indexedStore_runs (t : Memory) (base index pointer src B j : Nat)
    (hb : t.read base = (B:ℝ)) (hj : t.read index = (j:ℝ)) (hp : src ≠ pointer) :
    ∃ u, (indexedStore base index pointer src).Runs sem t u 2 ∧
      u.read (B+j) = t.read src ∧
      PreservesOutside t u (fun a => a=pointer ∨ a=B+j) := by
  let t₁ := t.write pointer ((B+j:Nat):ℝ)
  have h₁ : (binary .add pointer base index).Runs sem t t₁ 1 := by
    simpa [t₁,evalOp,hb,hj,Nat.cast_add] using binary_runs t .add pointer base index
  have hptr : t₁.read pointer = ((B+j:Nat):ℝ) := by simp [t₁,Tape.write]
  let u := t₁.write (B+j) (t₁.read src)
  refine ⟨u,h₁.thenDo (store_runs t₁ pointer src (B+j) hptr),?_,?_⟩
  · simp [u,t₁,Tape.write,hp]
  · exact (PreservesOutside.write t pointer _).trans (PreservesOutside.write t₁ (B+j) _)

-- Sketch: A legal indexed load observes the represented entry.
-- The destination and scratch cells outside the segment ensure the
-- array representation persists in the same memory interval.
theorem indexedLoad_rep (t : Memory) (s : Segment) (xs : Fin s.length → ℝ)
    (hs : s.Rep xs t) (j : Fin s.length) (dst base index pointer : Nat)
    (hb : t.read base = (s.base:ℝ)) (hj : t.read index = (j.val:ℝ))
    (hp : ¬s.contains pointer) (hd : ¬s.contains dst) :
    ∃ u, (indexedLoad dst base index pointer).Runs sem t u 2 ∧
      u.read dst = xs j ∧ s.Rep xs u ∧
      PreservesOutside t u (fun a => a=pointer ∨ a=dst) := by
  have hne : pointer ≠ s.base+j.val := fun h => hp (h.symm ▸ s.contains_addr j)
  obtain ⟨u,hu,hv,hf⟩ := indexedLoad_runs t dst base index pointer s.base j.val hb hj hne
  exact ⟨u,hu,hv.trans (hs j),hf.rep hs (by
    intro a ha he
    rcases he with rfl | rfl
    · exact hp ha
    · exact hd ha),hf⟩

-- Sketch: The store updates just the chosen index. The physical
-- address injection and the scratch-separation premise preserve
-- all other represented entries without rescanning them.
theorem indexedStore_rep (t : Memory) (s : Segment) (xs : Fin s.length → ℝ)
    (hs : s.Rep xs t) (j : Fin s.length) (base index pointer src : Nat)
    (hb : t.read base = (s.base:ℝ)) (hj : t.read index = (j.val:ℝ))
    (hp : ¬s.contains pointer) (hr : src ≠ pointer) :
    ∃ u, (indexedStore base index pointer src).Runs sem t u 2 ∧
      s.Rep (Function.update xs j (t.read src)) u ∧
      PreservesOutside t u (fun a => a=pointer ∨ a=s.addr j) := by
  obtain ⟨u,hu,hv,hf⟩ := indexedStore_runs t base index pointer src s.base j.val hb hj hr
  refine ⟨u,hu,?_ ,hf⟩
  intro i
  by_cases h : i=j
  · subst i
    simpa only [Function.update_self,Segment.addr] using hv
  · rw [Function.update_of_ne h]
    refine (hf (s.addr i) ?_).trans (hs i)
    intro he
    rcases he with he | he
    · exact hp (he ▸ s.contains_addr i)
    · exact h (s.addr_injective he)

end Engine.NativeReal
