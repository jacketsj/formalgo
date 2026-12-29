import Engine.Focus
import MachineKit.Table

/-! A focus is lowered using the register and heap locations of its
projection. Writeback changes exactly the corresponding encoded region.
Products compose these facts without exposing addresses to the source. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

/-- A contiguous replacement within a list, preserving its surroundings. -/
def Splice {T : Type} (offset : Nat) (old new before after : List T) : Prop :=
  ∃ left right, left.length = offset ∧ before = left ++ old ++ right ∧
    after = left ++ new ++ right

namespace Splice
variable {T : Type} {offset : Nat} {xs ys zs before after : List T}

theorem left (h : Splice offset (xs ++ ys) (zs ++ ys) before after) :
    Splice offset xs zs before after := by
  obtain ⟨l, r, hl, hb, ha⟩ := h
  exact ⟨l, ys ++ r, hl, by simpa only [List.append_assoc] using hb,
    by simpa only [List.append_assoc] using ha⟩

theorem right (h : Splice offset (xs ++ ys) (xs ++ zs) before after) :
    Splice (offset + xs.length) ys zs before after := by
  obtain ⟨l, r, hl, hb, ha⟩ := h
  exact ⟨l ++ xs, r, by simp [hl], by simpa only [List.append_assoc] using hb,
    by simpa only [List.append_assoc] using ha⟩

theorem same (h : Splice offset xs xs before after) : after = before := by
  obtain ⟨_, _, _, hb, ha⟩ := h
  exact ha.trans hb.symm

theorem singleton_set {x y : T} (h : Splice offset [x] [y] before after) :
    after = before.set offset y := by
  obtain ⟨l, r, hl, rfl, rfl⟩ := h
  subst offset
  simp [List.append_assoc, List.set_append_right]

end Splice

/-- A lawful focus together with the location and exact writeback of its
encoded fields and arrays. -/
structure Location {A B : Type} [Layout A] [Layout B] (limit : Nat) (p : Focus A B) where
  field : Field (ready A limit) p.get
  words_put : ∀ x y,
    Splice field.pos (fields (p.get x)) (fields y) (fields x) (fields (p.put x y))
  blocks_put : ∀ x y,
    Splice field.block (arrays (p.get x)) (arrays y) (arrays x) (arrays (p.put x y))

namespace Location
variable {A : Type} [Layout A] {limit : Nat}

def root (A : Type) [Layout A] (limit : Nat) : Location limit (Focus.root A) where
  field := Field.root A limit
  words_put x y := ⟨[], [], rfl, by simp [Focus.root], by simp [Focus.root]⟩
  blocks_put x y := ⟨[], [], rfl, by simp [Focus.root], by simp [Focus.root]⟩

variable {B C : Type} [Layout B] [Layout C] {p : Focus A (B × C)}

def fst (r : Location limit p) : Location limit p.fst where
  field := r.field.fst
  words_put x y := by
    have h : Splice r.field.pos (fields (p.get x).1 ++ fields (p.get x).2)
        (fields y ++ fields (p.get x).2) (fields x) (fields (p.put x (y, (p.get x).2))) :=
      r.words_put x (y, (p.get x).2)
    exact h.left
  blocks_put x y := by
    have h : Splice r.field.block (arrays (p.get x).1 ++ arrays (p.get x).2)
        (arrays y ++ arrays (p.get x).2) (arrays x) (arrays (p.put x (y, (p.get x).2))) :=
      r.blocks_put x (y, (p.get x).2)
    exact h.left

def snd (r : Location limit p) : Location limit p.snd where
  field := r.field.snd
  words_put x y := by
    have h : Splice r.field.pos (fields (p.get x).1 ++ fields (p.get x).2)
        (fields (p.get x).1 ++ fields y) (fields x) (fields (p.put x ((p.get x).1, y))) :=
      r.words_put x ((p.get x).1, y)
    simpa only [Layout.length, Field.snd, Focus.snd] using h.right
  blocks_put x y := by
    have h : Splice r.field.block (arrays (p.get x).1 ++ arrays (p.get x).2)
        (arrays (p.get x).1 ++ arrays y) (arrays x) (arrays (p.put x ((p.get x).1, y))) :=
      r.blocks_put x ((p.get x).1, y)
    simpa only [Layout.blocks, Field.snd, Focus.snd] using h.right

variable {p : Focus A (List Nat)} {i v : A → Nat}

/-- Read from any focused list, appending the scalar result to the state. -/
def readFrom {R : Rep A} (r : Location limit p) (index : Scalar R i)
    (pre : ∀ {W x st}, R W x st → Resident limit W x st) :
    Code (Kernel.act (p.read i)) R (ready (A × Nat) limit) :=
  r.field.readFrom index pre

def read (r : Location limit p) (index : Scalar (ready A limit) i) :
    Code (Kernel.act (p.read i)) (ready A limit) (ready (A × Nat) limit) :=
  r.readFrom index id

/-- Write to any focused list, preserving all other fields and arrays. -/
def writeFrom {R : Rep A} (r : Location limit p) (index : Scalar R i) (value : Scalar R v)
    (pre : ∀ {W x st}, R W x st → Resident limit W x st) :
    Code (Kernel.act (p.set i v)) R (ready A limit) := by
  refine r.field.writeFrom index value pre (p.set i v) ?_ ?_
  · intro x
    have h := r.words_put x ((p.get x).set (i x) (v x))
    change Splice r.field.pos [(p.get x).length] [((p.get x).set (i x) (v x)).length]
      (fields x) (fields (p.set i v x)) at h
    rw [List.length_set] at h
    exact h.same
  · intro x
    exact (r.blocks_put x ((p.get x).set (i x) (v x))).singleton_set

def write (r : Location limit p) (index : Scalar (ready A limit) i)
    (value : Scalar (ready A limit) v) :
    Code (Kernel.act (p.set i v)) (ready A limit) (ready A limit) :=
  r.writeFrom index value id

end Location
end MachineKit.Control
