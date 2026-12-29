import MachineKit.Control

/-! A value has a fixed number of local fields and separately owned arrays.
Array lengths and contents can depend on the input. A product concatenates
the two descriptions, independently of the choice of target. -/
namespace MachineKit.Control
open Formalgo.Lib.IR

class Layout (A : Type) where
  width : Nat
  fields : A → List Nat
  length : ∀ x, (fields x).length = width
  count : Nat
  arrays : A → FullHeap
  blocks : ∀ x, (arrays x).length = count

namespace Layout
attribute [simp] length blocks

instance nat : Layout Nat where
  width := 1
  fields x := [x]
  length _ := rfl
  count := 0
  arrays _ := []
  blocks _ := rfl

instance unit : Layout Unit where
  width := 0
  fields _ := []
  length _ := rfl
  count := 0
  arrays _ := []
  blocks _ := rfl

instance list : Layout (List Nat) where
  width := 1
  fields xs := [xs.length]
  length _ := rfl
  count := 1
  arrays xs := [xs.toArray]
  blocks _ := rfl

variable {A B : Type} [Layout A] [Layout B]

instance pair : Layout (A × B) where
  width := width (A := A) + width (A := B)
  fields x := fields x.1 ++ fields x.2
  length x := by simp
  count := count (A := A) + count (A := B)
  arrays x := arrays x.1 ++ arrays x.2
  blocks x := by simp

/-- A representation can forget a proof field or implement a record
by a tuple. An operation is accepted only with a simulation on that view. -/
abbrev via {C : Type} (f : C → A) : Layout C where
  width := width (A := A)
  fields x := fields (f x)
  length _ := length _
  count := count (A := A)
  arrays x := arrays (f x)
  blocks _ := blocks _

/-- A value whose entire encoding is local. I/O can use the ordinary
Formalgo product code directly. -/
class Flat (A : Type) [Layout A] [Formalgo.Code A Nat] : Prop where
  encode : ∀ x : A, fields x = Formalgo.Code.encode (Value := Nat) x
  empty : ∀ x : A, arrays x = []

instance : Flat Nat := ⟨fun _ => rfl, fun _ => rfl⟩

instance [Formalgo.Code A Nat] [Formalgo.Code B Nat] [Flat A] [Flat B] : Flat (A × B) where
  encode x := congrArg₂ List.append (Flat.encode x.1) (Flat.encode x.2)
  empty x := by
    change arrays x.1 ++ arrays x.2 = []
    rw [Flat.empty x.1, Flat.empty x.2]
    rfl

end Layout

/-- Array values are subject to the same local bound as scalar fields. -/
def Bounded (W : Nat) (heap : FullHeap) := ∀ a ∈ heap, ∀ n ∈ a.toList, n < W

/-- A layout is a private implementation of a mathematical state. The
operational representation can be strengthened with invariants as needed. -/
structure Resident {A : Type} [Layout A] (limit W : Nat) (x : A) (st : State) : Prop where
  room : limit + 1 < W
  input : st.inStream = []
  output : st.outStream = []
  heap : st.heap = Layout.arrays x
  space : st.heap.length < W
  bounded : Bounded W st.heap
  fits : ∀ v ∈ Layout.fields x, v < W
  values : ∀ i (h : i < (Layout.fields x).length), st.env i = (Layout.fields x)[i]

/-- The static limit pays for literals in the program independently of
the input. It is chosen by the compiler. -/
abbrev ready (A : Type) [Layout A] (limit : Nat) : Rep A := Resident limit

namespace Resident
variable {A : Type} [Layout A] {limit W : Nat} {x : A} {st : State}

theorem one (r : Resident limit W x st) : 1 < W := (Nat.le_add_left 1 limit).trans_lt r.room

theorem literal (r : Resident limit W x st) {n : Nat} (h : n ≤ limit + 1) : n < W :=
  h.trans_lt r.room

end Resident
end MachineKit.Control
