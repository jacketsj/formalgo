import MachineKit.Layout

/-! Describe the owned arrays by successively prepending their blocks.
Products compose descriptions without building intermediate concatenations. -/

namespace MachineKit.Control.Layout

open Formalgo.Lib.IR

/-- A description of the arrays of a value, with an arbitrary tail. -/
structure Spine {A : Type} [Layout A] (describe : A → FullHeap → FullHeap) : Prop where
  eq : ∀ x tail, arrays x ++ tail = describe x tail

namespace Spine

/-- A natural number owns no array blocks. -/
theorem nat : Spine (fun (_ : Nat) tail => tail) := ⟨fun _ _ => rfl⟩

/-- The unit value owns no array blocks. -/
theorem unit : Spine (fun (_ : Unit) tail => tail) := ⟨fun _ _ => rfl⟩

/-- A list owns a single array block. -/
theorem list : Spine (fun (xs : List Nat) tail => xs.toArray :: tail) :=
  ⟨fun _ _ => rfl⟩

variable {A B : Type} [Layout A] [Layout B]

/-- Describe a product by composing the two descriptions in layout order. -/
theorem pair {left : A → FullHeap → FullHeap} {right : B → FullHeap → FullHeap}
    (p : Spine left) (q : Spine right) :
    Spine (fun x : A × B => fun tail => left x.1 (right x.2 tail)) where
  eq x tail := by
    change (arrays x.1 ++ arrays x.2) ++ tail = left x.1 (right x.2 tail)
    rw [List.append_assoc, p.eq, q.eq]

/-- Equality of complete descriptions suffices to prove preservation of
all owned blocks by an action. -/
theorem preserve {inp : A → FullHeap → FullHeap} {out : B → FullHeap → FullHeap}
    (p : Spine inp) (q : Spine out) (f : A → B)
    (h : ∀ x, out (f x) [] = inp x []) : ∀ x, arrays (f x) = arrays x := by
  intro x
  calc
    arrays (f x) = out (f x) [] := by simpa only [List.append_nil] using q.eq (f x) []
    _ = inp x [] := h x
    _ = arrays x := by simpa only [List.append_nil] using (p.eq x []).symm

end Spine
end MachineKit.Control.Layout
