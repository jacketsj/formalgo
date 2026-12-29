import Engine.Alignment

/-! Mark an otherwise ordinary product rearrangement at a storage
boundary. The assignment proof will check the entire array selection. -/
namespace MachineKit.Control
open Engine

/-- A mathematical action with a proposed order for the retained blocks. -/
def rearrange {A B : Type} (_order : List Nat) (f : A → B) := Kernel.act f

instance {A B : Type} (order : List Nat) (f : A → B) :
    Kernel.Charged (rearrange order f) :=
  inferInstanceAs (Kernel.Charged (Kernel.act f))

theorem alignHandles {A B X Y Z : Type} {read : X → A} {out : Y → B}
    {p : Kernel A B} {q : Kernel X Y} {c : Nat}
    (h : Kernel.Projection read out p q c) [Kernel.Charged q]
    (target : Z → B) (order : List Nat) (f : Y → Z) (eq : ∀ y, target (f y) = out y) :
    Kernel.Projection read target p (q.thenDo (rearrange order f)) (2 * c) :=
  h.align target f eq

/-- An invisible field of a loop layout can be supplied with an empty
buffer. Its initialization is charged to the preceding positive step.
The caller must still prove equality of the entire public observation. -/
theorem emptySlot {A B X Y : Type} {read : X → A} {out : Y → B}
    {p : Kernel A B} {q : Kernel X Y} {c : Nat}
    (R : Type) [Inhabited R] [Kernel.Charged q] (h : Kernel.Projection read out p q c) :
    Kernel.Projection read (fun z : Y × List R => out z.1) p
      (q.thenDo (Kernel.allocateRows R (fun _ => 0))) (2 * c) where
  run := by
    intro x y k hp
    obtain ⟨z,j,hq,hz,hj⟩ := h.run hp
    have := Kernel.Charged.positive hq
    refine ⟨(z, []), j + 1, ⟨z,j,1,hq,⟨rfl,rfl⟩,rfl⟩,hz,?_⟩
    rw [Nat.mul_assoc]
    exact Nat.le_trans (show j + 1 ≤ 2 * j by omega) (Nat.mul_le_mul_left _ hj)

end MachineKit.Control
