import Engine.Domain
import Engine.Recode
import Engine.Collect

/-! Domain round trips supply the equalities needed to recode ordinary
kernel control operations. The target functions act directly on decoded
values and re-encode their results. -/

namespace Engine.Kernel.Recode
variable {A B X Y : Type}

/-- Execute a mathematical action through the two domain encodings. -/
theorem viaAct (a : Domain A X) (b : Domain B Y) (f : A → B) :
    Recode a.encode b.encode (Kernel.act f)
      (Kernel.act (fun x => b.encode (f (a.decode x)))) :=
  action a.encode b.encode f (fun x => b.encode (f (a.decode x)))
    (fun x => by rw [a.left])

theorem viaLoop (a : Domain A X) (guard : A → Prop)
    {body : Kernel A A} {target : Kernel X X}
    (h : Recode a.encode a.encode body target) :
    Recode a.encode a.encode (Kernel.loop guard body)
      (Kernel.loop (fun x => guard (a.decode x)) target) :=
  loop guard (fun x => guard (a.decode x)) (fun x => by rw [a.left]) h

theorem viaBranch (a : Domain A X) (b : Domain B Y) (guard : A → Prop)
    {p q : Kernel A B} {r s : Kernel X Y}
    (left : Recode a.encode b.encode p r) (right : Recode a.encode b.encode q s) :
    Recode a.encode b.encode (Kernel.branch guard p q)
      (Kernel.branch (fun x => guard (a.decode x)) r s) :=
  branch guard (fun x => guard (a.decode x)) (fun x => by rw [a.left]) left right

/-- A recoded arena body uses the same local array, with length and
initial value computed by decoding the other input fields. -/
theorem viaLocal (a : Domain A X) (b : Domain B Y) (len init : A → Nat)
    {body : Kernel (A × List Nat) (B × List Nat)}
    {target : Kernel (X × List Nat) (Y × List Nat)}
    (h : Recode (fun x => (a.encode x.1, x.2)) (fun y => (b.encode y.1, y.2)) body target) :
    Recode a.encode b.encode (Kernel.localArray len init body)
      (Kernel.localArray (fun x => len (a.decode x)) (fun x => init (a.decode x)) target) :=
  localArray h (fun x => by rw [a.left]) (fun x => by rw [a.left])

/-- Allocation changes only the owner's representation, retaining the
newly allocated contents and its exact price. -/
theorem viaAllocate (a : Domain A X) (len init : A → Nat) :
    Recode a.encode (fun y => (a.encode y.1, y.2)) (Kernel.allocate len init)
      (Kernel.allocate (fun x => len (a.decode x)) (fun x => init (a.decode x))) where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    simp [Kernel.allocate, a.left]

/-- The row type of a fresh array is unchanged by recoding its owner. -/
theorem viaAllocateRows (a : Domain A X) (O : Type) [Inhabited O] (len : A → Nat) :
    Recode a.encode (fun y => (a.encode y.1, y.2)) (Kernel.allocateRows O len)
      (Kernel.allocateRows O (fun x => len (a.decode x))) where
  run := by
    intro x y k h
    obtain ⟨rfl, rfl⟩ := h
    simp [Kernel.allocateRows, a.left]

end Engine.Kernel.Recode
