import MachineKit.Protected
import MachineKit.Rows
import Engine.Scope
import Engine.Collect

/-! A proof-only certificate that selected state components preserve an
original size bound. Unselected data can evolve or allocate freely. -/

namespace MachineKit.Control
open Engine

def Preserves {A B : Type} [Layout A] [Layout B] (keep : A → A) (out : B → B)
    (p : Kernel A B) : Prop :=
  ∀ {m x y k}, 1 < m → SizeOK m (keep x) → p.run x y k → SizeOK m (out y)

/-- The packed representation of an empty row array has only zero-valued
length fields and no payload cells. -/
theorem SizeOK.emptyRows {R S : Type} [Formalgo.Code R Nat] [Formalgo.Code S Nat]
    {m : Nat} (hm : 1 < m) : SizeOK m ([] : List (R × S)) := by
  have h : SizeOK m ((0 : Nat), ([] : List Nat)) :=
    SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (Nat.zero_lt_of_lt hm),
      SizeOK.list_iff.mpr ⟨Nat.zero_lt_of_lt hm, by simp⟩⟩
  exact ⟨h.fits, h.bounded⟩

namespace Protected

theorem emptyRows {A R S : Type} [Layout A] [Formalgo.Code R Nat] [Formalgo.Code S Nat]
    (keep : A → A) : Protected keep (fun _ => ([] : List (R × S))) :=
  ⟨fun hm _ => SizeOK.emptyRows hm⟩

end Protected

namespace Preserves
variable {A B C : Type} [Layout A] [Layout B] [Layout C]
  {keep : A → A} {out : B → B} {final : C → C} {p q : Kernel A B}

theorem action (keep : A → A) (out : B → B) (f : A → B)
    (h : Protected keep (fun x => out (f x))) : Preserves keep out (Kernel.act f) := by
  intro m x y k hm hs hp
  obtain ⟨rfl, rfl⟩ := hp
  exact h.sound hm hs

theorem thenDo {r : Kernel B C} (h : Preserves keep out p) (next : Preserves out final r) :
    Preserves keep final (p.thenDo r) := by
  intro m x z k hm hs hp
  obtain ⟨y, i, j, h₁, h₂, rfl⟩ := hp
  exact next hm (h hm hs h₁) h₂

theorem branch (h : Preserves keep out p) (next : Preserves keep out q) (g : A → Prop) :
    Preserves keep out (Kernel.branch g p q) := by
  intro m x y k hm hs hp
  rcases hp with ⟨_, i, hp, rfl⟩ | ⟨_, i, hp, rfl⟩
  · exact h hm hs hp
  · exact next hm hs hp

/-- Further restrict the protected portion of the output. -/
theorem narrow (h : Preserves keep out p) (target : B → B) (bound : Protected out target) :
    Preserves keep target p :=
  fun hm hs hp => bound.sound hm (h hm hs hp)

/-- Supply the needed input protection from a different protected
observation. -/
theorem weakenInput (h : Preserves keep out p) (source : A → A)
    (bound : Protected source keep) : Preserves source out p :=
  fun hm hs hp => h hm (bound.sound hm hs) hp

theorem loop {body : Kernel A A} (h : Preserves keep keep body) (g : A → Prop) :
    Preserves keep keep (Kernel.loop g body) := by
  intro m x y k hm hs hp
  change Kernel.Repeat g body x y k at hp
  induction hp with
  | stop _ => exact hs
  | step _ hb _ ih => exact ih (h hm hs hb)

/-- Scoping away a trailing component retains the bound on the protected
portion of the public result. -/
theorem scope (out : B → B) (drop : C → C) {q : Kernel A (B × C)}
    (h : Preserves keep (fun y => (out y.1, drop y.2)) q) :
    Preserves keep out (Kernel.scope q) := by
  intro m x y k hm hs hp
  obtain ⟨extra, j, hq, rfl⟩ := hp
  exact (SizeOK.pair_iff.mp (h hm hs hq)).1

/-- Allocation preserves the owner's protected portion. The new array
is entirely unprotected, so neither its length nor its values need fit. -/
theorem allocate (keep : A → A) (len init : A → Nat) :
    Preserves keep (fun y => (keep y.1, ([] : List Nat))) (Kernel.allocate len init) := by
  intro m x y k hm hs hp
  obtain ⟨rfl, rfl⟩ := hp
  exact SizeOK.pair_iff.mpr ⟨hs, SizeOK.list_iff.mpr ⟨Nat.zero_lt_of_lt hm, by simp⟩⟩

theorem allocateRows (keep : A → A) (R : Type) [Inhabited R] [Layout (List R)]
    (len : A → Nat) (empty : ∀ m, 1 < m → SizeOK m ([] : List R)) :
    Preserves keep (fun y => (keep y.1, ([] : List R))) (Kernel.allocateRows R len) := by
  intro m x y k hm hs hp
  obtain ⟨rfl, rfl⟩ := hp
  exact SizeOK.pair_iff.mpr ⟨hs, empty m hm⟩

theorem allocateNats (keep : A → A) (len : A → Nat) :
    Preserves keep (fun y => (keep y.1, ([] : List Nat))) (Kernel.allocateRows Nat len) :=
  allocateRows keep Nat len (fun _ hm =>
    SizeOK.list_iff.mpr ⟨Nat.zero_lt_of_lt hm, by simp⟩)

theorem allocatePackedRows {R S : Type} [Formalgo.Code R Nat] [Formalgo.Code S Nat]
    [Inhabited (R × S)] (keep : A → A) (len : A → Nat) :
    Preserves keep (fun y => (keep y.1, ([] : List (R × S))))
      (Kernel.allocateRows (R × S) len) :=
  allocateRows keep (R × S) len (fun _ hm => SizeOK.emptyRows hm)

end Preserves
end MachineKit.Control
