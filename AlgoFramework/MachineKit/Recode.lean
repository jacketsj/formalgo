import Engine.Recode
import MachineKit.Pass

/-! A layout may encode a value through a representation view. If a kernel
recodes its runs through that view, the implementation on the encoded
state implements the original kernel with exactly the same envelope. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR

namespace Layout

/-- The source and viewed values occupy identical registers and array blocks. -/
structure Agrees {A X : Type} [Layout A] [Layout X] (f : A → X) : Prop where
  fields : ∀ x, Layout.fields (f x) = Layout.fields x
  arrays : ∀ x, Layout.arrays (f x) = Layout.arrays x

namespace Agrees
variable {A X : Type} [Layout A] [Layout X]

theorem refl (A : Type) [Layout A] : Agrees (id : A → A) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem via {A X : Type} [Layout X] (f : A → X) : @Agrees A X (Layout.via f) _ f := by
  letI : Layout A := Layout.via f
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Identical encodings give equivalent resident-state predicates. -/
theorem resident_iff {f : A → X} (h : Agrees f) {limit W : Nat} {x : A} {st : State} :
    Resident limit W (f x) st ↔ Resident limit W x st := by
  constructor
  · intro hr
    exact ⟨hr.room, hr.input, hr.output, by simpa only [h.arrays x] using hr.heap,
      hr.space, hr.bounded, by simpa only [h.fields x] using hr.fits,
      by simpa only [h.fields x] using hr.values⟩
  · intro hr
    exact ⟨hr.room, hr.input, hr.output, by simpa only [h.arrays x] using hr.heap,
      hr.space, hr.bounded, by simpa only [h.fields x] using hr.fits,
      by simpa only [h.fields x] using hr.values⟩

end Agrees
end Layout

variable {A B X Y : Type} [Layout A] [Layout B] [Layout X] [Layout Y]
    {input : A → X} {output : B → Y} {p : Kernel A B} {q : Kernel X Y} {limit : Nat}

/-- Reuse a compiled implementation through input and output layout views. -/
def Compiled.recode (code : Compiled q limit) (h : Kernel.Recode input output p q)
    (inLayout : Layout.Agrees input) (outLayout : Layout.Agrees output) : Compiled p limit where
  stmt := code.stmt
  formed := code.formed
  factor := code.factor
  sound := by
    intro W x y k st hr hs
    obtain ⟨out, steps, he, ht, hc⟩ := code.sound (h.run hr) (inLayout.resident_iff.mpr hs)
    exact ⟨out, steps, he, outLayout.resident_iff.mp ht, hc⟩

/-- Exact-work recoding keeps the range and the factor of the original pass. -/
def Pass.recode (code : Pass q limit) (h : Kernel.Recode input output p q)
    (inLayout : Layout.Agrees input) (outLayout : Layout.Agrees output) : Pass p limit where
  stmt := code.stmt
  formed := code.formed
  factor := code.factor
  range := code.range
  sound := by
    intro W x y k st hr hs
    obtain ⟨out, steps, he, ht, hc⟩ := code.sound (h.run hr) (inLayout.resident_iff.mpr hs)
    exact ⟨out, steps, he, outLayout.resident_iff.mp ht, hc⟩

end MachineKit.Control
