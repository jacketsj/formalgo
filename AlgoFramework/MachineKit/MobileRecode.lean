import MachineKit.Mobile
import MachineKit.Recode

/-! A mobile implementation can use a mathematically checked layout
view without recompiling it. This is the mobile counterpart of
Compiled.recode and Pass.recode, and preserves the actual work factor
and live-range envelope. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

variable {A B X Y : Type} [Layout A] [Layout B] [Layout X] [Layout Y]
variable {input : A→X} {output : B→Y} {p : Kernel A B} {q : Kernel X Y} {limit : Nat}

def Mobile.recodeLayout (code : Mobile q limit) (h : Kernel.Recode input output p q)
    (inLayout : Layout.Agrees input) (outLayout : Layout.Agrees output) : Mobile p limit where
  stmt := code.stmt
  formed := code.formed
  factor := code.factor
  range := code.range
  sound := by
    intro W x y k st hr hs
    obtain ⟨out, steps, he, ht, hc⟩ := code.sound (h.run hr) (inLayout.resident_iff.mpr hs)
    exact ⟨out,steps,he,outLayout.resident_iff.mp ht,hc⟩

end MachineKit.Control
