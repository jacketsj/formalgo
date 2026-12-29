import MachineKit.SliceIncrement

/-! Frame laws for the three range analyses. A call acts on part of
the state. The caller keeps every guarantee about the untouched part,
including a growth allowance different from its stable projection. -/
namespace MachineKit.Control
open Engine

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
    {keep live : A → A} {out : B → B} {p : Kernel A B}

theorem Preserves.first (h : Preserves keep out p) (frame : C → C) :
    Preserves (Prod.map keep frame) (Prod.map out frame) (p.first C) := by
  intro m x y k hm hs hr
  change SizeOK m (out y.1, frame y.2)
  rw [hr.2]
  exact SizeOK.pair_iff.mpr ⟨h hm (SizeOK.pair_iff.mp hs).1 hr.1, (SizeOK.pair_iff.mp hs).2⟩

def Flow.first (h : Flow keep out p) (frame : C → C) :
    Flow (Prod.map keep frame) (Prod.map out frame) (p.first C) where
  cap := h.cap
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨a,b⟩ := h.sound hm hmn (SizeOK.pair_iff.mp hs).1 (SizeOK.pair_iff.mp hk).1 hr.1
    have f := (SizeOK.pair_iff.mp hs).2.widen (Nat.le_add_right n (h.cap.eval m k))
    have g := (SizeOK.pair_iff.mp hk).2.widen (h.cap.covers m k)
    rw [← hr.2] at f
    change SizeOK (h.cap.eval m k) (frame x.2) at g
    rw [← hr.2] at g
    exact ⟨SizeOK.pair_iff.mpr ⟨a, f⟩, SizeOK.pair_iff.mpr ⟨b, g⟩⟩

def SliceIncrement.first (h : SliceIncrement keep live out p) (fixed frame : C → C) :
    SliceIncrement (Prod.map keep fixed) (Prod.map live frame) (Prod.map out frame)
      (p.first C) where
  delta := h.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    have a := h.sound hm hmn (SizeOK.pair_iff.mp hs).1 (SizeOK.pair_iff.mp hk).1 hr.1
    have f := (SizeOK.pair_iff.mp hs).2.widen (Nat.le_add_right n (h.delta.eval m k))
    change SizeOK _ (frame x.2) at f
    rw [← hr.2] at f
    exact SizeOK.pair_iff.mpr ⟨a, f⟩

theorem Preserves.second (h : Preserves keep out p) (frame : C → C) :
    Preserves (Prod.map frame keep) (Prod.map frame out) (p.second C) := by
  intro m x y k hm hs hr
  change SizeOK m (frame y.1, out y.2)
  rw [hr.2]
  exact SizeOK.pair_iff.mpr ⟨(SizeOK.pair_iff.mp hs).1, h hm (SizeOK.pair_iff.mp hs).2 hr.1⟩

def Flow.second (h : Flow keep out p) (frame : C → C) :
    Flow (Prod.map frame keep) (Prod.map frame out) (p.second C) where
  cap := h.cap
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨a,b⟩ := h.sound hm hmn (SizeOK.pair_iff.mp hs).2 (SizeOK.pair_iff.mp hk).2 hr.1
    have f := (SizeOK.pair_iff.mp hs).1.widen (Nat.le_add_right n (h.cap.eval m k))
    have g := (SizeOK.pair_iff.mp hk).1.widen (h.cap.covers m k)
    rw [← hr.2] at f
    change SizeOK (h.cap.eval m k) (frame x.1) at g
    rw [← hr.2] at g
    exact ⟨SizeOK.pair_iff.mpr ⟨f, a⟩, SizeOK.pair_iff.mpr ⟨g, b⟩⟩

def SliceIncrement.second (h : SliceIncrement keep live out p) (fixed frame : C → C) :
    SliceIncrement (Prod.map fixed keep) (Prod.map frame live) (Prod.map frame out)
      (p.second C) where
  delta := h.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    have a := h.sound hm hmn (SizeOK.pair_iff.mp hs).2 (SizeOK.pair_iff.mp hk).2 hr.1
    have f := (SizeOK.pair_iff.mp hs).1.widen (Nat.le_add_right n (h.delta.eval m k))
    change SizeOK _ (frame x.1) at f
    rw [← hr.2] at f
    exact SizeOK.pair_iff.mpr ⟨f, a⟩

end MachineKit.Control
