import MachineKit.SliceIncrement
import MachineKit.Preserves
import MachineKit.QuoteChanges

/-! Local increments can bound selected observations independently of
other live data. Allocated arrays may be absent from a chosen observation,
so their initialization needs no arithmetic estimate for that observation. -/
namespace MachineKit.Control.SliceIncrement
open Engine

variable {A B : Type} [Layout A] [Layout B]

/-- The frozen protected input determines a fixed-field invariant for the
observed live state. Restore the original state before evaluating the
output expression, which need only preserve the additive bound. -/
def action [Inhabited A] (keep live : A → A) (out : B → B) (f : A → B)
    (freeze origin : A → A → A)
    (reconstruct : ∀ x, freeze x (keep x) = live x)
    (recover : ∀ x, origin x (live x) = x)
    (step : ∀ x, Change (freeze x) (fun y => out (f (origin x y))))
    (uniform : ∀ x, (step x).delta = (step default).delta) :
    SliceIncrement keep live out (Kernel.act f) where
  delta := (step default).delta.once
  sound := by
    intro m n x y k hm hmn hl hk hr
    obtain ⟨rfl, rfl⟩ := hr
    have fixed : Fixed (freeze x) m (live x) := by
      have h := (Fixed.start (u := freeze x) hk).step
      rwa [reconstruct] at h
    have hs := (step x).sound hm hmn hl fixed
    rw [uniform] at hs
    simpa only [recover, Envelope.once] using hs

/-- Variant taking an explicit closed envelope so the kernel uniformity check
never substitutes `default` into the per-state proof tree. -/
def actionCap (keep live : A → A) (out : B → B) (f : A → B)
    (freeze origin : A → A → A)
    (reconstruct : ∀ x, freeze x (keep x) = live x)
    (recover : ∀ x, origin x (live x) = x)
    (stepCap : Envelope)
    (step : ∀ x, Change (freeze x) (fun y => out (f (origin x y))))
    (uniform : ∀ x, (step x).delta = stepCap) :
    SliceIncrement keep live out (Kernel.act f) where
  delta := stepCap.once
  sound := by
    intro m n x y k hm hmn hl hk hr
    obtain ⟨rfl, rfl⟩ := hr
    have fixed : Fixed (freeze x) m (live x) := by
      have h := (Fixed.start (u := freeze x) hk).step
      rwa [reconstruct] at h
    have hs := (step x).sound hm hmn hl fixed
    rw [uniform] at hs
    simpa only [recover, Envelope.once] using hs

/-- Preserved observations fit the initial cap, hence also the enlarged
live cap. -/
def ofPreserves {keep : A → A} {out : B → B} {p : Kernel A B}
    (live : A → A) (h : Preserves keep out p) : SliceIncrement keep live out p where
  delta := .stable
  sound hm hmn _ hk hr := (h hm hk hr).widen (hmn.trans (Nat.le_add_right _ _))

/-- An observation discarding the fresh word array retains only its
previously bounded fields and an empty list. -/
def allocate (keep live : A → A) (len init : A → Nat) :
    SliceIncrement keep live (fun z => (live z.1, ([] : List Nat))) (Kernel.allocate len init) where
  delta := .stable
  sound := by
    intro m n x y k hm hmn hl _ hr
    obtain ⟨rfl, rfl⟩ := hr
    refine SizeOK.pair_iff.mpr ⟨hl.widen (Nat.le_add_right _ _), ?_⟩
    exact SizeOK.list_iff.mpr ⟨by simp; omega, by simp⟩

/-- Default natural-word allocation obeys the same observation bound. -/
def allocateNats (keep live : A → A) (len : A → Nat) :
    SliceIncrement keep live (fun z => (live z.1, ([] : List Nat))) (Kernel.allocateRows Nat len) :=
  allocate keep live len (fun _ => 0)

/-- Dropping a packed row allocation also leaves an empty payload,
regardless of the row type, length and initializer. -/
def packed (R S : Type) [Formalgo.Code R Nat] [Formalgo.Code S Nat] [Inhabited (R × S)]
    (keep live : A → A) (len : A → Nat) :
    SliceIncrement keep live (fun z => (live z.1, ([] : List (R × S))))
      (Kernel.allocateRows (R × S) len) where
  delta := .stable
  sound := by
    intro m n x y k hm hmn hl _ hr
    obtain ⟨rfl, rfl⟩ := hr
    exact SizeOK.pair_iff.mpr ⟨hl.widen (Nat.le_add_right _ _),
      (SizeOK.emptyRows hm).widen (hmn.trans (Nat.le_add_right _ _))⟩

end MachineKit.Control.SliceIncrement

namespace MachineKit.Control

/-- A test can give some fields a tighter cap for one iteration. It
suffices for the original protected fields to survive the back edge. -/
def Flow.guardedStep {A : Type} [Layout A]
    {keep active finish capped : A → A} {p : Engine.Kernel A A} (g : A → Prop)
    (preserved : Preserves keep keep p) (bounds : Flow active finish p)
    (protection : Protected keep capped) (eq : ∀ x, g x → active x = capped x) :
    Effect keep keep (Engine.Kernel.during g p) where
  delta := bounds.cap
  sound := by
    intro m n x y k hm hmn hs hk hr
    have hf : SizeOK m (active x) := eq x hr.1 ▸ protection.sound hm hk
    exact ⟨(bounds.sound hm hmn hs hf hr.2).1, preserved hm hk hr.2⟩

end MachineKit.Control
