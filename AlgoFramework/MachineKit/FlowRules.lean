import MachineKit.Flow
import MachineKit.Preserves
import MachineKit.ScopeEffect
import MachineKit.ActionEffect

/-! A sequence of statements can compute quantities that depend only on
the fixed parameters of the enclosing loop. At a loop boundary, reconnect
the growth estimate to a separately proved preservation property. -/
namespace MachineKit.Control
open Engine Layout

variable {A B : Type} [Layout A] [Layout B]

def FixedBound.cleared (u : A → A) {v : Unit → B}
    (h : Protected (id : Unit → Unit) v) : FixedBound u (fun _ => v ()) where
  bound := .stable
  sound := by
    intro m x hm _
    apply h.sound hm
    refine ⟨?_, ?_⟩
    · intro z hz
      change z ∈ [] at hz
      simp at hz
    · intro a ha
      change a ∈ [] at ha
      simp at ha

theorem Preserves.packed (R S : Type) [Formalgo.Code R Nat] [Formalgo.Code S Nat]
    [Inhabited (R × S)] (keep : A → A) (len : A → Nat) :
    Preserves keep (fun y => (keep y.1, ([] : List (R × S))))
      (Kernel.allocateRows (R × S) len) :=
  Preserves.allocatePackedRows keep len

namespace Flow

/-- Absolute estimates for selected outputs and additive estimates for
the remaining outputs meet at one action. Both are uniform in the live state. -/
def action [Inhabited A] (keep : A → A) (out : B → B) (f : A → B)
    (merge : A → A → A) (restore : ∀ x, merge x (keep x) = x)
    (step : ∀ x, Change (merge x) f)
    (save : ∀ x, FixedBound (merge x) (fun y => out (f y)))
    (stepUniform : ∀ x, (step x).delta = (step default).delta)
    (saveUniform : ∀ x, (save x).bound = (save default).bound) :
    Flow keep out (Kernel.act f) where
  cap := ((step default).delta.join (save default).bound).once
  sound := by
    intro m n x y k hm hmn hx hk hr
    obtain ⟨rfl, rfl⟩ := hr
    have fixed : Fixed (merge x) m x := by
      have h := (Fixed.start (u := merge x) hk).step
      rwa [restore] at h
    have hs := (step x).sound hm hmn hx fixed
    have ho := (save x).sound hm fixed
    rw [stepUniform] at hs
    rw [saveUniform] at ho
    exact ⟨hs.widen (Nat.add_le_add_left (le_max_left _ _) _), ho.widen (le_max_right _ _)⟩

/-- Variant taking explicit closed envelopes so kernel uniformity checks
never substitute `default` into the per-state proof tree. -/
def actionCap (keep : A → A) (out : B → B) (f : A → B)
    (merge : A → A → A) (restore : ∀ x, merge x (keep x) = x)
    (stepCap saveCap : Envelope)
    (step : ∀ x, Change (merge x) f)
    (save : ∀ x, FixedBound (merge x) (fun y => out (f y)))
    (stepUniform : ∀ x, (step x).delta = stepCap)
    (saveUniform : ∀ x, (save x).bound = saveCap) :
    Flow keep out (Kernel.act f) where
  cap := (stepCap.join saveCap).once
  sound := by
    intro m n x y k hm hmn hx hk hr
    obtain ⟨rfl, rfl⟩ := hr
    have fixed : Fixed (merge x) m x := by
      have h := (Fixed.start (u := merge x) hk).step
      rwa [restore] at h
    have hs := (step x).sound hm hmn hx fixed
    have ho := (save x).sound hm fixed
    rw [stepUniform] at hs
    rw [saveUniform] at ho
    exact ⟨hs.widen (Nat.add_le_add_left (le_max_left _ _) _), ho.widen (le_max_right _ _)⟩

/-- In a nested loop the absolute allowance may grow at each step.
Only the fields that retain their initial cap are carried as parameters. -/
def repeatEffect {keep out : A → A} {p : Kernel A A}
    (h : Flow keep out p) (held : Preserves keep keep p) : Effect keep keep p :=
  h.toEffect held

def loop {keep out : A → A} {p : Kernel A A}
    (h : Flow keep out p) (held : Preserves keep keep p) (g : A → Prop) :
    Flow keep keep (Kernel.loop g p) :=
  ((h.repeatEffect held).loop g).flow

/-- Initialization pays for the size of a fresh array even when its
length depends on a field outside the protected part. -/
def initialized (keep : A → A) (R : Type) [Inhabited R] [Layout (List R)]
    (len : A → Nat) (cap : Envelope)
    (fresh : ∀ m l, SizeOK (cap.eval m (l + 1)) (List.replicate l (default : R))) :
    Flow keep (fun y => (keep y.1, y.2)) (Kernel.allocateRows R len) where
  cap := cap
  sound := by
    intro m n x y k _ _ hs hk hr
    obtain ⟨rfl, rfl⟩ := hr
    have ha := fresh m (len x)
    exact ⟨SizeOK.pair_iff.mpr ⟨hs.widen (Nat.le_add_right _ _),
      ha.widen (Nat.le_add_left _ _)⟩, SizeOK.pair_iff.mpr ⟨hk.widen (cap.covers ..), ha⟩⟩

def allocateNats (keep : A → A) (len : A → Nat) :
    Flow keep (fun y => (keep y.1, y.2)) (Kernel.allocateRows Nat len) :=
  initialized keep Nat len (.linear 1) Effect.allocateNats_bound

def allocatePackedRows (R S : Type) [Layout R] [Layout S] [Formalgo.Code R Nat]
    [Formalgo.Code S Nat] [Flat R] [Flat S] [Inhabited (R × S)] (keep : A → A) (len : A → Nat) :
    Flow keep (fun y => (keep y.1, y.2)) (Kernel.allocateRows (R × S) len) :=
  initialized keep (R × S) len (Effect.rowsEnvelope _) Effect.allocateRows_bound

end Flow
end MachineKit.Control
