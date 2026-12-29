import MachineKit.HandleResident

/-! # Reuse a compiled mobile program under a product

Keep the trailing component private during the call. This composes
directly on compiled statements, regardless of the structure or size
of the input proof tree. The static overhead depends only on layouts.
-/

namespace MachineKit.Control.Mobile
open Engine Formalgo.Lib.IR Layout Handles Handles.Isolation

variable {A B : Type} [Layout A] [Layout B] {limit : Nat} {p : Kernel A B}

/-- The widened bound covers the simulated run and both sets of live arrays. -/
def frameRange (a : Mobile p limit) : Envelope :=
  (a.range.thenDo (.linear a.factor)).thenDo .plus

theorem allowance_le {d D e n m q j k f : Nat} (hj : j ≤ f*k) (pos : 0 < j) :
    allowance d D e n m q j ≤ allowance d D e n m q f * k := by
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hj
    omega
  have h₁ := Nat.le_mul_of_pos_right (bankPrice d e n + 1) hk
  have h₂ := Nat.le_mul_of_pos_right (leavePrice D e n m q) hk
  have h₃ := Nat.mul_le_mul_left (n+2) hj
  unfold allowance
  rw [Nat.add_mul _ (leavePrice ..), Nat.add_mul _ (_ * f),Nat.mul_assoc]
  omega

-- Sketch: The input prefix gives a standalone resident. Run its certificate
-- once and retain the caller suffix using the isolated execution theorem.
def first (a : Mobile p limit) (C : Type) [Layout C] : Mobile (p.first C) limit where
  stmt := region (width (A := A)) (width (A := B)) (width (A := C)) (count (A := A)) (count (A := B)) (count (A := C)) a.stmt
  formed := region_formed ..
  factor := allowance (width (A := A)) (width (A := B)) (width (A := C)) (count (A := A)) (count (A := B)) (count (A := C)) a.factor
  range := a.frameRange
  sound := by
    rintro W ⟨x,c⟩ ⟨y,b⟩ k s ⟨run,hc⟩ h
    change b = c at hc
    subst b
    obtain ⟨u,j,body,last,cost⟩ := a.sound run (front h)
    have hs : s.heap.length = count (A := A) + count (A := C) := by rw [h.heap,blocks]; rfl
    have hu : u.heap.length = count (A := B) := by rw [last.heap,blocks]
    have lo := a.range.covers W k
    let L := a.frameRange.eval W k
    have hi : L = (a.range.eval W k + a.factor*k) + (a.range.eval W k + a.factor*k) := rfl
    have sroom := h.space
    have uroom := last.space
    have hs' := h.widen (show W ≤ L by omega)
    have hu' := last.widen (show a.range.eval W k ≤ L by omega)
    obtain ⟨r,physical,positive⟩ := realize (d := width (A := A)) (D := width (A := B)) (e := width (A := C))
      hs hu hs'.one (by omega) (by omega) (fits_env hs') (fits_env hu') body
    exact ⟨_,_,physical,resident_joined hs' hu' r (by omega),allowance_le cost positive⟩

end MachineKit.Control.Mobile
