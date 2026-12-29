import Engine.Scope
import MachineKit.Effect
import MachineKit.Preserves

/-! Memory allocation can grow the live-value bound in proportion to its
work. Releasing private storage projects the bound onto the retained part. -/
namespace MachineKit.Control.Effect
open Engine Layout

variable {A B C : Type} [Layout A] [Layout B] [Layout C]

/-- Leave the arena with the protected part of the public output intact. -/
def scope {keep : A → A} (out : B → B) (drop : C → C)
    {q : Kernel A (B × C)} (h : Effect keep (fun y => (out y.1, drop y.2)) q) :
    Effect keep out (Kernel.scope q) where
  delta := h.delta
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨extra, j, hq, rfl⟩ := hr
    obtain ⟨hsize, hout⟩ := h.sound hm hmn hs hk hq
    have le := h.delta.mono (Nat.le_refl m) (Nat.le_add_right j 1)
    exact ⟨(SizeOK.pair_iff.mp hsize).1.widen (Nat.add_le_add_left le n),
      (SizeOK.pair_iff.mp hout).1⟩

/-- Allocation pays for the new length, while a protected initializer
ensures that all new cells fit within the original protected cap. -/
def allocate (keep : A → A) (len init : A → Nat) (h : Protected keep init) :
    Effect keep (fun y => (keep y.1, ([] : List Nat))) (Kernel.allocate len init) where
  delta := .linear 1
  sound := by
    intro m n x y k hm hmn hs hk hr
    obtain ⟨rfl, rfl⟩ := hr
    have hw : n ≤ n + (Envelope.linear 1).eval m (len x + 1) := Nat.le_add_right _ _
    have hi := SizeOK.nat_iff.mp (h.sound hm hk)
    refine ⟨SizeOK.pair_iff.mpr ⟨hs.widen hw, SizeOK.list_iff.mpr ⟨?_, ?_⟩⟩,
      SizeOK.pair_iff.mpr ⟨hk, SizeOK.list_iff.mpr ⟨Nat.zero_lt_of_lt hm, by simp⟩⟩⟩
    · simp [Envelope.linear]; omega
    · intro v hv
      rw [(List.mem_replicate.mp hv).2]
      exact hi.trans_le (hmn.trans hw)

/-- The natural-word instance needs no assumption on initialization. -/
def allocateNats (keep : A → A) (len : A → Nat) :
    Effect keep (fun y => (keep y.1, ([] : List Nat))) (Kernel.allocateRows Nat len) :=
  allocate keep len (fun _ => 0) (Protected.zero keep)

private theorem word_le_sum {xs : List Nat} {v : Nat} (hv : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.le_add_right _ _
    · exact (ih hv).trans (Nat.le_add_left _ _)

/-- Every word of a repeated row comes from its fixed encoding. The
payload length is the repeat count multiplied by the row width. -/
private theorem packed_replicate {B C : Type} [Layout B] [Layout C]
    [Formalgo.Code B Nat] [Formalgo.Code C Nat] [Flat B] [Flat C]
    (row : B × C) (len cap : Nat) (hl : len < cap)
    (hp : width (A := B × C) * len < cap) (hv : (words row).sum < cap) :
    SizeOK cap (List.replicate len row) := by
  have packed : SizeOK cap (rows (List.replicate len row)) := by
    apply SizeOK.pair_iff.mpr
    refine ⟨SizeOK.nat_iff.mpr (by simpa [rows] using hl), SizeOK.list_iff.mpr ⟨?_, ?_⟩⟩
    · change (rows (List.replicate len row)).2.length < cap
      simpa only [length_payload, List.length_replicate] using hp
    · intro v hmem
      change v ∈ (List.replicate len row).flatMap words at hmem
      obtain ⟨r, hr, hword⟩ := List.mem_flatMap.mp hmem
      rw [(List.mem_replicate.mp hr).2] at hword
      exact (word_le_sum hword).trans_lt hv
  exact ⟨packed.fits, packed.bounded⟩

/-- The default natural-word allocation fits the same linear allowance
independently of the current length. -/
theorem allocateNats_bound (m len : Nat) :
    SizeOK ((Envelope.linear 1).eval m (len + 1)) (List.replicate len (0 : Nat)) := by
  apply SizeOK.list_iff.mpr
  refine ⟨?_, ?_⟩
  · simp [Envelope.linear]; omega
  · intro v hv
    rw [(List.mem_replicate.mp hv).2]
    simp [Envelope.linear]; omega

/-- A fixed width and default encoding determine the allocation allowance. -/
def rowsEnvelope (R : Type) [Layout R] [Formalgo.Code R Nat] [Inhabited R] : Envelope :=
  .linear (width (A := R) + (words (default : R)).sum + 1)

/-- The allocation work alone bounds the new packed payload and its
logical length, even if the length depends on the whole evolving state. -/
theorem allocateRows_bound {B C : Type} [Layout B] [Layout C]
    [Formalgo.Code B Nat] [Formalgo.Code C Nat] [Flat B] [Flat C] [Inhabited (B × C)]
    (m len : Nat) : SizeOK ((rowsEnvelope (B × C)).eval m (len + 1))
      (List.replicate len (default : B × C)) := by
  let w := width (A := B × C)
  let s := (words (default : B × C)).sum
  let d := w + s + 1
  let cap := m + d * (len + 1)
  change SizeOK cap _
  apply packed_replicate
  · have hd : 1 ≤ d := by dsimp [d]; omega
    have hl := Nat.mul_le_mul_right (len + 1) hd
    simp only [Nat.one_mul] at hl
    dsimp [cap]; omega
  · have hwd : w ≤ d := by dsimp [d]; omega
    have hl := Nat.mul_le_mul_right len hwd
    change w * len < cap
    dsimp [cap]
    rw [Nat.mul_succ]
    dsimp [d] at *
    omega
  · change s < cap
    dsimp [cap]
    rw [Nat.mul_succ]
    dsimp [d]
    omega

/-- Packed rows increase the allowance proportionally to their fixed
width and abstract allocation work. The fixed default row's encoding
also bounds all newly initialized words. -/
def allocateRows {B C : Type} [Layout B] [Layout C]
    [Formalgo.Code B Nat] [Formalgo.Code C Nat] [Flat B] [Flat C] [Inhabited (B × C)]
    (keep : A → A) (len : A → Nat) :
    Effect keep (fun y => (keep y.1, ([] : List (B × C))))
      (Kernel.allocateRows (B × C) len) where
  delta := rowsEnvelope (B × C)
  sound := by
    intro m n x y k hm _ hs hk hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨SizeOK.pair_iff.mpr ⟨hs.widen (Nat.le_add_right _ _),
      (allocateRows_bound (B := B) (C := C) m (len x)).widen (Nat.le_add_left _ _)⟩,
      SizeOK.pair_iff.mpr ⟨hk, ?_⟩⟩
    exact SizeOK.emptyRows hm

end MachineKit.Control.Effect
