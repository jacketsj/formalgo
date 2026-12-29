import Engine.Wide.BitsShift

/-! Updating a single bit preserves every other place value.
These identities reason about the preallocated quotient column;
no list of place values is built by the runtime. -/
namespace Engine.Wide.Bits
open Engine

-- Sketch: Indexed replacement changes at most one digit.
theorem binary_set {xs : List Nat} (h : Binary xs) (i b : Nat) (hb : b≤1) :
    Binary (xs.set i b) := by
  induction xs generalizing i with
  | nil => simp [Binary]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : Binary xs := fun v hv=>h v (by simp [hv])
    cases i with
    | zero =>
      intro v hv
      simp only [List.set_cons_zero,List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hb
      · exact ht v hv
    | succ i =>
      intro v hv
      simp only [List.set_cons_succ,List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ha
      · exact ih ht i v hv

-- Sketch: An originally zero position contributes only the new
-- digit times its place value. Every other contribution is fixed.
theorem decode_set_zero (xs : List Nat) (i b : Nat) (hi : i<xs.length)
    (hz : Coordinates.read xs i=0) :
    decode (xs.set i b)=decode xs+2^i*b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      have ha : a=0 := hz
      simp [ha,decode,Nat.add_comm]
    | succ i =>
      have ht : Coordinates.read xs i=0 := hz
      simp only [List.set_cons_succ,decode,pow_succ]
      rw [ih i (by simpa using hi) ht]
      ring

-- Sketch: Reading the next most significant prefix adds its
-- low place and doubles the already scanned suffix.
theorem decode_drop_step (xs : List Nat) (i : Nat) (hi : i<xs.length) :
    decode (xs.drop i)=Coordinates.read xs i+2*decode (xs.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons hi,decode,Coordinates.read,List.getElem?_eq_getElem hi]; rfl

end Engine.Wide.Bits
