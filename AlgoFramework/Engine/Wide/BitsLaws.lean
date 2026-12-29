import Engine.Wide.Bits
import Engine.Coordinates
import Mathlib.Tactic.Ring

/-! Positional laws used solely in the proof of the bounded
binary regions. The executable regions never evaluate decode. -/
namespace Engine.Wide.Bits

-- Sketch: The second block is shifted by the width of the first.
theorem decode_append (xs ys : List Nat) :
    decode (xs++ys)=decode xs+2^xs.length*decode ys := by
  induction xs with
  | nil => simp [decode]
  | cons x xs ih =>
    simp only [List.cons_append,decode,List.length_cons,ih,pow_succ]
    ring

-- Sketch: A zero-filled column represents zero at every width.
@[simp] theorem decode_zero (L : Nat) : decode (List.replicate L 0)=0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [List.replicate_succ,decode,ih]

-- Sketch: Extend the low prefix by its next place value.
theorem decode_take_succ (xs : List Nat) (i : Nat) (hi : i<xs.length) :
    decode (xs.take (i+1))=decode (xs.take i)+2^i*Coordinates.read xs i := by
  rw [List.take_succ_eq_append_getElem hi,decode_append,List.length_take,min_eq_left hi.le]
  simp [decode,Coordinates.read,List.getElem?_eq_getElem hi]

-- Sketch: At each position, complementary binary digits sum to one.
theorem complement_sum (xs : List Nat) (h : ∀ b∈xs,b≤1) :
    decode xs+decode (xs.map (fun b=>1-b))+1=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht:=ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons,decode,List.length_cons,pow_succ]
    omega

-- Sketch: Splitting at a place value exposes the remainder modulo
-- that power of two, since the valid low prefix fits its width.
theorem decode_take_mod (xs : List Nat) (i : Nat) (hi : i≤xs.length)
    (hb : ∀ b∈xs,b≤1) : decode (xs.take i)=decode xs%2^i := by
  have he := decode_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop,List.length_take,min_eq_left hi] at he
  have hlt := decode_lt (xs:=xs.take i) (fun b h=>hb b (List.mem_of_mem_take h))
  rw [List.length_take,min_eq_left hi] at hlt
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

-- Sketch: The padded prefix consists of valid binary cells.
theorem encode_zero (L : Nat) : encode L 0=List.replicate L 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [encode,List.replicate_succ,ih]

end Engine.Wide.Bits
