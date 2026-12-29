import Engine.Domain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs

/-! Canonical positive and negative parts of signed integers. Arithmetic
and comparison reduce to ordinary natural operations on these parts. -/

namespace MachineKit.Signed

open scoped BigOperators

/-- The positive part of an integer. -/
def pos (z : Int) : Nat := z.toNat

/-- The magnitude of the negative part of an integer. -/
def neg (z : Int) : Nat := (-z).toNat

/-- Recover the signed value from its two parts. -/
theorem decompose (z : Int) : (pos z : Int) - (neg z : Int) = z :=
  Int.toNat_sub_toNat_neg z

/-- Represent a signed value by its canonical pair of natural parts. -/
def domain : Engine.Domain Int (Nat × Nat) where
  encode z := (pos z, neg z)
  decode p := (p.1 : Int) - p.2
  left := decompose

theorem domain_encode (z : Int) : domain.encode z = (pos z, neg z) := rfl

theorem domain_decode (p : Nat × Nat) : domain.decode p = (p.1 : Int) - p.2 := rfl

theorem decode_encode (z : Int) : domain.decode (domain.encode z) = z := decompose z

theorem toNat_eq (z : Int) : z.toNat = pos z := rfl

theorem abs_eq (z : Int) : z.natAbs = pos z + neg z :=
  (Int.toNat_add_toNat_neg_eq_natAbs z).symm

theorem pos_neg (z : Int) : pos (-z) = neg z := rfl

theorem neg_neg (z : Int) : neg (-z) = pos z := by
  change (-(-z)).toNat = z.toNat
  rw [Int.neg_neg]

theorem pos_natCast (n : Nat) : pos (n : Int) = n := Int.toNat_natCast n

theorem neg_natCast (n : Nat) : neg (n : Int) = 0 := Int.toNat_neg_natCast n

private theorem parts_of_eq {z : Int} {a b : Nat} (h : z = (a : Int) - b) :
    pos z = a - b ∧ neg z = b - a := by
  rw [h]
  refine ⟨Int.toNat_sub a b, ?_⟩
  change (-((a : Int) - b)).toNat = b - a
  rw [neg_sub]
  exact Int.toNat_sub b a

/-- Encoding a decoded pair normalizes both components. -/
theorem encode_decode (p : Nat × Nat) :
    domain.encode (domain.decode p) = (p.1 - p.2, p.2 - p.1) := by
  have h := parts_of_eq (z := domain.decode p) (a := p.1) (b := p.2) rfl
  exact Prod.ext h.1 h.2

/-- The valid representations are precisely the canonical pairs. -/
theorem valid_iff (p : Nat × Nat) :
    domain.valid p ↔ p.1 = 0 ∨ p.2 = 0 := by
  rw [Engine.Domain.valid, encode_decode, Prod.mk.injEq]
  omega

/-- Decoding and re-encoding preserves a canonical pair. -/
theorem encode_decode_of_canonical (p : Nat × Nat) (h : p.1 = 0 ∨ p.2 = 0) :
    domain.encode (domain.decode p) = p :=
  (valid_iff p).mpr h

private theorem add_parts (x y : Int) :
    pos (x + y) = (pos x + pos y) - (neg x + neg y) ∧
      neg (x + y) = (neg x + neg y) - (pos x + pos y) := by
  apply parts_of_eq
  simp only [Nat.cast_add]
  have hx := decompose x
  have hy := decompose y
  omega

theorem pos_add (x y : Int) : pos (x + y) = (pos x + pos y) - (neg x + neg y) :=
  (add_parts x y).1

theorem neg_add (x y : Int) : neg (x + y) = (neg x + neg y) - (pos x + pos y) :=
  (add_parts x y).2

private theorem sub_parts (x y : Int) :
    pos (x - y) = (pos x + neg y) - (neg x + pos y) ∧
      neg (x - y) = (neg x + pos y) - (pos x + neg y) := by
  apply parts_of_eq
  simp only [Nat.cast_add]
  have hx := decompose x
  have hy := decompose y
  omega

theorem pos_sub (x y : Int) : pos (x - y) = (pos x + neg y) - (neg x + pos y) :=
  (sub_parts x y).1

theorem neg_sub (x y : Int) : neg (x - y) = (neg x + pos y) - (pos x + neg y) :=
  (sub_parts x y).2

private theorem mul_parts (x y : Int) :
    pos (x * y) = (pos x * pos y + neg x * neg y) - (pos x * neg y + neg x * pos y) ∧
      neg (x * y) = (pos x * neg y + neg x * pos y) - (pos x * pos y + neg x * neg y) := by
  apply parts_of_eq
  simp only [Nat.cast_add, Nat.cast_mul]
  calc
    x * y = ((pos x : Int) - neg x) * ((pos y : Int) - neg y) := by rw [decompose x, decompose y]
    _ = _ := by rw [sub_mul, mul_sub, mul_sub]; omega

theorem pos_mul (x y : Int) :
    pos (x * y) = (pos x * pos y + neg x * neg y) - (pos x * neg y + neg x * pos y) :=
  (mul_parts x y).1

theorem neg_mul (x y : Int) :
    neg (x * y) = (pos x * neg y + neg x * pos y) - (pos x * pos y + neg x * neg y) :=
  (mul_parts x y).2

private theorem sum_parts {n : Nat} (f : Fin n → Int) :
    pos (∑ i, f i) = (∑ i, pos (f i)) - (∑ i, neg (f i)) ∧
      neg (∑ i, f i) = (∑ i, neg (f i)) - (∑ i, pos (f i)) := by
  apply parts_of_eq
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (decompose (f i)).symm)

theorem pos_sum {n : Nat} (f : Fin n → Int) :
    pos (∑ i, f i) = (∑ i, pos (f i)) - (∑ i, neg (f i)) :=
  (sum_parts f).1

theorem neg_sum {n : Nat} (f : Fin n → Int) :
    neg (∑ i, f i) = (∑ i, neg (f i)) - (∑ i, pos (f i)) :=
  (sum_parts f).2

theorem le_iff (x y : Int) : x ≤ y ↔ pos x + neg y ≤ neg x + pos y := by
  have hx := decompose x
  have hy := decompose y
  omega

theorem lt_iff (x y : Int) : x < y ↔ pos x + neg y < neg x + pos y := by
  have hx := decompose x
  have hy := decompose y
  omega

theorem eq_iff (x y : Int) : x = y ↔ pos x + neg y = neg x + pos y := by
  have hx := decompose x
  have hy := decompose y
  omega

end MachineKit.Signed

