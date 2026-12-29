import Engine.SignedRatio

/-! Exact canonical rational words. A source rational is encoded by its
signed numerator and positive denominator. Reduction removes the common
factor while preserving the exact rational number, including signed and
zero inputs. The natural representation and its mathematical domain are
independent of the machine realization. -/

namespace Engine.RationalWords
open Engine.FixedGrid
open MachineKit.Signed

abbrev Words := SignedRatio.Ratio

def encode (r : ℚ) : Words := (MachineKit.Signed.domain.encode r.num, r.den)
def decode (x : Words) : ℚ := mkRat (MachineKit.Signed.domain.decode x.1) x.2

def domain : Engine.Domain ℚ Words where
  encode := encode
  decode := decode
  left r := by simp [encode, decode, decode_encode, Rat.mkRat_self]

theorem encode_magnitude (r : ℚ) : magnitude (encode r).1 = r.num.natAbs := by
  exact (abs_eq r.num).symm

theorem encode_canonical (r : ℚ) : FixedGrid.canonical (encode r).1 :=
  (valid_iff _).mp (MachineKit.Signed.domain.valid_encode _)

theorem encode_den_pos (r : ℚ) : 0 < (encode r).2 := r.den_pos

theorem decode_eq (x : Words) : decode x = ((MachineKit.Signed.domain.decode x.1 : ℤ) : ℚ) / x.2 := by
  rw [decode, Rat.mkRat_eq_divInt, Rat.divInt_eq_div]
  simp

theorem model_encode (r : ℚ) : SignedRatio.model (encode r) = (r : ℝ) := by
  rw [SignedRatio.model, raw_eq_signed, encode, decode_encode, Rat.cast_def]

def zero : Words := ((0,0), 1)

def reduce (x : Words) : Words :=
  let p := FixedGrid.normalize x.1
  let g := (magnitude p).gcd x.2
  if x.2 = 0 then zero else (FixedGrid.trunc g p, x.2 / g)

/-- Normalization of a canonical signed pair commutes with conversion
to Lean's exact rational. Negative integer division is exact because the
gcd divides the signed numerator. -/
private theorem reduce_canonical (p : Parts) (d : Nat) (hp : canonical p) :
    reduce (p,d) = encode (decode (p,d)) := by
  rcases p with ⟨a,b⟩
  rw [reduce, canonical_normalize _ hp]
  by_cases hd : d = 0
  · simp [hd, zero, encode, decode, MachineKit.Signed.domain_encode, pos, neg]
  rw [if_neg hd]
  rcases hp with ha | hb
  · change a = 0 at ha
    subst a
    have hdiv : ((b.gcd d : Nat) : Int) ∣ (b : Int) := by
      exact_mod_cast Nat.gcd_dvd_left b d
    simp only [magnitude, Nat.zero_add, encode, decode, MachineKit.Signed.domain_decode,
      Nat.cast_zero, zero_sub, Rat.num_mkRat, Rat.den_mkRat, if_neg hd, Int.natAbs_neg,
      Int.natAbs_natCast, Nat.gcd_comm d b, Int.neg_ediv_of_dvd hdiv,
      ← Int.natCast_ediv, MachineKit.Signed.domain_encode, pos_neg, neg_neg,
      pos_natCast, neg_natCast, FixedGrid.trunc, Nat.zero_div]
  · change b = 0 at hb
    subst b
    simp [magnitude, encode, decode, MachineKit.Signed.domain_decode,
      Rat.num_mkRat, Rat.den_mkRat, hd, Nat.gcd_comm d a,
      ← Int.natCast_ediv, MachineKit.Signed.domain_encode, pos_natCast, neg_natCast,
      FixedGrid.trunc]

/-- The total reducer agrees with the canonical encoding on every raw
pair, including a zero denominator, whose rational interpretation is zero. -/
theorem reduce_eq (x : Words) : reduce x = encode (decode x) := by
  have hc := normalize_canonical x.1
  have he : reduce x = reduce (FixedGrid.normalize x.1, x.2) := by
    unfold reduce
    rw [canonical_normalize _ hc]
  have hd : decode x = decode (FixedGrid.normalize x.1, x.2) := by
    unfold decode
    rw [normalize_eq_signed, Engine.Domain.left]
  rw [he, reduce_canonical _ _ hc, ← hd]

theorem reduce_encode (r : ℚ) : reduce (encode r) = encode r := by
  rw [reduce_eq, show decode (encode r) = r from domain.left r]

theorem reduce_valid (x : Words) : domain.valid (reduce x) := by
  rw [reduce_eq]
  exact domain.valid_encode _

end Engine.RationalWords
