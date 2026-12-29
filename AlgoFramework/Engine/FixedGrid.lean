import MachineKit.SignedFacts
import Mathlib.Tactic

/-! A signed fixed-grid scalar representation for natural-word arithmetic.
A pair of natural parts represents an integer numerator on a common grid
of resolution 1/S. The representation is finite; the real value is only
its mathematical interpretation. No operation in this module evaluates an
arbitrary real input. Arithmetic uses ordinary natural multiplication,
saturating subtraction, comparisons, and floor division. -/

namespace Engine.FixedGrid

abbrev Parts := Nat × Nat

/-- The signed unscaled numerator and its interpretation on the grid. -/
noncomputable def raw (p : Parts) : ℝ := (p.1 : ℝ) - p.2
noncomputable def value (S : Nat) (p : Parts) : ℝ := raw p / (S : ℝ)
def canonical (p : Parts) : Prop := p.1 = 0 ∨ p.2 = 0
def magnitude (p : Parts) : Nat := p.1 + p.2

def normalize (p : Parts) : Parts := (p.1 - p.2, p.2 - p.1)

/-- The finite representation is the existing canonical signed-numerator
domain, with its natural arithmetic written explicitly for compilation. -/
theorem normalize_eq_signed (p : Parts) :
    normalize p = MachineKit.Signed.domain.encode (MachineKit.Signed.domain.decode p) :=
  (MachineKit.Signed.encode_decode p).symm

theorem raw_eq_signed (p : Parts) : raw p = (MachineKit.Signed.domain.decode p : ℝ) := by
  simp [raw, MachineKit.Signed.domain_decode]

theorem normalize_canonical (p : Parts) : canonical (normalize p) := by
  rw [normalize_eq_signed]
  exact (MachineKit.Signed.valid_iff _).mp (MachineKit.Signed.domain.valid_encode _)

theorem raw_normalize (p : Parts) : raw (normalize p) = raw p := by
  simp only [raw_eq_signed, normalize_eq_signed, Engine.Domain.left]

theorem canonical_normalize (p : Parts) (h : canonical p) : normalize p = p :=
  (normalize_eq_signed p).trans (MachineKit.Signed.encode_decode_of_canonical p h)

def negate (p : Parts) : Parts := (p.2, p.1)

theorem raw_negate (p : Parts) : raw (negate p) = -raw p := by
  unfold raw negate
  ring

def add (p q : Parts) : Parts := normalize (p.1 + q.1, p.2 + q.2)
def sub (p q : Parts) : Parts := normalize (p.1 + q.2, p.2 + q.1)

theorem raw_add (p q : Parts) : raw (add p q) = raw p + raw q := by
  rw [add, raw_normalize]
  simp only [raw, Nat.cast_add]
  ring

theorem raw_sub (p q : Parts) : raw (sub p q) = raw p - raw q := by
  rw [sub, raw_normalize]
  simp only [raw, Nat.cast_add]
  ring

/-- Addition and subtraction on an exact common grid require no rounding. -/
theorem value_add (S : Nat) (p q : Parts) :
    value S (add p q) = value S p + value S q := by
  simp [value, raw_add, add_div]

theorem value_sub (S : Nat) (p q : Parts) :
    value S (sub p q) = value S p - value S q := by
  simp [value, raw_sub, sub_div]

/-- Compare signed numerators using natural sums, before interpreting
the common positive denominator. -/
def le (p q : Parts) : Bool := decide (p.1 + q.2 ≤ p.2 + q.1)

theorem le_value (S : Nat) (hS : 0 < S) (p q : Parts) :
    le p q = true ↔ value S p ≤ value S q := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  unfold le value raw
  rw [decide_eq_true_eq, div_le_div_iff_of_pos_right hs]
  change p.1 + q.2 ≤ p.2 + q.1 ↔ _
  have hc : p.1 + q.2 ≤ p.2 + q.1 ↔
      (p.1 : ℝ) + q.2 ≤ (p.2 : ℝ) + q.1 := by exact_mod_cast Iff.rfl
  rw [hc]
  constructor <;> intro h <;> linarith

/-- An exact unscaled signed product. Its two parts are reduced before
truncating, so opposite signs cannot accumulate separately. -/
def rawMul (p q : Parts) : Parts :=
  normalize (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)

theorem raw_rawMul (p q : Parts) : raw (rawMul p q) = raw p * raw q := by
  rw [rawMul, raw_normalize]
  simp only [raw, Nat.cast_add, Nat.cast_mul]
  ring

def scale (s : Nat) (p : Parts) : Parts := (s * p.1, s * p.2)

theorem raw_scale (s : Nat) (p : Parts) : raw (scale s p) = (s : ℝ) * raw p := by
  simp only [raw, scale, Nat.cast_mul]
  ring

theorem scale_canonical (s : Nat) (p : Parts) (h : canonical p) : canonical (scale s p) := by
  rcases h with h | h <;> simp [canonical, scale, h]

/-- Truncate each part toward zero at a positive divisor; natural division
by zero is total and returns zero. Canonical signed inputs remain canonical. -/
def trunc (d : Nat) (p : Parts) : Parts := (p.1 / d, p.2 / d)

theorem trunc_canonical (d : Nat) (p : Parts) (h : canonical p) : canonical (trunc d p) := by
  rcases h with h | h <;> simp [canonical, trunc, h]

/-- Fixed-grid multiplication and division. The raw products and scaled
numerators are explicit natural intermediates for the word growth proof. -/
def mul (S : Nat) (p q : Parts) : Parts := trunc S (rawMul p q)

def div (S : Nat) (p q : Parts) : Parts :=
  let a := normalize p
  let b := normalize q
  let result := trunc (magnitude b) (scale S a)
  if b.2 = 0 then result else negate result

/-- A rational constant with signed numerator and natural denominator can
be converted to the same grid by truncation. -/
def ofRatio (S : Nat) (p : Parts) (d : Nat) : Parts :=
  trunc d (scale S (normalize p))

theorem mul_canonical (S : Nat) (p q : Parts) : canonical (mul S p q) :=
  trunc_canonical S _ (normalize_canonical _)

theorem div_canonical (S : Nat) (p q : Parts) : canonical (div S p q) := by
  have h := trunc_canonical (magnitude (normalize q)) _
    (scale_canonical S (normalize p) (normalize_canonical p))
  dsimp only [div]
  split
  · exact h
  · rcases h with h | h <;> simp [canonical, negate, h]

theorem ofRatio_canonical (S : Nat) (p : Parts) (d : Nat) : canonical (ofRatio S p d) :=
  trunc_canonical d _ (scale_canonical S _ (normalize_canonical p))

/-- A canonical numerator has magnitude exactly its absolute real value. -/
theorem magnitude_eq_abs (p : Parts) (h : canonical p) :
    (magnitude p : ℝ) = |raw p| := by
  rcases h with h | h
  · simp [magnitude, raw, h]
  · simp [magnitude, raw, h]

theorem normalize_magnitude (p : Parts) : magnitude (normalize p) ≤ magnitude p := by
  unfold magnitude normalize
  omega

theorem rawMul_magnitude (p q : Parts) : magnitude (rawMul p q) ≤ magnitude p * magnitude q := by
  apply (normalize_magnitude (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)).trans
  unfold magnitude
  simp only
  ring_nf
  exact le_rfl

theorem scale_magnitude (s : Nat) (p : Parts) : magnitude (scale s p) = s * magnitude p := by
  simp [scale, magnitude, Nat.mul_add]

theorem trunc_magnitude (d : Nat) (p : Parts) : magnitude (trunc d p) ≤ magnitude p := by
  exact Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)

theorem mul_magnitude (S : Nat) (p q : Parts) : magnitude (mul S p q) ≤ magnitude p * magnitude q :=
  (trunc_magnitude _ _).trans (rawMul_magnitude _ _)

theorem div_magnitude (S : Nat) (p q : Parts) : magnitude (div S p q) ≤ S * magnitude p := by
  have h := (trunc_magnitude (magnitude (normalize q)) (scale S (normalize p))).trans
    (show magnitude (scale S (normalize p)) ≤ S * magnitude p by
      rw [scale_magnitude]
      exact Nat.mul_le_mul_left _ (normalize_magnitude p))
  dsimp only [div]
  split
  · exact h
  · simpa [magnitude, negate, Nat.add_comm] using h

end Engine.FixedGrid
