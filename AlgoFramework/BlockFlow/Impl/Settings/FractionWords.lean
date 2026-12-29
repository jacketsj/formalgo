import BlockFlow.Impl.Settings.FractionWidth
import Engine.FixedGridRatioPlan
import Engine.WordMetric

/-! Representation bridge from the public exact fractions to the
generic natural word scalar operations. Packing copies the two fields,
with no real arithmetic or rational normalization. The validity proof
is recovered only when decoding a positive denominator. -/

namespace BlockFlow.Impl.Settings.Fraction
open Engine

def words (a : Fraction) : NatFraction.Parts := (a.num, a.den)

def ofWords (p : NatFraction.Parts) : Fraction :=
  if h : 0 < p.2 then ⟨p.1, p.2, h⟩ else ofNat 0

theorem words_valid (a : Fraction) : NatFraction.valid a.words := a.den_pos

@[simp] theorem ofWords_words (a : Fraction) : ofWords a.words = a := by
  simp [ofWords, words, a.den_pos]

theorem words_ofWords (p : NatFraction.Parts) (hp : NatFraction.valid p) :
    (ofWords p).words = p := by
  simp [ofWords, words, show 0 < p.2 from hp]

@[simp] theorem model_words (a : Fraction) : NatFraction.model a.words = a.model := rfl

@[simp] theorem words_ofNat (n : Nat) : (ofNat n).words = NatFraction.ofNat n := rfl

@[simp] theorem words_add (a b : Fraction) :
    (a + b).words = NatFraction.add a.words b.words := rfl

@[simp] theorem words_mul (a b : Fraction) :
    (a * b).words = NatFraction.mul a.words b.words := rfl

@[simp] theorem words_div (a b : Fraction) :
    (a / b).words = NatFraction.div a.words b.words := by
  change (div a b).words = _
  by_cases h : b.num = 0 <;> simp [div, NatFraction.div, words, h, ofNat, NatFraction.ofNat]

theorem words_le (a b : Fraction) :
    le a b = true ↔ NatFraction.le a.words b.words := by
  simp [le, NatFraction.le, words]

@[simp] theorem words_min (a b : Fraction) :
    (min a b).words = NatFraction.min a.words b.words := by
  by_cases h : le a b = true
  · simp [min, NatFraction.min, h, (words_le a b).mp h]
  · have hn : ¬ NatFraction.le a.words b.words := fun h' => h ((words_le a b).mpr h')
    simp [min, NatFraction.min, h, hn]

@[simp] theorem words_max (a b : Fraction) :
    (max a b).words = NatFraction.max a.words b.words := by
  by_cases h : le a b = true
  · simp [max, NatFraction.max, h, (words_le a b).mp h]
  · have hn : ¬ NatFraction.le a.words b.words := fun h' => h ((words_le a b).mpr h')
    simp [max, NatFraction.max, h, hn]

theorem words_fits {a : Fraction} {w : Nat} (ha : a.Fits w) :
    WordMetric.Fits (2 ^ w) a.words :=
  WordMetric.prod (WordMetric.nat ha.num) (WordMetric.nat ha.den)

@[simp] theorem scaleCeil_words (S : Nat) (a : Fraction) :
    NatFraction.scaleCeil S a.words = FixedGrid.ceilReal S a.model := by
  rw [FixedGrid.scaleCeil_eq_ceilReal, model_words]

@[simp] theorem ceil_words (a : Fraction) : NatFraction.scaleCeil 1 a.words = a.ceil := by
  simp [NatFraction.scaleCeil, words, ceil]

/-- Positive public ratios can be truncated using the same signed-ratio
conversion used for the sparse matrix coefficients. -/
theorem ofRatio_words (S : Nat) (a : Fraction) :
    FixedGrid.ofRatio S (a.num, 0) a.den = FixedGrid.truncateReal S a.model := by
  rw [FixedGrid.ofRatio_eq_truncateReal]
  simp [FixedGrid.raw, model]

theorem scaleCeil_work_le {S s : Nat} {a : Fraction} {w : Nat}
    (hs : NatFits S s) (ha : a.Fits w) :
    NatFraction.ceilWork (S, a.words) ≤ 4 * (s + w + 1) + 7 := by
  have h := NatFraction.scaleCeil_work_le_bits (x := (S, a.words)) hs ha.num ha.den
  rw [max_eq_left (by omega : w ≤ s + w)] at h
  exact h

end BlockFlow.Impl.Settings.Fraction
