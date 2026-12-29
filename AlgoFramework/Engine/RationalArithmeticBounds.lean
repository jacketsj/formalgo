import Engine.RationalArithmetic
import Engine.WordMetric

/-! Bit-width and metering bounds for the exact rational arithmetic
plans. Cross products may use the sum of both incoming bit widths;
canonical reduction cannot increase the numerator or denominator.
Long arithmetic sequences must establish a fresh bound on the
canonical intermediate values, independently of these local bounds. -/

namespace Engine.RationalWords
open Engine.FixedGrid
open Engine.SignedRatio (Fits)

private theorem product_le_pow {a b w v : Nat} (ha : a ≤ 2 ^ w) (hb : b ≤ 2 ^ v) :
    a*b ≤ 2^(w+v) := by rw [Nat.pow_add]; exact Nat.mul_le_mul ha hb

theorem addRaw_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (addRaw x) (w+v+1) := by
  have h₁ : x.2.2 * magnitude x.1.1 ≤ 2^(w+v) := by
    rw [Nat.add_comm]; exact product_le_pow hb.den ha.num
  have h₂ := product_le_pow ha.den hb.num
  have hd := product_le_pow ha.den hb.den
  refine ⟨?_, ?_⟩
  · apply (add_magnitude _ _).trans
    rw [scale_magnitude, scale_magnitude, Nat.pow_succ]
    omega
  · exact hd.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem subRaw_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (subRaw x) (w+v+1) := ha.sub hb

theorem mulRaw_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (mulRaw x) (w+v) := ha.mul hb

theorem divRaw_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (divRaw x) (w+v) := by
  have h₁ : x.2.2 * magnitude x.1.1 ≤ 2^(w+v) := by
    rw [Nat.add_comm]; exact product_le_pow hb.den ha.num
  have h₂ := product_le_pow ha.den ((normalize_magnitude x.2.1).trans hb.num)
  refine ⟨?_, h₂⟩
  unfold divRaw
  dsimp only
  split
  · simpa only [scale_magnitude] using h₁
  · simpa only [magnitude, negate, Nat.add_comm, scale, Nat.mul_add] using h₁

theorem absRaw_fits {x : Words} {w : Nat} (h : Fits x w) : Fits (absRaw x) w :=
  ⟨by simpa [absRaw, magnitude] using (normalize_magnitude x.1).trans h.num, h.den⟩

theorem add_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (add x) (w+v+1) := reduce_fits (addRaw_fits ha hb)
theorem sub_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (sub x) (w+v+1) := reduce_fits (subRaw_fits ha hb)
theorem mul_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (mul x) (w+v) := reduce_fits (mulRaw_fits ha hb)
theorem div_fits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    Fits (div x) (w+v) := reduce_fits (divRaw_fits ha hb)
theorem abs_fits {x : Words} {w : Nat} (h : Fits x w) : Fits (abs x) w :=
  reduce_fits (absRaw_fits h)

/-- Computable bit hint used only in the metering function. The executable
arithmetic receives the actual numerator and denominator. -/
def bits (x : Words) : Nat := (max (magnitude x.1) x.2).log2 + 1

theorem bits_fits (x : Words) : Fits x (bits x) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max (magnitude x.1) x.2)
  rw [← Nat.log2_eq_log_two] at h
  exact ⟨((le_max_left _ _).trans_lt h).le, ((le_max_right _ _).trans_lt h).le⟩

theorem bits_le {x : Words} {w : Nat} (h : Fits x w) : bits x ≤ w+1 := by
  have hl := Nat.log_mono_right (b := 2) (max_le h.num h.den)
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at hl
  unfold bits
  omega

def binaryWork (x : BinInput) : Nat := 12 * (bits x.1 + bits x.2 + 1) + 24

def unaryWork (x : Words) : Nat := 12 * bits x + 24

theorem binaryWork_le_bits {x : BinInput} {w v : Nat} (ha : Fits x.1 w) (hb : Fits x.2 v) :
    binaryWork x ≤ 12*(w+v+3)+24 := by
  have h₁ := bits_le ha; have h₂ := bits_le hb
  unfold binaryWork; omega

theorem unaryWork_le_bits {x : Words} {w : Nat} (h : Fits x w) :
    unaryWork x ≤ 12*(w+1)+24 := by
  have h₁ := bits_le h; unfold unaryWork; omega

open Formalgo.Lib.IR

/-- The actual natural code contains three words. The input metric
accounts for both sign halves and the denominator, and also the code
length. Combined with `Engine.WordMetric.wordSize_le`, this supplies
an affine word-width bound for the checked target. -/
theorem wordMetric_le {x : Words} {w : Nat} (h : Fits x w) : inputMetric x ≤ 2^(w+2) := by
  have hw : 2 ^ w ≤ 2^(w+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ := part_le_magnitude x.1
  apply WordMetric.metric_le (WordMetric.prod (WordMetric.prod
    (WordMetric.nat ((h₁.1.trans h.num).trans hw))
    (WordMetric.nat ((h₁.2.trans h.num).trans hw))) (WordMetric.nat (h.den.trans hw)))
  change 3 ≤ 2^(w+2)
  rw [Nat.pow_add]
  have := Nat.pow_pos (by decide : 0<2) (n := w)
  omega

theorem binaryMetric_le {x : BinInput} {w : Nat} (ha : Fits x.1 w) (hb : Fits x.2 w) :
    inputMetric x ≤ 2^(w+3) := by
  have ha' := WordMetric.fits_metric x.1
  have hb' := WordMetric.fits_metric x.2
  have hw : 2^(w+2) ≤ 2^(w+3) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le (WordMetric.prod
    (fun e he => (ha' e he).trans ((wordMetric_le ha).trans hw))
    (fun e he => (hb' e he).trans ((wordMetric_le hb).trans hw)))
  change 6 ≤ 2^(w+3)
  rw [Nat.pow_add]
  have := Nat.pow_pos (by decide : 0<2) (n := w)
  omega

end Engine.RationalWords
