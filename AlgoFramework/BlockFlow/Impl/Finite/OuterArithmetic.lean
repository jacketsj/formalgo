import Engine.FixedGridError
import BlockFlow.Impl.Settings.Fraction
import Engine.GridBracketRobust

/-!
# Exact rational arithmetic for the outer finite IPM update

The outer primal point has natural numerators on a public grid S.
The accepted solver supplies signed r,v numerators on its own grid N.
The step and conditioning parameters are represented rational pairs.
Compute each primal and cut/load price update by one final
integer quotient, without an accumulating rational denominator.
-/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.GridBracket BlockFlow.Impl.Settings

/-- Exact signed numerator of the primal multiplicative factor
`1 + h*r`, with denominator `h.den*N`. -/
def factorNum (N : ℕ) (h : Fraction) (r : Parts) : Parts :=
  add (h.den*N,0) (scale h.num r)

/-- The represented factor has the exact intended real value. -/
-- Sketch: Interpret the signed addition and scaling, then clear
-- the two positive denominators.
theorem factorNum_raw (N : ℕ) (hN : 0 < N) (h : Fraction) (r : Parts) :
    raw (factorNum N h r) = (h.den:ℝ)*N*(1+h.model*value N r) := by
  unfold factorNum
  rw [raw_add,raw_scale]
  simp only [raw, Nat.cast_mul, Nat.cast_zero, sub_zero]
  unfold Fraction.model value
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : (h.den:ℝ) ≠ 0 := by exact_mod_cast h.den_pos.ne'
  field_simp
  rfl

/-- The exact positive-factor test is the encoded numerator test. -/
-- Sketch: Canonical signed numerators represent positivity by
-- a positive first part and zero second part.
theorem factorNum_positive (N : ℕ) (hN : 0 < N) (h : Fraction) (r : Parts) :
    ((factorNum N h r).2 = 0 ∧ 0 < (factorNum N h r).1) ↔
      0 < 1+h.model*value N r := by
  let p := factorNum N h r
  have hc : canonical p := normalize_canonical _
  have he := factorNum_raw N hN h r
  have hden : 0 < (h.den:ℝ)*N := by
    exact mul_pos (by exact_mod_cast h.den_pos) (by exact_mod_cast hN)
  have hraw : 0 < raw p ↔ 0 < 1+h.model*value N r := by
    rw [show raw p = _ from he]
    exact mul_pos_iff_of_pos_left hden
  rw [← hraw]
  rcases hc with hc | hc
  · simp [p, raw, hc]
  · change (p.2=0 ∧ 0<p.1) ↔ 0<raw p
    simp [raw,hc]

/-- Natural numerator of the downward-rounded primal coordinate.
The off-domain branch agrees with the original moved point's
positive-factor fallback. -/
def primalIndex (N : ℕ) (h : Fraction) (x : ℕ) (r : Parts) : ℕ :=
  let f := factorNum N h r
  if f.2 = 0 ∧ 0 < f.1 then x*f.1/(h.den*N) else x

/-- The finite update is downward, and loses less than one outer
grid unit relative to the exact update of the represented inputs. -/
-- Sketch: On the positive-factor branch interpret the single
-- natural quotient using its remainder. The fallback is exact.
theorem primalIndex_bounds (S N : ℕ) (hS : 0 < S) (hN : 0 < N)
    (h : Fraction) (x : ℕ) (r : Parts) :
    let moved := point S x * (if 0 < 1+h.model*value N r then 1+h.model*value N r else 1)
    point S (primalIndex N h x r) ≤ moved ∧
      moved-point S (primalIndex N h x r) < 1/(S:ℝ) := by
  let f := factorNum N h r
  have hp := factorNum_positive N hN h r
  have hden : 0 < h.den*N := Nat.mul_pos h.den_pos hN
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  intro moved
  by_cases hpos : f.2=0 ∧ 0<f.1
  · have hv : primalIndex N h x r = x*f.1/(h.den*N) := by
      simp only [primalIndex, ← show f = factorNum N h r from rfl, if_pos hpos]
    rw [hv]
    have he : (f.1:ℝ) = (h.den:ℝ)*N*(1+h.model*value N r) := by
      have hraw := factorNum_raw N hN h r
      change raw f = _ at hraw
      have hzero : f.2=0 := hpos.1
      simpa [raw,hzero] using hraw
    have hm : moved = ((x*f.1:ℕ):ℝ)/(h.den*N:ℕ)/S := by
      unfold moved
      rw [if_pos (hp.mp hpos), point, Nat.cast_mul, Nat.cast_mul, he]
      have hd : (h.den:ℝ) ≠ 0 := by exact_mod_cast h.den_pos.ne'
      field_simp
    rw [hm]
    change (↑(x*f.1/(h.den*N):ℕ):ℝ)/S ≤ _ ∧
      _-(↑(x*f.1/(h.den*N):ℕ):ℝ)/S < 1/(S:ℝ)
    have hrem := natDiv_remainder (x*f.1) (h.den*N) hden
    have hlt : (↑((x*f.1)%(h.den*N)):ℝ)/(h.den*N:ℕ) < 1 := by
      apply (div_lt_one (by exact_mod_cast hden)).mpr
      exact_mod_cast Nat.mod_lt _ hden
    have he' : ((x*f.1:ℕ):ℝ)/(h.den*N:ℕ)/S -
        (↑(x*f.1/(h.den*N):ℕ):ℝ)/S =
        ((↑((x*f.1)%(h.den*N)):ℝ)/(h.den*N:ℕ))/S := by
      rw [← sub_div,hrem]
    constructor
    · have hnonneg : 0 ≤ ((↑((x*f.1)%(h.den*N)):ℝ)/(h.den*N:ℕ))/S := by positivity
      linarith
    · rw [he']
      exact div_lt_div_of_pos_right hlt hs
  · have hv : primalIndex N h x r = x := by
      simp only [primalIndex, ← show f = factorNum N h r from rfl, if_neg hpos]
    rw [hv]
    have hno : ¬0<1+h.model*value N r := fun h => hpos (hp.mpr h)
    unfold moved
    rw [if_neg hno, mul_one]
    refine ⟨le_rfl,?_⟩
    simp
    exact hS

/-- Compute one scaled price increment `α h v / W` on the outer
grid, where W is an exact sum of primal grid numerators. The
division is total, so an empty cut emits zero. -/
def priceIndex (S N : ℕ) (ah : Fraction) (v : Parts) (w : ℕ) : Parts :=
  ofRatio S (scale (ah.num*S) v) (ah.den*N*w)

/-- Each increment is represented by a canonical signed integer. -/
-- Sketch: The final ratio truncation normalizes the sign.
theorem priceIndex_canonical (S N : ℕ) (ah : Fraction) (v : Parts) (w : ℕ) :
    canonical (priceIndex S N ah v w) := ofRatio_canonical ..

/-- Interpret the single signed quotient relative to the exact
price increment at the represented boundary weight. -/
-- Sketch: Convert the exact ratio by the fixed-grid truncation
-- error lemma, clearing the public grid denominators.
theorem priceIndex_error (S N : ℕ) (hS : 0 < S) (hN : 0 < N)
    (ah : Fraction) (v : Parts) (w : ℕ) :
    |value S (priceIndex S N ah v w) - ah.model*value N v/point S w| < 1/(S:ℝ) := by
  have hs : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : (ah.den:ℝ) ≠ 0 := by exact_mod_cast ah.den_pos.ne'
  have herror := ofRatio_error S hS (scale (ah.num*S) v) (ah.den*N*w)
  unfold priceIndex
  rw [raw_scale, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at herror
  have he : ((ah.num:ℝ)*S*raw v)/((ah.den:ℝ)*N*w) =
      ah.model*value N v/point S w := by
    unfold Fraction.model value point
    by_cases hw : w=0
    · simp [hw]
    · have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
      field_simp
  rw [he] at herror
  exact herror

end BlockFlow.Impl.Finite.Outer
