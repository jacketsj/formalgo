import BlockFlow.Impl.Finite.OuterExitWords
import BlockFlow.Impl.Finite.OuterPointGuard
import BlockFlow.Impl.Settings.FractionWidth

/-! Physical exit quotient widths on arbitrary represented point
words. The exact integer division cannot increase absolute
numerator magnitude, including negative directed floors. The
unreduced rational stage scale enters only through its two
explicit integer fields. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine Engine.FixedGrid Engine.Library BlockFlow.Impl.Settings

variable {W : ℕ}

-- Sketch: Directed Euclidean integer division has absolute
-- magnitude no larger than its original dividend.
theorem blendWord_width (μ : ℕ) (U : ℤ) (f s : ℕ)
    (hμ : NatFits μ W) (hU : NatFits U.natAbs W) (hf : NatFits f W) :
    NatFits (blendWord μ U f s).natAbs (3*W) := by
  have h := Int.natAbs_ediv_le_natAbs ((μ:ℤ)*U*(f:ℤ)) ((f+s:ℕ):ℤ)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact (((hμ.mul hU).mul hf).mono (by omega : (W+W)+W≤3*W)).of_le h

-- Sketch: The signed part difference has absolute magnitude
-- bounded by the sum of its two stored nonnegative parts.
theorem signedNum_width (p : Parts) (hp : NatFits (magnitude p) W) :
    NatFits (signedNum p).natAbs W := by
  apply hp.of_le
  unfold signedNum magnitude
  omega

-- Sketch: The two old signed price numerators are subtracted
-- once, then multiplied by the public denominator and stage
-- denominator. Integer division cannot increase their magnitude.
theorem priceWord_width (μ S : ℕ) (tau : Fraction) (y root : Parts)
    (hμ : NatFits μ W) (hτ : tau.Fits W)
    (hy : NatFits (magnitude y) W) (hr : NatFits (magnitude root) W) :
    NatFits (priceWord μ S tau y root).natAbs (3*W+1) := by
  have hh : NatFits (signedNum y-signedNum root).natAbs (W+1) := by
    have h := Int.natAbs_add_le (signedNum y) (-signedNum root)
    rw [←sub_eq_add_neg,Int.natAbs_neg] at h
    exact (((signedNum_width y hy).add (signedNum_width root hr)).mono (by simp)).of_le h
  have h := Int.natAbs_ediv_le_natAbs ((μ:ℤ)*(tau.den:ℤ)*(signedNum y-signedNum root)) ((S*tau.num:ℕ):ℤ)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact (((hμ.mul hτ.den).mul hh).mono (by omega : W+W+(W+1)≤3*W+1)).of_le h

/-- Both actual exit numerator arrays fit an explicit uniform
width whenever the stored point, capacities and stage scale do.
The bound is independent of a successful outward test. -/
-- Sketch: Each actual quotient reads exactly one numerator
-- and two old signed price words, with the represented common
-- width assumption discharged at those indices.
theorem exitWords_width {n m J : ℕ} (p : PointData n m J) (μ S : ℕ) (tau : Fraction)
    (root : Fin n) (U : Vector ℤ m) (hp : p.WordFits W) (hμ : NatFits μ W)
    (hU : ∀ e : Fin m,NatFits U[e.val].natAbs W) (hτ : tau.Fits W) :
    (∀ e : Fin m,NatFits (exitWordsPlan p μ S tau root U).value.blend[e.val].natAbs (3*W)) ∧
    (∀ v : Fin n,NatFits (exitWordsPlan p μ S tau root U).value.price[v.val].natAbs (3*W+1)) := by
  constructor
  · intro e
    simp only [exitWordsPlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    change NatFits (blendWord μ U[e.val] p.flow[e.val] p.slack[e.val]).natAbs (3*W)
    exact blendWord_width μ U[e.val] _ _ hμ (hU e) (hp.1 (.inl e))
  · intro v
    simp only [exitWordsPlan,Charged.thenDo_value,Charged.pay_value,tabulatePlan_value,Vector.getElem_ofFn]
    change NatFits (priceWord μ S tau p.yBal[v.val] p.yBal[root.val]).natAbs (3*W+1)
    exact priceWord_width μ S tau _ _ hμ hτ (hp.2 (.inl v)) (hp.2 (.inl root))

end BlockFlow.Impl.Finite.Outer
