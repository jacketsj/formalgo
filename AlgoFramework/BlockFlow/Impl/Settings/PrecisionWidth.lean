import BlockFlow.Impl.Settings.RangeWidth
import BlockFlow.Impl.Settings.TrialPrecision

/-!
# Width bounds for the gap, stopping and local precision formulas

The gap and local-error calculations are fixed rational expressions.
The geometric stopping logarithm and the two final integer
logarithms consume only their bounded-width ratio arguments.
-/

namespace BlockFlow.Impl.Settings
open Engine Engine.Library
open Fraction (ofNat)

/-- Gap tolerance numerator and denominator fit a uniform multiple
of the represented geometry, parameter, and range widths. -/
-- Sketch: Add the individual fraction-operation width bounds,
-- retaining the smaller of the distance and gap caps.
theorem gapPlan_width (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (W : ℕ) (hW : 20 ≤ W)
    (hg : g.Fits W) (hp : p.Fits W) (hr : r.Fits W) :
    (gapPlan g p r).value.Fits (64 * W) := by
  have hf (n : ℕ) (h : n ≤ 2 ^ 20) := Fraction.fits_ofNat (NatFits.const n W h hW)
  let U := ofNat g.U
  let mass := ofNat g.mass
  have hU : U.Fits W := Fraction.fits_ofNat hg.U
  have hs : mass.Fits W := Fraction.fits_ofNat hg.mass
  let margin := g.lo / (U + g.hi + (mass + ofNat 1) * U)
  have hm : margin.Fits (9 * W) :=
    (hg.lo.div ((hU.add hg.hi).add ((hs.add (hf 1 (by decide))).mul hU))).mono (by omega)
  let half := margin / ofNat 2
  have hh : half.Fits (10 * W) := (hm.div (hf 2 (by decide))).mono (by omega)
  let radius := margin / (ofNat 2 * p.h)
  have hrad : radius.Fits (11 * W) :=
    (hm.div ((hf 2 (by decide)).mul hp.h)).mono (by omega)
  let LF := g.hi * p.h / half.sq
  have hLF : LF.Fits (22 * W) :=
    ((hg.hi.mul hp.h).div hh.sq).mono (by omega)
  let distance := Fraction.min radius (p.eta / (ofNat 2 + LF + mass))
  have hdist : distance.Fits (28 * W) :=
    (hrad.min (hp.eta.div (((hf 2 (by decide)).add hLF).add hs))).mono (by omega)
  have hY := hr.Y hW
  have hden : (ofNat 2 * (ofNat 1 + r.Y)).Fits (7 * W) :=
    ((hf 2 (by decide)).mul ((hf 1 (by decide)).add hY)).mono (by omega)
  change (Fraction.min (ofNat 1) (distance.sq / (ofNat 2 * (ofNat 1 + r.Y)))).Fits _
  exact ((hf 1 (by decide)).min (hdist.sq.div hden)).mono (by omega)

/-- Magnitudes of the retained stopping count and perturbation tolerances. -/
structure TrialIteration.Fits (a : TrialIteration) (W : ℕ) : Prop where
  halves : a.halves ≤ W
  K : NatFits a.K W
  allowance : a.allowance.Fits W
  error : a.error.Fits W

theorem TrialIteration.Fits.mono {a : TrialIteration} {w W : ℕ}
    (h : a.Fits w) (hw : w ≤ W) : a.Fits W :=
  ⟨h.halves.trans hw, h.K.mono hw, h.allowance.mono hw, h.error.mono hw⟩

/-- Stopping-count preparation has bounded integer and fraction widths.
The halving count itself is linear in the ratio width. -/
-- Sketch: The integer ceiling fits the rate/regularizer ratio.
-- The geometric logarithm fits its own ratio width. Their product
-- gives the iteration count and sizes the allowance denominators.
theorem iterationPlan_width (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (ζ : Fraction) (W : ℕ) (hW : 20 ≤ W)
    (hg : g.Fits W) (hp : p.Fits W) (hr : r.Fits W) (hz : ζ.Fits W) :
    (iterationPlan g p r ζ).value.Fits (32 * W) := by
  have hf (n : ℕ) (h : n ≤ 2 ^ 20) := Fraction.fits_ofNat (NatFits.const n W h hW)
  let batch := (ofNat g.rate / p.mu).ceil
  have hb : NatFits batch (2 * W) :=
    ((Fraction.fits_ofNat hg.rate).div hp.mu).ceil.mono (by omega)
  let ratio := ofNat g.U / (ζ / ofNat 32)
  have hratio : ratio.Fits (3 * W) :=
    ((Fraction.fits_ofNat hg.U).div (hz.div (hf 32 (by decide)))).mono (by omega)
  let halves := ratio.logPlan.value
  have hh : halves ≤ 3 * W := hratio.logPlan
  have hh' : NatFits halves (3 * W) := (NatFits.self halves).mono hh
  let K := batch * halves
  have hK : NatFits K (5 * W) := (hb.mul hh').mono (by omega)
  let a := ζ / (ofNat 64 * ofNat (K + 1))
  have ha : a.Fits (8 * W) :=
    (hz.div ((hf 64 (by decide)).mul
      (Fraction.fits_ofNat (hK.add (NatFits.const 1 W (by decide) hW))))).mono (by omega)
  let Λ := ofNat 4 * r.Y * (ofNat 1 + (ofNat 1 + r.Y) * ofNat g.mass)
  have hY := hr.Y hW
  have hΛ : Λ.Fits (14 * W) :=
    (((hf 4 (by decide)).mul hY).mul
      ((hf 1 (by decide)).add (((hf 1 (by decide)).add hY).mul
        (Fraction.fits_ofNat hg.mass)))).mono (by omega)
  have hε : (a / (ofNat 1 + Λ)).Fits (24 * W) :=
    (ha.div ((hf 1 (by decide)).add hΛ)).mono (by omega)
  change (TrialIteration.mk halves K a (a / (ofNat 1 + Λ))).Fits _
  exact ⟨hh.trans (by omega), hK.mono (by omega), ha.mono (by omega), hε.mono (by omega)⟩

/-- All local and sampling logarithms fit a linear dimension,
while the retained iteration count fits a binary word of that width. -/
structure TrialCounts.Fits (t : TrialCounts) (W : ℕ) : Prop where
  bits : t.bits ≤ W
  up : t.up ≤ W
  down : t.down ≤ W
  bis : t.bis ≤ W
  K : NatFits t.K W
  halves : t.halves ≤ W

theorem TrialCounts.Fits.mono {t : TrialCounts} {w W : ℕ}
    (h : t.Fits w) (hw : w ≤ W) : t.Fits W :=
  ⟨h.bits.trans hw, h.up.trans hw, h.down.trans hw, h.bis.trans hw,
    h.K.mono hw, h.halves.trans hw⟩

/-- Both final ratio logarithms are bounded by the widths of their
exact represented integer fractions. -/
-- Sketch: Multiply the sampling numerator factors; divide by the
-- bounded allowance. Likewise the two endpoint powers and rational
-- root accuracy size the final bisection ratio.
theorem finishTrialPlan_width (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (a : TrialIteration) (W : ℕ) (hW : 20 ≤ W)
    (hg : g.Fits W) (hp : p.Fits W) (hr : r.Fits W) (ha : a.Fits W) :
    (finishTrialPlan g p r a).value.Fits (16 * W) := by
  have hn (n : ℕ) (h : n ≤ 2 ^ 20) := NatFits.const n W h hW
  have hf (n : ℕ) (h : n ≤ 2 ^ 20) := Fraction.fits_ofNat (hn n h)
  let num := 4 * (g.mass + 2) * (g.p + g.q) * (2048 * g.U) ^ 2
  have hnum : NatFits num (9 * W) :=
    ((((hn 4 (by decide)).mul (hg.mass.add (hn 2 (by decide)))).mul
      (hg.p.add hg.q)).mul (((hn 2048 (by decide)).mul hg.U).pow 2)).mono (by omega)
  let ratio := ofNat num / a.allowance
  have hratio : ratio.Fits (10 * W) :=
    ((Fraction.fits_ofNat hnum).div ha.allowance).mono (by omega)
  let range := (ofNat 1 + g.hi * p.h * ofNat r.downPow / ofNat 200) *
    (ofNat r.upPow + ofNat 1 / p.h)
  have hrange : range.Fits (10 * W) :=
    (((hf 1 (by decide)).add
      (((hg.hi.mul hp.h).mul (Fraction.fits_ofNat hr.downPow)).div
        (hf 200 (by decide)))).mul ((Fraction.fits_ofNat hr.upPow).add
          ((hf 1 (by decide)).div hp.h))).mono (by omega)
  let root := Fraction.min a.error (ofNat 1) / (ofNat 1 + r.bound)
  have hroot : root.Fits (4 * W) :=
    ((ha.error.min (hf 1 (by decide))).div ((hf 1 (by decide)).add hr.bound)).mono (by omega)
  have hbis : (range / root).Fits (14 * W) :=
    (hrange.div hroot).mono (by omega)
  change (TrialCounts.mk ratio.logPlan.value r.up r.down (range / root).logPlan.value
    a.K a.halves).Fits _
  exact ⟨hratio.logPlan.trans (by omega), hr.up.trans (by omega), hr.down.trans (by omega),
    hbis.logPlan.trans (by omega), ha.K.mono (by omega), ha.halves.trans (by omega)⟩

end BlockFlow.Impl.Settings
