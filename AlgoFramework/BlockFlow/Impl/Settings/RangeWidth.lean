import BlockFlow.Impl.Settings.ShapeWidth
import BlockFlow.Impl.Settings.TrialRange

/-!
# Width bounds for the prepared geometry and response ranges

The two logarithmic searches are computed before constructing their
powers. Integer-fraction width bounds therefore control the exponents
as well as the represented endpoint powers, uniformly on all shapes.
-/

namespace BlockFlow.Impl.Settings
open Engine Engine.Library
open Fraction (ofNat)

/-- Common word width for all geometry fields and integer caps. -/
structure TrialGeometry.Fits (g : TrialGeometry) (w : ℕ) : Prop where
  N : NatFits g.N w
  p : NatFits g.p w
  q : NatFits g.q w
  U : NatFits g.U w
  mass : NatFits g.mass w
  lo : g.lo.Fits w
  hi : g.hi.Fits w
  rate : NatFits g.rate w
  cutoff : NatFits g.cutoff w

theorem TrialGeometry.Fits.mono {g : TrialGeometry} {w W : ℕ}
    (h : g.Fits w) (hw : w ≤ W) : g.Fits W :=
  ⟨h.N.mono hw, h.p.mono hw, h.q.mono hw, h.U.mono hw, h.mass.mono hw,
    h.lo.mono hw, h.hi.mono hw, h.rate.mono hw, h.cutoff.mono hw⟩

/-- The exact singleton geometry has bounded integer and fraction
widths, including its stopping and rate caps. -/
-- Sketch: Bound all fixed sums and products in the represented block,
-- then multiply the two integral stopping constants.
theorem geometryPlan_width (m count overlap W : ℕ) (p : ParameterData)
    (hW : 20 ≤ W) (hm : NatFits m W) (hc : NatFits count W)
    (ho : NatFits overlap W) (hp : p.Fits W) :
    (geometryPlan m count overlap p).value.Fits (16 * W) := by
  have hn (n : ℕ) (h : n ≤ 2 ^ 20) := NatFits.const n W h hW
  have hf (n : ℕ) (h : n ≤ 2 ^ 20) := Fraction.fits_ofNat (hn n h)
  let mass := 2 * overlap + 1
  have hs : NatFits mass (3 * W) :=
    (((hn 2 (by decide)).mul ho).add (hn 1 (by decide))).mono (by omega)
  let U := dim m count + 1200 * m * p.log + 9 * m * mass + 12 * m
  have hU : NatFits U (7 * W) :=
    ((((dim_width hW hm hc).add (((hn 1200 (by decide)).mul hm).mul hp.log)).add
      (((hn 9 (by decide)).mul hm).mul hs)).add ((hn 12 (by decide)).mul hm)).mono (by omega)
  let den := (p.alpha : Fraction) * p.h
  have hd : den.Fits (2 * W) :=
    ((Fraction.fits_natCast hp.alpha).mul hp.h).mono (by omega)
  have hlo : (ofNat 1 / den).Fits (3 * W) :=
    ((hf 1 (by decide)).div hd).mono (by omega)
  have hhi : (ofNat (m + 1) / den).Fits (4 * W) :=
    ((Fraction.fits_ofNat (hm.add (hn 1 (by decide)))).div hd).mono (by omega)
  have hRate : NatFits (200 * (800 + 300 * mass) * U) (13 * W) :=
    (((hn 200 (by decide)).mul ((hn 800 (by decide)).add
      ((hn 300 (by decide)).mul hs))).mul hU).mono (by omega)
  have hCut : NatFits (260 * U) (8 * W) :=
    ((hn 260 (by decide)).mul hU).mono (by omega)
  have hN := (hn 3 (by decide)).mul hm
  have hP := hc.add hm
  exact ⟨hN.mono (by omega), hP.mono (by omega), hN.mono (by omega), hU.mono (by omega),
    hs.mono (by omega), hlo.mono (by omega), hhi.mono (by omega), hRate.mono (by omega),
    hCut.mono (by omega)⟩

/-- The two logarithmic counts are themselves at most the width;
the retained powers and rational bound fit the same width. -/
structure TrialRange.Fits (r : TrialRange) (w : ℕ) : Prop where
  up : r.up ≤ w
  down : r.down ≤ w
  upPow : NatFits r.upPow w
  downPow : NatFits r.downPow w
  bound : r.bound.Fits w

theorem TrialRange.Fits.mono {r : TrialRange} {w W : ℕ}
    (h : r.Fits w) (hw : w ≤ W) : r.Fits W :=
  ⟨h.up.trans hw, h.down.trans hw, h.upPow.mono hw, h.downPow.mono hw, h.bound.mono hw⟩

/-- The actual range planner's logarithms and powers obey a common
linear-width envelope. No accuracy or positivity premise is required. -/
-- Sketch: Bound the first logarithm by its argument width. Its value
-- sizes one endpoint power and participates in the second ratio,
-- whose numerator/denominator width controls the downward cap.
theorem rangePlan_width (g : TrialGeometry) (p : ParameterData) (W : ℕ)
    (hW : 20 ≤ W) (hg : g.Fits W) (hp : p.Fits W) :
    (rangePlan g p).value.Fits (20 * W) := by
  have hn (n : ℕ) (h : n ≤ 2 ^ 20) := NatFits.const n W h hW
  have hf (n : ℕ) (h : n ≤ 2 ^ 20) := Fraction.fits_ofNat (hn n h)
  let j := Nat.clog 2 (1 + g.cutoff)
  let up := j + 5
  have hj : j ≤ 2 * W := (((hn 1 (by decide)).add hg.cutoff).mono
    (show max W W + 1 ≤ 2 * W by omega)).clog_le
  have hu : up ≤ 3 * W := by unfold up; omega
  have hup : (ofNat up).Fits (3 * W) := Fraction.fits_ofNat ((NatFits.self up).mono hu)
  let ratio := (ofNat g.U + g.hi + ofNat g.rate * ofNat up) / g.lo
  have hratio : ratio.Fits (9 * W) :=
    ((((Fraction.fits_ofNat hg.U).add hg.hi).add
      ((Fraction.fits_ofNat hg.rate).mul hup)).div hg.lo).mono (by omega)
  let down := (ratio.logPlan).value
  have hd : down ≤ 9 * W := hratio.logPlan
  have hUpPow : NatFits (2 ^ up) (3 * W) := Nat.pow_le_pow_right (by decide) hu
  have hDownPow : NatFits (2 ^ (2 * down)) (18 * W) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hC : (ofNat (7 * (g.N + g.p + g.cutoff))).Fits (4 * W) := Fraction.fits_ofNat
    (((hn 7 (by decide)).mul ((hg.N.add hg.p).add hg.cutoff)).mono (by omega))
  have hInv : (ofNat 1 / p.h).Fits (2 * W) :=
    ((hf 1 (by decide)).div hp.h).mono (by omega)
  have hB : (Fraction.max (ofNat g.cutoff)
      (Fraction.max (ofNat (7 * (g.N + g.p + g.cutoff)))
        (Fraction.max (ofNat 1 / p.h) (ofNat (2 ^ up))))).Fits (20 * W) :=
    ((Fraction.fits_ofNat hg.cutoff).max
      (hC.max (hInv.max (Fraction.fits_ofNat hUpPow)))).mono (by omega)
  unfold rangePlan
  simp only [Charged.thenDo_value, Charged.pay_value, ceilLogPlan_value,
    BlockFlow.MaxFlow.Input.powerTwoPlan_value]
  exact ⟨hu.trans (by omega), hd.trans (by omega), hUpPow.mono (by omega),
    hDownPow.mono (by omega), hB⟩

/-- Computing the doubled response bound adds a constant multiple
of the common range width. -/
theorem TrialRange.Fits.Y {r : TrialRange} {W : ℕ} (hW : 20 ≤ W) (hr : r.Fits W) :
    r.Y.Fits (4 * W) := by
  unfold TrialRange.Y
  have h1 := Fraction.fits_ofNat (NatFits.const 1 W (by decide) hW)
  have h2 := Fraction.fits_ofNat (NatFits.const 2 W (by decide) hW)
  exact (h2.mul (h1.add hr.bound)).mono (by omega)

end BlockFlow.Impl.Settings
