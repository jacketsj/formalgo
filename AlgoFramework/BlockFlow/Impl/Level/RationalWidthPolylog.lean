import BlockFlow.Impl.Level.RationalConcreteEnvelope
import BlockFlow.Impl.Services.Polylog

/-!
# Polynomial growth of public rational width

The capacity and parameter bit envelopes, D26 iteration counts,
per-row overlap and rounded-replay history length have polynomial
bounds in the public logarithmic size.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair
open BlockFlow.Impl.Hierarchy

private abbrev PNat (f : ℕ → ℕ) := Polylog f

private theorem kpoly (k : ℕ) : PNat (fun _ => k) := PolynomialIn.const logCount k
private theorem hpoly : PNat logCount := PolynomialIn.identity _

-- Sketch: Apply the checked logarithmic bound for residual calls.
theorem fairCalls_polylog (r : ℕ) : PNat (fun B => fairCallsBound B r) :=
  (((kpoly 4).mul (((kpoly 160).add ((kpoly 16).mul hpoly)).add
    (kpoly (6*Nat.clog 2 (r+8))))).add (kpoly 1)).mono (fun B => fairCallsBound_polylog B r)

-- Sketch: Apply the already proved degree-31 quality bound.
theorem auxQuality_polylog (r : ℕ) : PNat (fun B => auxQualityBound B r) :=
  ((kpoly ((11*364*256*3234816*360*36*14976*829440^12)*(r+8)^12)).mul
    (hpoly.pow 31)).mono (fun B => auxQualityBound_polylog B r)

-- Sketch: The inverse tolerance contains the squared game count.
theorem invEps_polylog (r : ℕ) : PNat (fun B => invEpsBound B r) :=
  (kpoly 18).mul ((rounds_polylog r).pow 2)

-- Sketch: The residual count takes the squared product of
-- logarithmically bounded input factors.
theorem residualMWU_polylog (r : ℕ) : PNat (fun B => residualMWUBound B r) := by
  unfold residualMWUBound invFairAccuracyBound
  exact ((kpoly 8).mul hpoly).mul (((kpoly 36).mul
    ((((kpoly 24).mul (fairCalls_polylog r)).mul (auxQuality_polylog r)).mul
      (invEps_polylog r))).pow 2)

-- Sketch: The correction count uses the squared quality bound.
theorem correctionMWU_polylog (r : ℕ) : PNat (fun B => correctionMWUBound B r) :=
  ((kpoly 8).mul hpoly).mul (((kpoly 72).mul (auxQuality_polylog r)).pow 2)

-- Sketch: Depth multiplies the round bound by logCount.
theorem depth_polylog (r : ℕ) : PNat (fun B => depthBound B r) :=
  ((kpoly 36).mul (rounds_polylog r)).mul hpoly

-- Sketch: The singleton layer plus three times logCount.
theorem levelCount_polylog : PNat levelCountBound :=
  (kpoly 1).add ((kpoly 3).mul hpoly)

-- Sketch: The grid exponent uses the round bound and logCount.
theorem gridWidthPolynomial_polylog (r : ℕ) :
    PNat (fun B => gridWidthPolynomial B r) :=
  ((kpoly 6).add ((kpoly 3).mul ((rounds_polylog r).add (kpoly 1)))).add
    ((kpoly (r+5)).mul hpoly)

-- Sketch: The constant width bound sums public count envelopes.
theorem publicConstantBits_polylog (r : ℕ) :
    PNat (fun B => publicConstantBits B r) :=
  (kpoly 10000000).mul ((((rounds_polylog r).add (depth_polylog r)).add
    levelCount_polylog).add (kpoly 13))

-- Sketch: Add the input bit parameter and checked public counts.
theorem beforeFairBits_polylog (r : ℕ) {q : ℕ → ℕ} (hq : PNat q) :
    PNat (fun B => beforeFairBits B r (q B)) :=
  ((((((hq.add (publicConstantBits_polylog r)).add (gridWidthPolynomial_polylog r)).add
    (rounds_polylog r)).add (residualMWU_polylog r)).add (correctionMWU_polylog r)).add hpoly).add
    (kpoly 4)

-- Sketch: Multiply by the fixed factor twenty.
theorem fairInputBits_polylog (r : ℕ) {q : ℕ → ℕ} (hq : PNat q) :
    PNat (fun B => fairInputBits B r (q B)) :=
  (kpoly 20).mul (beforeFairBits_polylog r hq)

-- Sketch: The fair magnitude exponent is a squared input
-- bit bound times the number of outer calls.
theorem fairMassBits_polylog (r : ℕ) {w : ℕ → ℕ} (hw : PNat w) :
    PNat (fun B => Trace.fairMassBits (w B) (publicCounts B r)) :=
  ((kpoly 128).mul ((hw.add (kpoly 1)).pow 2)).mul
    ((fairCalls_polylog r).add (kpoly 1))

-- Sketch: The incidence scan adds logarithmic dimension to width.
private theorem errBits_polylog {l w : ℕ → ℕ} (hl : PNat l) (hw : PNat w) :
    PNat (fun B => Trace.errBits (l B) (w B)) :=
  (hl.add (hw.add (kpoly 1))).add (kpoly 1)

-- Sketch: MWU growth is affine in its input bit bounds.
private theorem growth_polylog {d l w v : ℕ → ℕ}
    (hd : PNat d) (hl : PNat l) (hw : PNat w) (hv : PNat v) :
    PNat (fun B => Trace.growth (d B) (l B) (w B) (v B)) :=
  (((hd.add (hl.add hw)).add (kpoly 1)).add ((kpoly 2).mul hv)).add (kpoly 2)

-- Sketch: The potential multiplies overlap by coefficient width.
private theorem responseBits_polylog {d l w v r k : ℕ → ℕ}
    (hd : PNat d) (hl : PNat l) (hw : PNat w) (hv : PNat v)
    (hr : PNat r) (hk : PNat k) :
    PNat (fun B => Trace.responseBits (d B) (l B) (w B) (v B) (r B) (k B)) :=
  ((((hr.add (kpoly 1)).mul ((((hk.add hk).add (kpoly 1)).add hv).add (kpoly 1))).add
    hd).add (hl.add (errBits_polylog hl hw))).add (kpoly 1)

-- Sketch: Debit bit-growth once per bounded response count.
private theorem weightBits_polylog {d l w v r k K : ℕ → ℕ}
    (hd : PNat d) (hl : PNat l) (hw : PNat w) (hv : PNat v)
    (hr : PNat r) (hk : PNat k) (hK : PNat K) :
    PNat (fun B => Trace.weightBits (d B) (l B) (w B) (v B) (r B) (k B) (K B)) :=
  responseBits_polylog hd hl hw hv hr
    (hk.add (hK.mul (growth_polylog hd hl (errBits_polylog hl hw) hv)))

-- Sketch: The inverse cap and rate widths are affine in inputs.
private theorem paramBits_polylog {d l w v : ℕ → ℕ}
    (hd : PNat d) (hl : PNat l) (hw : PNat w) (hv : PNat v) :
    PNat (fun B => Trace.paramBits (d B) (l B) (w B) (v B)) :=
  ((((hd.add (kpoly 1)).add (hl.add (hw.add (kpoly 1)))).add (kpoly 4)).add
    (hv.add (kpoly 6)))

-- Sketch: Combine bounded rate preparation and weight updates.
private theorem routeBits_polylog {d l w v r K : ℕ → ℕ}
    (hd : PNat d) (hl : PNat l) (hw : PNat w) (hv : PNat v)
    (hr : PNat r) (hK : PNat K) :
    PNat (fun B => Trace.routeBits (d B) (l B) (w B) (v B) (r B) (K B)) :=
  (paramBits_polylog hd hl hw hv).add
    (weightBits_polylog hd hl hw (paramBits_polylog hd hl hw hv) hr (kpoly 1) hK)

-- Sketch: The two routing budgets share the fair magnitude
-- bound and the fixed per-level overlap count.
theorem publicFairBits_polylog (r : ℕ) {q : ℕ → ℕ} (hq : PNat q) :
    PNat (fun B => publicFairBits B r (q B)) := by
  unfold publicFairBits Trace.fairBits
  let hI := fairInputBits_polylog r hq
  let hM := fairMassBits_polylog r hI
  let hR := levelCount_polylog.add (kpoly 2)
  exact (((kpoly 4).mul hM).add (kpoly 6)).add
    (routeBits_polylog hM hI hM hM hR (residualMWU_polylog r)) |>.add
    (routeBits_polylog hM hI hM hM hR (correctionMWU_polylog r))

-- Sketch: Averaging factors contribute count-times-bit-width
-- terms to the common output denominator envelope.
theorem publicFairOutputBits_polylog (r : ℕ) {q : ℕ → ℕ} (hq : PNat q) :
    PNat (fun B => publicFairOutputBits B r (q B)) := by
  unfold publicFairOutputBits
  let h := fairInputBits_polylog r hq
  exact ((((h.add (((kpoly 1).add h).mul (fairCalls_polylog r))).add
    (h.add (kpoly 5))).add (((kpoly 1).add h).mul h)).add
    (((kpoly 4).mul h).add (kpoly 26)))

-- Sketch: The whole width multiplies the combined node envelope
-- by the polynomial maximum history count.
theorem hierarchyWidth_polylog (r : ℕ) {q : ℕ → ℕ} (hq : PNat q) :
    PNat (fun B => hierarchyWidthPolynomial B r (q B)) := by
  unfold hierarchyWidthPolynomial publicNodeBits
  exact ((kpoly 4000000).mul ((((fairInputBits_polylog r hq).add
    (publicFairBits_polylog r hq)).add (publicFairOutputBits_polylog r hq)).add
    (fairMassBits_polylog r (fairInputBits_polylog r hq)))).mul
    ((rounds_polylog r).add (kpoly 1))

end BlockFlow.Impl.Services
