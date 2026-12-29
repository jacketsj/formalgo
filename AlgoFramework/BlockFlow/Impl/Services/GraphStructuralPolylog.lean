import BlockFlow.Impl.Services.EagerHierarchy

/-!
# Polynomial hierarchy structural coefficient

The fully measured recurrence is expressed entirely as sums and
products of the public logarithm with coefficients depending on
the risk exponent. This allows the structural graph fee to use the
same original-input size conversion as the scalar and bit fee.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy BlockFlow.Impl.Fair
open BlockFlow.Impl.Level

-- Sketch: The measured fair coefficient uses the previous polynomial
-- response estimate and linear logarithmic outer counts.
theorem fairStructural_polylog (r : ℕ) : Polylog (fun B => fairStructuralPolynomial B r) := by
  unfold Polylog fairStructuralPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  exact ((k 4096).mul h).mul
    ((((k (729 * (r + 8))).mul h).add ((k 2).mul h)).add (response_polylog r) |>.add (k 1))

-- Sketch: Each measured node term has nonnegative factors in the
-- logarithm, fair coefficient and public round count.
theorem nodeStructural_polylog (r : ℕ) : Polylog (fun B => nodeStructuralPolynomial B r) := by
  unfold Polylog nodeStructuralPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  let t := rounds_polylog r
  let f := (k 4).mul (fairStructural_polylog r)
  exact (((k 160).add ((k 512).mul h)).add f |>.add ((k 2).mul (t.add (k 1)))).add
    (t.mul ((((k 144).add ((k 48).mul t)).add f).add ((k 3072).mul (h.pow 2))))

-- Sketch: The full measured recursion multiplies its combined node
-- and packing coefficients by the polynomial recursion depth.
theorem fullLevelStructural_polylog (r : ℕ) :
    Polylog (fun B => fullLevelStructuralPolynomial B r) := by
  unfold Polylog fullLevelStructuralPolynomial depthBound
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  let d := ((k 36).mul (rounds_polylog r)).mul h
  exact (((k 3224).mul (h.pow 2)).add ((k 2).mul (nodeStructural_polylog r))).mul
    (((k 3).mul d).add (k 2)) |>.add (k 12)

-- Sketch: The two public setup plans require only polynomial
-- logarithmic work, with all risk-dependent terms constant.
theorem publicSetup_polylog (r : ℕ) : Polylog (fun B => publicSetupPolynomial B r) := by
  unfold Polylog publicSetupPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  exact (((k (54 + r)).add ((k (2 * (r + 10))).mul h)).add
    (((k 437).add ((k 34).mul h)).add (k (12 * (r + 8))))).add (k 64)

-- Sketch: Each public level combines the full recursion and public
-- setup with the prefix layout fee. The full prefix repeats this at
-- most a logarithmic number of levels.
theorem fullHierarchyStructural_polylog (a : ℕ) :
    Polylog (fun B => fullHierarchyStructuralPolynomial B a) := by
  unfold Polylog fullHierarchyStructuralPolynomial fullAdvanceStructuralPolynomial
    fullPublicStructuralPolynomial prefixLayoutPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  let l := (k 512).mul (h.pow 2)
  let f := (fullLevelStructural_polylog (gameExponent a)).add
    (publicSetup_polylog (gameExponent a))
  exact ((((k 3).mul h).mul (l.add f)).add l |>.add ((k 6).mul h)).add (k 21)

-- Sketch: The setup terms are affine in logCount. Add them to the
-- complete hierarchy coefficient.
theorem graphStructuralCoefficient_polylog (a : ℕ) :
    Polylog (graphStructuralCoefficient a) := by
  unfold Polylog graphStructuralCoefficient
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  exact ((fullHierarchyStructural_polylog (a + 1)).add ((k 64).mul (h.add (k 1)))).add (k 16)

end BlockFlow.Impl.Services
