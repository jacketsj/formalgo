import Engine.PolynomialIn
import BlockFlow.Impl.Level.NodePolylog

/-!
# A single polynomial envelope for graph construction

All exponents are fixed independently of the graph. Varying the
target failure exponent changes only the constant for each of
these bounds. The hierarchy can use the level coefficient directly.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Level

variable (r : ℕ)

/-- Powers and products of logarithms in the graph-size envelope. -/
abbrev Polylog (f : ℕ → ℕ) := PolynomialIn logCount f

-- Sketch: The inverse accuracy and auxiliary-quality coefficients
-- are numerical constants with respect to the size argument.
theorem response_polylog : Polylog (fun B => responsePolynomial B r) := by
  unfold Polylog responsePolynomial
  apply PolynomialIn.add
  · exact (PolynomialIn.const _ _).mul ((PolynomialIn.identity _).pow 74)
  · exact (PolynomialIn.const _ _).mul ((PolynomialIn.identity _).pow 64)

-- Sketch: Each factor of the pair fee is a sum of logarithmic
-- quantities and the previously bounded response count.
theorem pair_polylog : Polylog (fun B => pairPolynomial B r) := by
  unfold Polylog pairPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  have he := (k (729 * (r + 8))).mul h
  have ht := (k 2).mul h
  exact ((k 64).mul ((he.add ht).add (k 1))).add
    (((he.add ht).add (response_polylog r)).mul ((k 64).mul h))

-- Sketch: The round count uses the second power of the logarithm.
theorem rounds_polylog : Polylog (fun B => roundBound B r) := by
  unfold Polylog roundBound
  exact (PolynomialIn.const _ _).mul ((PolynomialIn.identity _).pow 2)

-- Sketch: Charge each round at the sparse pair allowance.
theorem node_polylog : Polylog (fun B => nodePolynomial B r) := by
  unfold Polylog nodePolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  have ht := rounds_polylog r
  have hp := (k 4).mul (pair_polylog r)
  exact (((k 32).add ht).add hp).add
    (ht.mul ((((k 48).add ((k 16).mul ht)).add ((k 40).mul h)).add hp))

-- Sketch: The recurrence charges one node budget per unit of
-- incidence at each of a polynomial number of depths.
theorem level_polylog : Polylog (fun B => levelPolynomial B r) := by
  unfold Polylog levelPolynomial depthBound
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  have hd := ((k 36).mul (rounds_polylog r)).mul h
  exact ((k 2).mul (node_polylog r)).mul (((k 3).mul hd).add (k 2))

end BlockFlow.Impl.Services
