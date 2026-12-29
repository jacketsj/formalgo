import BlockFlow.Impl.Services.GraphStructuralPolylog
import BlockFlow.Impl.Level.RationalWidthPolylog
import BlockFlow.Impl.Services.RationalGraphGridInput

/-!
# Polynomial growth of rounded graph work and bit width

The measured hierarchy keeps the original scalar and structural
polynomial bounds, plus the cost of computing its public dyadic
projection grid. The concrete graph service then substitutes
(B=2^{35\ell}), where the logarithmic size is affine in ell.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Hierarchy

-- Sketch: The two public log plans, dyadic construction and
-- fixed setup operations have the proved grid-width polynomial.
theorem gridSetupPolynomial_polylog (r : ℕ) :
    Polylog (fun B => gridSetupPolynomial B r) := by
  unfold gridSetupPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  exact ((((k 2).mul ((rounds_polylog r).add (k 1))).add ((k 2).mul h)).add
    ((k 2).mul (gridWidthPolynomial_polylog r))).add (k 17)

-- Sketch: The rounded public level adds the grid setup to the
-- original fully measured level coefficient. Prefix layouts and
-- the maximum number of hierarchy levels are unchanged.
theorem roundedFullHierarchyStructural_polylog (a : ℕ) :
    Polylog (fun B => roundedFullHierarchyStructuralPolynomial B a) := by
  unfold Polylog roundedFullHierarchyStructuralPolynomial roundedFullAdvanceStructuralPolynomial
    roundedFullPublicStructuralPolynomial prefixLayoutPolynomial
  let h := PolynomialIn.identity logCount
  let k := PolynomialIn.const logCount
  let l := (k 512).mul (h.pow 2)
  let f := (fullLevelStructural_polylog (gameExponent a)).add
    ((publicSetup_polylog (gameExponent a)).add (gridSetupPolynomial_polylog (gameExponent a)))
  exact ((((k 3).mul h).mul (l.add f)).add l |>.add ((k 6).mul h)).add (k 21)

-- Sketch: The dyadic envelope gives a linear ceiling logarithm.
theorem online_logCount_le (ell : ℕ) : logCount (Online.bound ell) ≤ 35*ell+2 := by
  unfold logCount Online.bound
  have h : 2^(35*ell)+1 ≤ 2^(35*ell+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^(35*ell) := by positivity
    omega
  have hc := Nat.clog_le_of_le_pow h
  omega

-- Sketch: The lower bound follows from monotonicity of the
-- ceiling logarithm on the original dyadic envelope.
theorem online_logCount_ge (ell : ℕ) : ell ≤ logCount (Online.bound ell) := by
  have h := Nat.clog_mono_right 2 (show Online.bound ell ≤ Online.bound ell+1 by omega)
  unfold Online.bound at h
  rw [Nat.clog_pow 2 _ (by decide : 1 < 2)] at h
  unfold logCount Online.bound
  omega

-- Sketch: Substitute the dyadic graph envelope into an arbitrary
-- polynomial in logCount, then absorb the constant additive terms
-- into 38 times ell for positive ell.
theorem polylog_online (f : ℕ → ℕ) (h : Polylog f) :
    ∃ C d : ℕ, ∀ ell, 1 ≤ ell → f (Online.bound ell) ≤ C*ell^d := by
  obtain ⟨C,d,hb⟩ := h.bound
  refine ⟨C*38^d,d,fun ell he => ?_⟩
  have hlog : logCount (Online.bound ell)+1 ≤ 38*ell := by
    have := online_logCount_le ell
    omega
  exact (hb _).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlog d)).trans_eq
    (by rw [mul_pow]; ring))

-- Sketch: The graph work count adds both hierarchy coefficients
-- and the one-time dyadic envelope/scaling work. At positive ell
-- the latter is bounded by 138 ell.
theorem finiteGraphWorkPolynomial_poly (a : ℕ) :
    ∃ C d : ℕ, ∀ ell, 1 ≤ ell → finiteGraphWorkPolynomial ell a ≤ C*ell^d := by
  obtain ⟨C,d,h⟩ := polylog_online _
    ((roundedFullHierarchyStructural_polylog (a+1)).add (graphCoefficient_polylog a))
  refine ⟨C+138,max d 1,fun ell he => ?_⟩
  have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_right he (le_max_left d 1))
  have h2 := Nat.mul_le_mul_left 138 (Nat.pow_le_pow_right he (le_max_right d 1))
  unfold finiteGraphWorkPolynomial graphCoefficient at *
  have h3 : 120*ell+18 ≤ 138*ell := by omega
  rw [Nat.add_mul]
  exact (Nat.add_le_add ((h ell he).trans h1) (h3.trans (by simpa using h2)))

end BlockFlow.Impl.Services
