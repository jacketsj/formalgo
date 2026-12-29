import BlockFlow.Impl.GridExit.RoundVectors
import BlockFlow.Ipm.Driver.GridInputMagnitude

/-!
# D12: uniform bounded rounding at active IPM states

The chosen grid denominator is B¹⁰⁰. The blend is at most the
capacity bound B, and the anchor-relative price magnitude is
at most B⁴⁸. A symmetric integer bracket of radius B¹⁴⁹ is
therefore strict for both scaled quantities. The rounding
method computes their exact common-grid integer floors with
that fixed logarithmic search allowance.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Exit BlockFlow.Ipm.CenterGap

variable {I : BlockInstance}

/-- The stored scalar tables represent the active point and
balance row of its dual vector. -/
structure ScalarsRep (s : IpmState I) (root : Fin I.n)
    (a : Scalars ℝ I.n I.m) : Prop where
  flow : vectorFn a.flow = I.flowOf s.X
  slack : vectorFn a.slack = I.slackOf s.X
  balance : vectorFn a.balance = fun v => s.y (.inl v)
  tau : a.tau = s.st.tau
  anchor : a.anchor = root

/-- The proof-level represented view of a mathematical active
state. The actual method receives the stored scalar vectors
from its caller. -/
noncomputable def Scalars.ofState (s : IpmState I) (root : Fin I.n) :
    Scalars ℝ I.n I.m :=
  ⟨Vector.ofFn (I.flowOf s.X), Vector.ofFn (I.slackOf s.X),
    Vector.ofFn (fun v => s.y (.inl v)), s.st.tau, root⟩

/-- The mathematical view represents the specified state. -/
-- Sketch: Apply the pointwise indexing formula of Vector.ofFn.
theorem Scalars.ofState_rep (s : IpmState I) (root : Fin I.n) :
    ScalarsRep s root (Scalars.ofState s root) := by
  constructor <;> first
    | rfl
    | funext i; simp [Scalars.ofState, vectorFn]

/-- A symmetric bracket of radius B¹⁴⁹ covers all scaled
quantities of magnitude at most B⁴⁸ with denominator B¹⁰⁰. -/
-- Sketch: The scaled magnitude is at most B¹⁴⁸, strictly
-- smaller than B¹⁴⁹ because B≥2.
theorem scaled_grid_range {R x : ℝ} (hR : 2 ≤ R) (r : RoundSettings)
    (hden : r.denom = 2 ^ exitGridBits R)
    (hrad : r.radius = 2 ^ (149 * scaleBits R))
    (hx : |x| ≤ dyadicScale R ^ 48) :
    |(r.denom : ℝ) * x| < (r.radius : ℝ) := by
  let B := dyadicScale R
  have hB0 : 0 < B := by linarith [hR.trans (le_dyadicScale R)]
  have hB1 : 1 < B := by linarith [hR.trans (le_dyadicScale R)]
  have hden' : (r.denom : ℝ) = B ^ 100 := by
    rw [hden]
    push_cast
    exact (dyadicScale_pow R 100).symm
  have hrad' : (r.radius : ℝ) = B ^ 149 := by
    rw [hrad]
    push_cast
    exact (dyadicScale_pow R 149).symm
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hden', hrad']
  calc
    _ ≤ B ^ 100 * B ^ 48 := mul_le_mul_of_nonneg_left hx (pow_nonneg hB0.le _)
    _ = B ^ 148 := by ring
    _ < _ := pow_lt_pow_right₀ hB1 (by decide)

/-- The blended flow of an active state has magnitude at most
the uniform dyadic capacity bound. -/
-- Sketch: Its positive flow and slack make the blend lie
-- between zero and its capacity.
theorem active_blend_bound (d : LinearProblem I) {p : Phase} {r : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) (e : Fin I.m) :
    |blend s.X e| ≤ dyadicScale d.R := by
  have hcap := (d.data.mono (le_dyadicScale d.R)).cap_le e
  have hc : 0 ≤ I.cap e := by unfold BlockInstance.cap; linarith [I.lower_lt_upper e]
  have hf : 0 < I.flowOf s.X e := hs.ipm.2.1 (.inl e)
  have hsl : 0 < I.slackOf s.X e := hs.ipm.2.1 (.inr (.inl e))
  have hsum : 0 < I.flowOf s.X e + I.slackOf s.X e := by linarith
  unfold blend
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hc hf.le) hsum.le)]
  apply (div_le_iff₀ hsum).mpr
  have hh := mul_le_mul_of_nonneg_right hcap hf.le
  have hb0 : 0 ≤ dyadicScale d.R := by unfold dyadicScale; positivity
  nlinarith only [hh, mul_nonneg hb0 hsl.le]

/-- At an active state the actual exact-linked rounding method
computes the mathematical floors of the two desired vectors,
under the common grid settings and integral capacity representation. -/
-- Sketch: Interpret the stored scalars as the active coordinates.
-- The blend bound and anchored-price bound give the uniform
-- strict integer bracket, then use the metered rounding theorem.
theorem LinearProblem.roundVectors_active_eval (d : LinearProblem I)
    {p : Phase} {k : ℕ} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p k s)
    {root : Fin I.n} (a : Scalars ℝ I.n I.m) (ha : ScalarsRep s root a)
    (U : Vector ℤ I.m) (hU : ∀ e, ((vectorFn U e : ℤ) : ℝ) = I.cap e)
    (r : RoundSettings) (hr : r.Valid)
    (hden : r.denom = 2 ^ exitGridBits d.R)
    (hrad : r.radius = 2 ^ (149 * scaleBits d.R)) :
    let z := (evalExact (roundVectorsM r U a)).value
    vectorFn z.blend = (fun e => ⌊blend s.X e * 2 ^ exitGridBits d.R⌋) ∧
      vectorFn z.price = (fun v =>
        ⌊(vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau root) *
          2 ^ exitGridBits d.R⌋) := by
  have hblend (e : Fin I.m) :
      ((vectorFn U e : ℤ) : ℝ) * vectorFn a.flow e /
        (vectorFn a.flow e + vectorFn a.slack e) = blend s.X e := by
    rw [hU e, ha.flow, ha.slack]
    rfl
  have hprice (v : Fin I.n) :
      vectorFn a.balance v / a.tau - vectorFn a.balance a.anchor / a.tau =
        vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau root := by
    rw [ha.balance, ha.tau, ha.anchor]
    rfl
  have hB1 : 1 ≤ dyadicScale d.R := by linarith [d.data.two_le.trans (le_dyadicScale d.R)]
  have hb (e : Fin I.m) :
      |(r.denom : ℝ) * (((vectorFn U e : ℤ) : ℝ) * vectorFn a.flow e /
        (vectorFn a.flow e + vectorFn a.slack e))| < (r.radius : ℝ) := by
    rw [hblend e]
    apply scaled_grid_range d.data.two_le r hden hrad
    exact (active_blend_bound d hs e).trans (by
      simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 48 by decide))
  have hp (v : Fin I.n) :
      |(r.denom : ℝ) * (vectorFn a.balance v / a.tau -
        vectorFn a.balance a.anchor / a.tau)| < (r.radius : ℝ) := by
    rw [hprice v]
    exact scaled_grid_range d.data.two_le r hden hrad
      (active_anchored_price_bound d.feasible d.curvature d.connected
        d.edges d.eps_pos d.data hs root v)
  obtain ⟨hb', hp'⟩ := roundVectorsM_eval r hr U a hb hp
  have hden' : (r.denom : ℝ) = 2 ^ exitGridBits d.R := by rw [hden]; push_cast; rfl
  refine ⟨funext fun e => ?_, funext fun v => ?_⟩
  · rw [hb' e, hblend e, hden', mul_comm]
  · rw [hp' v, hprice v, hden', mul_comm]

end BlockFlow.Impl.GridExit
