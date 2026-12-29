import BlockFlow.Impl.Finite.OuterBuilderWidth
import BlockFlow.MaxFlow.GridDataRange
import BlockFlow.Impl.Finite.OuterUpdate

/-! Public bit envelope for the represented outer builder inputs.
Use the exact static grid data range, scheduled primal range,
persistent price allowance, stage-field invariant and existing
exact settings width. -/

namespace BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings

/-- Base word width before converting the retained fields to
rational values. For fixed hierarchy parameter and grid degree it
is linear in the public scale logarithm. -/
def builderWordWidth (a ell g : Nat) : Nat :=
  8 * publicWidth a ell g + 101 * ell + 3

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute BlockFlow.Impl BlockFlow.Impl.Settings
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Impl.Finite.Outer

variable (P : Input) {F : Nat} (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)

theorem builderFields_public {a : P.Setup} (ha : Setup.Rep P F a)
    {p : PointData P.n P.redEdges P.redEdges} {S : Nat}
    {st : StageData P.redEdges} {u : ParameterData} (quality g : Nat)
    {phase : Phase} {r : Nat}
    (hphase : (P.thresholdProblem F hF hcap).schedule.Valid phase)
    (hS : 0 < S) (hgrid : S ≤ 2 ^ (g * a.ell))
    (hprimal : ∀ c, p.primal S c ≤ (2 : ℝ) ^ (10 * a.ell))
    (hprice : p.PriceBound (priceAllowance (P.thresholdProblem F hF hcap).schedule
      (publicIncrement quality a.ell g) phase r))
    (hstage : st.Fits (28 * a.ell)) (hparams : u.Fits (publicWidth quality a.ell g)) :
    P.BuilderFieldsFit a p S st u (builderWordWidth quality a.ell g) := by
  let w := publicWidth quality a.ell g
  let W := builderWordWidth quality a.ell g
  let d := P.thresholdProblem F hF hcap
  have hℓ : a.ell = scaleBits d.R := ha.bits
  have hstatic : ExactGridData.Rep P F (100 * scaleBits P.decisionScale) a.data := by
    rw [← ha.bits]
    exact ha.grid
  have hrange := ExactGridData.Rep.range P hcap hF hstatic
  rw [← ha.bits] at hrange
  have hgrid' : NatFits S w := scale_fit quality _ g S hgrid
  have hw : w ≤ W := by simp only [W, w, builderWordWidth]; omega
  have h28 : 28 * a.ell ≤ W := by simp only [W, w, builderWordWidth]; omega
  have h101 : 101 * a.ell ≤ W := by simp only [W, w, builderWordWidth]; omega
  have hℓW : a.ell ≤ W := by omega
  have h10 : 10 * a.ell ≤ w := by
    unfold w publicWidth
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hprimal' : ∀ c, p.primal S c ≤ (2 : ℝ) ^ w :=
    fun c => (hprimal c).trans (pow_le_pow_right₀ (by norm_num) h10)
  have hprimalNum : ∀ c, NatFits (p.primalNum c) (2 * w) :=
    primalNum_width (I := P.reduced F hcap) p S hS hgrid' hprimal'
  have hpriceCap := priceAllowance_public_width d quality g phase r hphase
  rw [← hℓ] at hpriceCap
  have hpriceCap' : NatFits (priceAllowance d.schedule
      (publicIncrement quality a.ell g) phase r) W :=
    hpriceCap.mono (by simp only [W, w, builderWordWidth]; omega)
  have hdeneq : a.data.denom = 2 ^ (100 * a.ell) := ha.grid.denom
  refine ⟨hS, hgrid'.mono hw, ?_, ?_, ?_, ?_,
    fun c => (hprimalNum c).mono (by simp only [W, w, builderWordWidth]; omega),
    fun r => (hprice r).trans hpriceCap', ?_, ?_, ?_, hstage.mono h28, hparams.mono hw⟩
  · rw [hdeneq]; positivity
  · rw [hdeneq]
    exact (show NatFits (2 ^ (100 * a.ell)) (100 * a.ell) from le_rfl).mono (by omega)
  · exact (show NatFits P.n a.ell from by exact_mod_cast hrange.vertices).mono hℓW
  · exact (show NatFits P.redEdges a.ell from by exact_mod_cast hrange.edges).mono hℓW
  · intro v
    have hv := hrange.demand v
    rw [← pow_mul, Nat.mul_comm a.ell 101, ← Int.natCast_natAbs] at hv
    exact (show NatFits (vectorFn a.data.demand v).natAbs (101*a.ell) from by
      exact_mod_cast hv).mono h101
  · intro e
    have he := hrange.upper e
    rw [← Int.natCast_natAbs] at he
    exact (show NatFits (vectorFn a.data.upper e).natAbs a.ell from by
      exact_mod_cast he).mono hℓW
  · intro e
    have he := hrange.cost e
    rw [← Int.natCast_natAbs] at he
    exact (show NatFits (vectorFn a.data.cost e).natAbs W from
      (show (vectorFn a.data.cost e).natAbs ≤ 1 by exact_mod_cast he).trans
        (Nat.one_le_pow _ _ (by decide)))

end BlockFlow.MaxFlow.Input
