import BlockFlow.Impl.Finite.Serialization.Controls
import BlockFlow.Impl.Settings.FractionWords
import Engine.NatFractionBounds
import Engine.FixedGridRatioLoopPlan

/-! Word implementation of the two outward residual thresholds.
All ratio arithmetic is unreduced natural pair arithmetic. Only the
two final integer roundings perform division. Their kernels are the
verified binary long division plans, and their traversal costs are
included separately. -/

namespace BlockFlow.Impl.Finite.Serialization.ControlsWords
open Engine BlockFlow.Impl.Settings
open Engine.FixedGrid.Residual

abbrev FractionParts := NatFraction.Parts
abbrev Geometry := Nat × Nat × FractionParts × FractionParts
abbrev Input := Nat × Geometry × FractionParts × FractionParts

/-- Pure field projection from the exact settings data. -/
def pack (n : Nat) (g : TrialGeometry) (p : ParameterData) : Input :=
  (n, (g.U, g.mass, g.lo.words, g.hi.words), p.h.words, p.eta.words)

def marginParts (g : Geometry) : FractionParts :=
  let u := NatFraction.ofNat g.1
  NatFraction.div g.2.2.1 (NatFraction.add (NatFraction.add u g.2.2.2)
    (NatFraction.mul (NatFraction.add (NatFraction.ofNat g.2.1) (NatFraction.ofNat 1)) u))

def slopeParts (g : Geometry) (h m : FractionParts) : FractionParts :=
  let b := NatFraction.div m (NatFraction.ofNat 2)
  NatFraction.div (NatFraction.mul g.2.2.2 h) (NatFraction.mul b b)

def adjustedFromSlope (g : Geometry) (eta slope : FractionParts) : FractionParts :=
  let v := NatFraction.add slope (NatFraction.ofNat g.2.1)
  NatFraction.div
    (NatFraction.mul eta (NatFraction.add (NatFraction.ofNat 3)
      (NatFraction.mul (NatFraction.ofNat 2) v)))
    (NatFraction.mul (NatFraction.ofNat 2) (NatFraction.add (NatFraction.ofNat 2) v))

def adjustedParts (g : Geometry) (h eta m : FractionParts) : FractionParts :=
  adjustedFromSlope g eta (slopeParts g h m)

abbrev Requests := NatFraction.ScaleInput × NatFraction.ScaleInput × Nat

def requests (x : Input) : Requests :=
  let m := marginParts x.2.1
  let S := x.1 * x.1
  ((S, NatFraction.div m (NatFraction.ofNat 4)),
   (S, adjustedParts x.2.1 x.2.2.1 x.2.2.2 m), x.1 * (260 * x.2.1.1))

def build (x : Input) : CheckControls :=
  let r := requests x
  (r.2.2, NatFraction.scaleCeil r.1.1 r.1.2,
    NatFraction.scaleFloor r.2.1.1 r.2.1.2)

theorem marginParts_eq (g : TrialGeometry) :
    marginParts (g.U, g.mass, g.lo.words, g.hi.words) = (margin g).words := by
  simp [marginParts, margin]

theorem slopeParts_eq (g : TrialGeometry) (p : ParameterData) :
    slopeParts (g.U, g.mass, g.lo.words, g.hi.words) p.h.words (margin g).words =
      (slope g p).words := by
  simp [slopeParts, slope, Fraction.sq]

theorem adjustedParts_eq (g : TrialGeometry) (p : ParameterData) :
    adjustedParts (g.U, g.mass, g.lo.words, g.hi.words) p.h.words p.eta.words
      (margin g).words = (adjusted g p).words := by
  simp [adjustedParts, adjustedFromSlope, adjusted, slopeParts_eq]

/-- The actual word operations compute the already proved outward
acceptance guards, including the exact unreduced margin and slope. -/
theorem build_pack (n : Nat) (g : TrialGeometry) (p : ParameterData) :
    build (pack n g p) = controls n g p := by
  simp only [build, requests, pack, marginParts_eq, adjustedParts_eq, controls,
    ← Fraction.words_ofNat, ← Fraction.words_div]
  rw [Fraction.scaleCeil_words, Fraction.ceil_model, Fraction.model_mul,
    Fraction.model_nat, gridFloor_model, NatFraction.scaleFloor_model, Fraction.model_words]
  rfl

set_option maxHeartbeats 2000000 in
-- The congruence checks the full unreduced fraction expression.
/-- Stage the two divisions of fractions before preparing the actual
natural rounding quotients. This retains just a fixed tuple of words. -/
def preparePlan : Algorithm requests :=
  let m := Algorithm.act (fun x : Input => (marginParts x.2.1, x))
  let sl := Algorithm.act (fun z : FractionParts × Input =>
    (slopeParts z.2.2.1 z.2.2.2.1 z.1, z))
  let adj := Algorithm.act (fun z : FractionParts × FractionParts × Input =>
    (adjustedFromSlope z.2.2.2.1 z.2.2.2.2.2 z.1, z.2))
  (((m.thenDo sl).thenDo adj).map (fun z : FractionParts × FractionParts × Input =>
    let x := z.2.2
    let S := x.1 * x.1
    ((S, NatFraction.div z.2.1 (NatFraction.ofNat 4)),
      (S, z.1), x.1 * (260 * x.2.1.1)))).congr (fun _ => rfl)

def plan : Algorithm build :=
  let first := preparePlan.thenDo
    (NatFraction.scaleCeilLoopPlan.first (NatFraction.ScaleInput × Nat))
  let second := (NatFraction.scaleFloorLoopPlan.first Nat).second Nat
  ((first.thenDo second).map (fun z => (z.2.2, z.1, z.2.1))).congr (fun _ => rfl)

def work (x : Input) : Nat :=
  NatFraction.ceilWork (requests x).1 + NatFraction.floorWork (requests x).2.1 + 5

theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  have h₁ := NatFraction.scaleCeilLoopPlan_cost (requests x).1
  have h₂ := NatFraction.scaleFloorLoopPlan_cost (requests x).2.1
  change 4 + NatFraction.scaleCeilLoopPlan.cost (requests x).1 +
    NatFraction.scaleFloorLoopPlan.cost (requests x).2.1 + 1 ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

end BlockFlow.Impl.Finite.Serialization.ControlsWords
