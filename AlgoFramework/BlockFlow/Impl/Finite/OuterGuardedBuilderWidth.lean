import BlockFlow.Impl.Finite.OuterPhysicalCursor
import BlockFlow.Impl.Finite.OuterFamilyBuilderWidth

/-! All-reply builder source width after the physical point
check. The actual continuing stage controls have bounded
unreduced fraction encodings. The input point check removes
the need for correctness premises about earlier random replies. -/

namespace BlockFlow.MaxFlow.Input
open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Online
open BlockFlow.Impl.Finite.Outer BlockFlow.Approx.Level BlockFlow.Ipm.Driver

variable (P : Input) (F : ℕ) (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
variable (b : P.Setup) (hb : Setup.Rep P F b)

include hb hF hcap in
/-- The actual static words, checked point, physically reachable
stage and public settings fit the existing builder word width. -/
-- Sketch: Use the exact setup's range and the three independent
-- physical word envelopes for the dynamic inputs.
theorem guardedBuilderFields (a g S : ℕ) (p : PointData P.n P.redEdges P.redEdges)
    (st : StageData P.redEdges) (u : ParameterData)
    (hS : 0<S) (hgrid : S ≤ 2^(g*b.ell)) (hp : p.WordFits (pointBits a b.ell g))
    (hst : st.Fits (28*b.ell)) (hu : u.Fits (publicWidth a b.ell g)) :
    P.BuilderFieldsFit b p S st u (builderWordWidth a b.ell g) := by
  let w := publicWidth a b.ell g
  let W := builderWordWidth a b.ell g
  have hstatic : ExactGridData.Rep P F (100*scaleBits P.decisionScale) b.data := by
    rw [←hb.bits]
    exact hb.grid
  have hrange := ExactGridData.Rep.range P hcap hF hstatic
  rw [←hb.bits] at hrange
  have hgrid' := scale_fit a b.ell g S hgrid
  have hw : w ≤ W := by simp only [W,w,builderWordWidth]; omega
  have hpoint : pointBits a b.ell g ≤ W := by unfold W builderWordWidth pointBits; omega
  have hp' := hp.mono hpoint
  have h28 : 28*b.ell ≤ W := by simp only [W,w,builderWordWidth]; omega
  have h101 : 101*b.ell ≤ W := by simp only [W,w,builderWordWidth]; omega
  have hℓW : b.ell ≤ W := by omega
  have hdeneq : b.data.denom=2^(100*b.ell) := hb.grid.denom
  refine ⟨hS,hgrid'.mono hw,?_,?_,?_,?_,hp'.1,hp'.2,?_,?_,?_,hst.mono h28,hu.mono hw⟩
  · rw [hdeneq]; positivity
  · rw [hdeneq]
    exact (show NatFits (2^(100*b.ell)) (100*b.ell) from le_rfl).mono (by omega)
  · exact (show NatFits P.n b.ell from by exact_mod_cast hrange.vertices).mono hℓW
  · exact (show NatFits P.redEdges b.ell from by exact_mod_cast hrange.edges).mono hℓW
  · intro v
    have hv := hrange.demand v
    rw [←pow_mul,Nat.mul_comm b.ell 101,←Int.natCast_natAbs] at hv
    exact (show NatFits (vectorFn b.data.demand v).natAbs (101*b.ell) from by
      exact_mod_cast hv).mono h101
  · intro e
    have he := hrange.upper e
    rw [←Int.natCast_natAbs] at he
    exact (show NatFits (vectorFn b.data.upper e).natAbs b.ell from by exact_mod_cast he).mono hℓW
  · intro e
    have he := hrange.cost e
    rw [←Int.natCast_natAbs] at he
    exact (show NatFits (vectorFn b.data.cost e).natAbs W from
      (show (vectorFn b.data.cost e).natAbs ≤ 1 by exact_mod_cast he).trans
        (Nat.one_le_pow _ _ (by decide)))

include hb hF hcap in
/-- The actual guarded family builder input has the public sparse
rational source width on every reply in the retained stage
invariant, without a mathematical IPM or cut-quality premise. -/
-- Sketch: The stage countdown and family size fund the settings
-- width. The successful point guard supplies all primal/price
-- widths, then the existing source converter supplies the grid
-- denominator and numerator bounds.
theorem guardedFamily_sourceWidth (a g S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) {L : ℕ}
    (rows : Vector (List (Fin (P.n+P.redEdges))) L)
    (hc : P.PhysicalStage b.ell c) (hS : 0<S) (hgrid : S ≤ 2^(g*b.ell))
    (hq : (pointGuardPlan q (pointBits a b.ell g)).value=true)
    (hcount : L ≤ levelCountBound (Online.bound b.ell)*Online.bound b.ell) :
    BuildRat.SourceWidth (P.familyInput b S a c q rows) S b.data.denom
      (16*(builderWordWidth a b.ell g+1)) := by
  let s := P.familyShape b c L
  have he : 1 ≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hsize := P.reduced_sizePow F hF hcap b hb
  have hm : s.m ≤ Online.bound b.ell :=
    ((Nat.le_add_left P.redEdges P.n).trans hsize).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := settings_fit a g s he hm hc.1 hcount
  have hword := P.guardedBuilderFields F hF hcap b hb a g S q c.stage
    (settingsPlan a s).value.param hS hgrid ((pointGuardPlan_value q _).mp hq)
    (P.physicalStage_width b.ell c hc) hu
  exact P.rationalInput_sourceWidth (P.rationalIndexPlan b).value rows hword

end BlockFlow.MaxFlow.Input
