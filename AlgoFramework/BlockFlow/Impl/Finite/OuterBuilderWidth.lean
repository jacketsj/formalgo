import BlockFlow.Impl.Finite.OuterRationalInput
import BlockFlow.Impl.Finite.OuterStageWidth
import BlockFlow.Impl.Finite.OuterPublicWidth
import BlockFlow.Impl.BuildRat.SourceWidth

/-! The actual represented outer invocation supplies a common primal
grid, a common demand denominator, and pointwise bounded integer or
fraction fields. These hypotheses refer to the retained words, so
the rational builder input requires no uncharged rational arithmetic
or normalized denominator precomputation. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid BlockFlow.Gen BlockFlow.Impl.Settings

theorem intRat_width {z : Int} {w : Nat} (h : z.natAbs ≤ 2 ^ w) :
    RatWidth (w+1) (z : ℚ) := by
  unfold RatWidth
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.pow_succ]
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  omega

theorem primalRat_denom (S n : Nat) : Denom S (primalRat S n) := by
  simpa [primalRat] using Denom.frac (n : Int) S

theorem primalRat_width {S n w : Nat} (hS : NatFits S w) (hn : NatFits n w) :
    RatWidth (16*(w+1)) (primalRat S n) := by
  exact ((RatWidth.ofNat hn).div (RatWidth.ofNat hS)).mono (by omega)

theorem signedRat_width {S w : Nat} {v : Parts} (hS : NatFits S w)
    (hv : magnitude v ≤ 2^w) : RatWidth (16*(w+1)) (signedRat S v) := by
  have h₁ : v.1 ≤ 2^w := (Nat.le_add_right _ _).trans hv
  have h₂ : v.2 ≤ 2^w := (Nat.le_add_left _ _).trans hv
  exact (((RatWidth.ofNat h₁).sub (RatWidth.ofNat h₂)).div
    (RatWidth.ofNat hS)).mono (by omega)

theorem fractionRat_width {f : Fraction} {w : Nat} (h : f.Fits w) :
    RatWidth (16*(w+1)) (fractionRat f) := by
  exact ((RatWidth.ofNat h.num).div (RatWidth.ofNat h.den)).mono (by omega)

theorem signedDivNat_width {i : Int} {D w : Nat} (hi : i.natAbs ≤ 2^w)
    (hD : NatFits D w) : RatWidth (16*(w+1)) ((i : ℚ)/D) := by
  exact ((intRat_width hi).div (RatWidth.ofNat hD)).mono (by omega)

end BlockFlow.Impl.Finite.Outer

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library Engine.FixedGrid BlockFlow.Gen BlockFlow.Impl
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Settings

variable (P : Input)

/-- Explicit width of the retained real-input data. The common
denominators themselves are the two already supplied grid words. -/
structure BuilderFieldsFit (a : P.Setup) (p : PointData P.n P.redEdges P.redEdges)
    (S : Nat) (st : StageData P.redEdges) (u : ParameterData) (w : Nat) : Prop where
  grid_pos : 0 < S
  grid : NatFits S w
  demand_pos : 0 < a.data.denom
  denom : NatFits a.data.denom w
  vertices : NatFits P.n w
  edges : NatFits P.redEdges w
  primals : ∀ c, NatFits (p.primalNum c) w
  prices : p.PriceBound (2^w)
  demand : ∀ v, NatFits (vectorFn a.data.demand v).natAbs w
  upper : ∀ e, NatFits (vectorFn a.data.upper e).natAbs w
  cost : ∀ e, NatFits (vectorFn a.data.cost e).natAbs w
  stage : st.Fits w
  parameters : u.Fits w

/-- The actual input frame has the common-grid and pointwise
rational width hypotheses used by the verified builder output.
The bound is independent of the number of incidence visits. -/
theorem rationalInput_sourceWidth {L : Nat} {a : P.Setup}
    (t : Layout.Index P.n P.redEdges P.redEdges P.redEdges)
    {p : PointData P.n P.redEdges P.redEdges} {S : Nat} {st : StageData P.redEdges}
    (rows : Vector (List (Fin (P.n+P.redEdges))) L) {u : ParameterData} {w : Nat}
    (h : P.BuilderFieldsFit a p S st u w) :
    BuildRat.SourceWidth (P.rationalInput a t p S st rows u) S a.data.denom (16*(w+1)) := by
  have lift {x : Nat} (hx : NatFits x w) : x ≤ 2^(16*(w+1)) :=
    hx.mono (by omega)
  refine ⟨h.grid_pos, lift h.grid, h.demand_pos, lift h.denom, lift h.vertices,
    lift h.edges, lift h.edges, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; exact primalRat_denom S p.flow[e.val]
  · intro e; exact primalRat_denom S p.slack[e.val]
  · intro j; exact primalRat_denom S p.load[j.val]
  · intro e; exact primalRat_width h.grid (h.primals (.inl e))
  · intro e; exact primalRat_width h.grid (h.primals (.inr (.inl e)))
  · intro j; exact primalRat_width h.grid (h.primals (.inr (.inr j)))
  · intro v; exact signedRat_width h.grid (h.prices (.inl v))
  · intro e; exact signedRat_width h.grid (h.prices (.inr (.inl e)))
  · intro j; exact signedRat_width h.grid (h.prices (.inr (.inr j)))
  · intro e; exact fractionRat_width (h.stage.2.1 e)
  · intro e; exact fractionRat_width (h.stage.2.2 e)
  · intro j; exact fractionRat_width (h.stage.2.1 j)
  · exact fractionRat_width h.stage.1
  · intro j; exact (intRat_width (h.cost j)).mono (by omega)
  · exact (RatWidth.ofNat h.parameters.alpha).mono (by omega)
  · exact fractionRat_width h.parameters.h
  · intro v; exact Denom.frac _ _
  · intro v; exact signedDivNat_width (h.demand v) h.denom
  · intro e; exact Denom.intCast _ _
  · intro e; exact (intRat_width (h.upper e)).mono (by omega)

end BlockFlow.MaxFlow.Input
