import BlockFlow.Impl.BuildRat.PayloadWidth

/-! Source-field width requirements for rational sparse construction.
The primal fields share one grid and the shifted demands share a
second grid. The remaining scalar widths are pointwise. Integral
unit load incidences and integral capacities hold for the reduced
singleton instance. -/

namespace BlockFlow.Impl.BuildRat
open BlockFlow.Gen BlockFlow.Ipm.Saddle BlockFlow.Impl.Finite.Serialization.PayloadWords

variable {n m J L K : Nat}

structure SourceWidth (x : IpmIn ℚ n m J L K) (P D W : Nat) : Prop where
  grid_pos : 0 < P
  grid_le : P ≤ 2 ^ W
  demand_pos : 0 < D
  demand_le : D ≤ 2 ^ W
  vertices : n ≤ 2 ^ W
  edges : m ≤ 2 ^ W
  groups : J ≤ 2 ^ W
  coeff_one : ∀ e, x.coeff e = 1
  flow_den : ∀ e, Denom P (x.flow e)
  slack_den : ∀ e, Denom P (x.slack e)
  load_den : ∀ j, Denom P (x.load j)
  flow_width : ∀ e, RatWidth W (x.flow e)
  slack_width : ∀ e, RatWidth W (x.slack e)
  load_width : ∀ j, RatWidth W (x.load j)
  bal_width : ∀ v, RatWidth W (x.yBal v)
  cap_price_width : ∀ e, RatWidth W (x.yCap e)
  load_price_width : ∀ j, RatWidth W (x.yLoad j)
  cFlow_width : ∀ e, RatWidth W (x.cFlow e)
  cSlack_width : ∀ e, RatWidth W (x.cSlack e)
  cLoad_width : ∀ j, RatWidth W (x.cLoad j)
  tau_width : RatWidth W x.tau
  weight_width : ∀ j, RatWidth W (x.w j)
  alpha_width : RatWidth W x.alpha
  step_width : RatWidth W x.h
  demand_den : ∀ v, Denom D (x.sDemand v)
  demand_width : ∀ v, RatWidth W (x.sDemand v)
  cap_den : ∀ e, Denom 1 (x.cap e)
  cap_width : ∀ e, RatWidth W (x.cap e)

variable {I : BlockInstance} {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
variable {weight : Fin I.J → ℝ} {cuts : List (Finset (Fin (I.n + I.m)))}
variable {h α mu : ℝ}
variable {x : IpmIn ℚ I.n I.m I.J cuts.length I.K} {P D W : Nat}

theorem SourceWidth.semantic (B : SourceWidth x P D W)
    (hx : x.real.Rep I X y st weight cuts α h mu) :
    ResidualInput X P D W ∧ CoefficientInput X y st weight α h W := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcoeff, hflow, hslack, hload,
    hyBal, hyCap, hyLoad, hcFlow, hcSlack, hcLoad, htau, hw, hα, hh, _, hdemand, hcap⟩ := hx
  have hone (e : Fin I.m) : I.coeff e = 1 := by
    have he : (x.coeff e : ℝ) = I.coeff e := congrFun hcoeff e
    rw [← he, B.coeff_one e, Rat.cast_one]
  have flow (e : Fin I.m) : (x.flow e : ℝ) = X (.inl e) := congrFun hflow e
  have slack (e : Fin I.m) : (x.slack e : ℝ) = X (.inr (.inl e)) := congrFun hslack e
  have load (j : Fin I.J) : (x.load j : ℝ) = X (.inr (.inr j)) := congrFun hload j
  have pointDen (c : I.Coord) : RealDenom P (X c) := by
    rcases c with e | e | j
    · rw [← flow]; exact RealDenom.ofRat (B.flow_den e)
    · rw [← slack]; exact RealDenom.ofRat (B.slack_den e)
    · rw [← load]; exact RealDenom.ofRat (B.load_den j)
  have pointWidth (c : I.Coord) : RealWidth W (X c) := by
    rcases c with e | e | j
    · rw [← flow]; exact RealWidth.ofRat (B.flow_width e)
    · rw [← slack]; exact RealWidth.ofRat (B.slack_width e)
    · rw [← load]; exact RealWidth.ofRat (B.load_width j)
  have col : ColumnInput X P W :=
    ⟨B.grid_pos, B.grid_le, B.edges, pointDen, fun c => (pointWidth c).abs_le, hone⟩
  have demand (v : Fin I.n) : (x.sDemand v : ℝ) = I.shiftedDemand v := congrFun hdemand v
  have cap (e : Fin I.m) : (x.cap e : ℝ) = I.cap e := congrFun hcap e
  refine ⟨⟨col, B.demand_pos, B.demand_le, B.vertices, B.groups, ?_, ?_, ?_, ?_⟩,
    ⟨hone, B.edges, pointWidth, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v; rw [← demand]; exact RealDenom.ofRat (B.demand_den v)
  · intro e; rw [← cap]; exact RealDenom.ofRat (B.cap_den e)
  · intro v; rw [← demand]; exact (RealWidth.ofRat (B.demand_width v)).abs_le
  · intro e; rw [← cap]; exact (RealWidth.ofRat (B.cap_width e)).abs_le
  · intro r
    rcases r with v | e | j
    · have he : (x.yBal v : ℝ) = y (.inl v) := congrFun hyBal v
      rw [← he]
      exact RealWidth.ofRat (B.bal_width v)
    · have he : (x.yCap e : ℝ) = y (.inr (.inl e)) := congrFun hyCap e
      rw [← he]
      exact RealWidth.ofRat (B.cap_price_width e)
    · have he : (x.yLoad j : ℝ) = y (.inr (.inr j)) := congrFun hyLoad j
      rw [← he]
      exact RealWidth.ofRat (B.load_price_width j)
  · intro c
    rcases c with e | e | j
    · have he : (x.cFlow e : ℝ) = st.c (.inl e) := congrFun hcFlow e
      rw [← he]
      exact RealWidth.ofRat (B.cFlow_width e)
    · have he : (x.cSlack e : ℝ) = st.c (.inr (.inl e)) := congrFun hcSlack e
      rw [← he]
      exact RealWidth.ofRat (B.cSlack_width e)
    · have he : (x.cLoad j : ℝ) = st.c (.inr (.inr j)) := congrFun hcLoad j
      rw [← he]
      exact RealWidth.ofRat (B.cLoad_width j)
  · have he : (x.tau : ℝ) = st.tau := htau
    rw [← he]
    exact RealWidth.ofRat B.tau_width
  · intro j
    have he : (x.w j : ℝ) = weight j := congrFun hw j
    rw [← he]
    exact RealWidth.ofRat (B.weight_width j)
  · have he : (x.alpha : ℝ) = α := hα
    rw [← he]
    exact RealWidth.ofRat B.alpha_width
  · have he : (x.h : ℝ) = h := hh
    rw [← he]
    exact RealWidth.ofRat B.step_width

/-- Raw field widths discharge the actual measured build's serializer
contract, without exposing any new semantic numerical premises. -/
theorem payloadWidth_of_source (B : SourceWidth x P D W)
    (hx : x.real.Rep I X y st weight cuts α h mu)
    (hyp : Hyp I X cuts (fun _ => weight) h α mu) (hτ : 0 ≤ st.tau)
    {n : Nat} (hn : n ≤ 2^W)
    (hN : I.m + (I.m + I.J) ≤ 2^W) (hp : cuts.length + I.J ≤ 2^W)
    (hq : I.m + (I.m + I.K) ≤ 2^W) (hcap : Build.capacity x ≤ 2^W)
    {z} (he : build x = some z) :
    PackWidth z.value.1 z.value.2 n (128*(W+1)) := by
  obtain ⟨hres, hcoef⟩ := B.semantic hx
  exact payloadWidth_of_build X y st weight cuts hyp hτ x hx hres hcoef hn hN hp hq hcap he

end BlockFlow.Impl.BuildRat
