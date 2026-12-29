import BlockFlow.Gen.RealRationalWidth
import BlockFlow.Ipm.FClosed

/-! The three local barrier coefficient fields have fixed-size
rational expressions. Unlike the matrix prefix and residual sums,
the local arithmetic may use independent rational denominators;
their bit bounds still grow by only a fixed factor. -/

namespace BlockFlow.Impl.BuildRat
open BlockFlow.Gen BlockFlow.Ipm.Saddle

variable {I : BlockInstance}

structure CoefficientInput (X : I.Coord → ℝ) (y : I.Row → ℝ) (st : I.Stage)
    (weight : Fin I.J → ℝ) (α h : ℝ) (W : Nat) : Prop where
  coeff : ∀ e, I.coeff e = 1
  edges : I.m ≤ 2 ^ W
  point : ∀ c, RealWidth W (X c)
  price : ∀ r, RealWidth W (y r)
  linear : ∀ c, RealWidth W (st.c c)
  tau : RealWidth W st.tau
  weight : ∀ j, RealWidth W (weight j)
  alpha : RealWidth W α
  step : RealWidth W h

variable {X : I.Coord → ℝ} {y : I.Row → ℝ} {st : I.Stage}
variable {weight : Fin I.J → ℝ} {α h : ℝ} {W : Nat}

private theorem AT_width (B : CoefficientInput X y st weight α h W) (c : I.Coord) :
    RealWidth (24*(W+1)) (I.AT y c) := by
  rcases c with e | e | j
  · simp only [BlockInstance.AT, B.coeff, one_mul]
    exact ((((B.price _).sub (B.price _)).add (B.price _)).sub (B.price _)).mono (by omega)
  · exact (B.price _).mono (by omega)
  · exact (B.price _).mono (by omega)

/-- All coefficient widths fit the same public multiple, including
the load multiplicity and negative price differences. -/
theorem local_coefficients_width (B : CoefficientInput X y st weight α h W)
    (c : I.Coord) :
    RealWidth (128*(W+1)) (coefA X α h c) ∧
    RealWidth (128*(W+1)) (coefB y st weight c) ∧
    RealWidth (128*(W+1)) (coefK X c) := by
  refine ⟨((B.point c).div (B.alpha.mul B.step)).mono (by omega), ?_, ?_⟩
  · rcases c with e | e | j
    · exact ((B.linear _).sub (AT_width B _)).mono (by omega)
    · exact ((B.linear _).sub (AT_width B _)).mono (by omega)
    · exact ((((B.tau.mul (B.weight j)).add (B.linear _)).sub (AT_width B _))).mono (by omega)
  · rcases c with e | e | j
    · exact (RealWidth.one.div (B.point _)).mono (by omega)
    · exact (RealWidth.one.div (B.point _)).mono (by omega)
    · have hm : I.groupSize j ≤ I.m := by
        unfold BlockInstance.groupSize
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin _))
      exact ((RealWidth.natCast (hm.trans B.edges)).div (B.point _)).mono (by omega)

end BlockFlow.Impl.BuildRat
