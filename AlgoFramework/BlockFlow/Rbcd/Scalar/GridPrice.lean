import BlockFlow.Gen.BregGrid.LocalPrice
import BlockFlow.Gen.BregGrid.PriceCorrection
import BlockFlow.Rbcd.Scalar.GridResponse

/-! Align the finite price and rate arithmetic with the actual
singleton - block saddle - system expressions. The cached predictor uses
Mᵀr and the column rate sum directly; block observations traverse only
the recorded nonzero row entries. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow Impl SaddleSystem Gen.BregGrid Finset
open Engine.FixedGrid Engine.FixedGrid.Price Engine.FixedGrid.Equation

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- The actual predicted price uses the existing two column sums. -/
noncomputable def predictParams (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : PriceParams :=
  ⟨v j,S.g j,S.mu,S.MT r j,∑ i, S.mBlock i j * S.bCoef r i⟩

theorem predictParams_rate (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : (predictParams S r v j).rate = S.priceRate r v j := by
  rw [leafWeight_price_zero]
  rfl

theorem predictParams_eq (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (j : Fin S.p) : (predictParams S r v j).prediction = S.predict r v j := by
  unfold PriceParams.prediction PriceParams.predExponent SaddleSystem.predict
  rw [predictParams_rate]
  rfl

/-- A cache / header approximation gives a certified approximation to the
actual predicted price. The exact predictor's output cap can be taken
from the original local price bound. -/
theorem cached_predict_approx {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (j : Fin S.p)
    {x : CachedInput} {q ed ew M D : ℝ}
    (h : (predictParams S r v j).Approx (cachedPrepare x) q ed ew M D)
    (he : PriceParams.exponentError q ed ew M D ≤ 1 / 4)
    (hc : 2 * (1 + |S.predict r v j|) ≤ (x.1 : ℝ)) :
    |value x.2.1.1 (cachedPredict x) - S.predict r v j| ≤
      2 * (1 + |S.predict r v j|) * PriceParams.exponentError q ed ew M D := by
  rw [← predictParams_eq] at hc ⊢
  exact PriceParams.cached_predict_approx h he hc

/-- The scalar block right side uses a weighted row of predicted prices,
and its rate uses the original prices on that same row. -/
noncomputable def rhsParams (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) : PriceParams :=
  ⟨r (d.coord i),S.F 0 (d.coord i),S.mu,S.Mv (S.predict r v) (d.coord i),
    ∑ j, |S.M (d.coord i) j| * (1 + |v j|)⟩

theorem rhsParams_rate (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    (rhsParams S d r v i).rate = S.blockRate r v i := by
  rw [rate_eq hd]
  rfl

theorem rhsParams_eq (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    (rhsParams S d r v i).rhs = rhs S r v (d.coord i) := by
  unfold PriceParams.rhs rhs
  rw [rhsParams_rate hd,hd.1 i]
  rfl

/-- The actual sparse row in original row - record order. -/
noncomputable def rhsRows (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) : List Dot.RealRow :=
  List.ofFn fun k : Fin (d.rowLen (d.coord i)) =>
    let j := d.rowCol (d.coord i) k
    (d.rowVal (d.coord i) k,v j,S.predict r v j)

theorem rhsRows_dot (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    ((rhsRows S d r v i).map Dot.realRowDot).sum = (rhsParams S d r v i).dot := by
  unfold rhsRows
  rw [List.map_ofFn,List.sum_ofFn]
  exact sum_rowVal_eq S d hd _ (S.predict r v)

theorem rhsRows_weight (hd : d.Rep S) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) :
    ((rhsRows S d r v i).map Dot.realRowWeight).sum = (rhsParams S d r v i).weight := by
  unfold rhsRows
  rw [List.map_ofFn,List.sum_ofFn]
  change ∑ k : Fin (d.rowLen (d.coord i)), |d.rowVal (d.coord i) k| *
      (1 + |v (d.rowCol (d.coord i) k)|) = ∑ j, |S.M (d.coord i) j| * (1 + |v j|)
  rw [← sum_rowAbs_eq S d hd (d.coord i) (fun j => 1 + |v j|)]
  apply sum_congr rfl
  intro k _
  have hval := hd.2.2.2.2.1 (d.coord i) k
  rw [hval.1,hval.2]

/-- Combine the sparse arithmetic result and the two original barrier
coefficients with the constant term. This is itself finite arithmetic. -/
def responseCoeffs (F0 B h : Parts) (z : Parts × Parts) : Coeffs :=
  (add F0 B,B,z.1,h,z.2)

/-- The computed rate and right side give the coefficient - error premise
of the finite scalar root. This theorem retains the original F(0),
barrier coefficient and common step - size approximations. -/
theorem responseCoeffs_round (a : ScalarData S) (hd : d.Rep S)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (i : Fin S.q)
    {x : LocalInput} {q ed ew M D e : ℝ}
    (h : (rhsParams S d r v i).Approx (prepare x) q ed ew M D)
    {F0 B hGrid : Parts} (hF0 : |value x.2.1 F0 - S.F 0 (d.coord i)| ≤ q)
    (hB : |value x.2.1 B - a.B (d.coord i)| ≤ q) (hh : |value x.2.1 hGrid - a.h| ≤ q)
    (he : 2 * q ≤ e) (hR : q + PriceParams.rateError q ew ≤ e)
    (hρ : PriceParams.exponentError q ed ew M D ≤ e) :
    (a.gridParams r v i d).Rounded x.2.1 (responseCoeffs F0 B hGrid (responseData x)) e := by
  have hq : q ≤ e := by linarith [h.q_nonneg]
  refine ⟨?_,hB.trans hq,?_,hh.trans hq,?_⟩
  · change |value x.2.1 (add F0 B) - (S.F 0 (d.coord i) + a.B (d.coord i))| ≤ e
    rw [value_add,show value x.2.1 F0 + value x.2.1 B - (S.F 0 (d.coord i) + a.B (d.coord i)) =
      (value x.2.1 F0 - S.F 0 (d.coord i)) + (value x.2.1 B - a.B (d.coord i)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add hF0 hB)).trans (by linarith)
  · have hrate := h.rate_grid_error
    rw [rhsParams_rate hd] at hrate
    exact hrate.trans hR
  · have hrhs := h.rhs_error
    rw [rhsParams_eq hd] at hrhs
    exact hrhs.trans hρ

/-- The exact one - coordinate post - response price correction. -/
noncomputable def correctionParams (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q) (r' : Fin S.N → ℝ)
    (j : Fin S.p) : CorrectionParams :=
  ⟨v j,S.M (d.coord i) j,r (d.coord i),r' (d.coord i),S.blockRate r v i⟩

theorem correctionParams_eq (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (i : Fin S.q) {r' : Fin S.N → ℝ} (hoff : ∀ c, S.blk c ≠ i → r' c = r c)
    (j : Fin S.p) :
    (correctionParams S d r v i r' j).result = (S.blockStep r v i r').2 j := by
  unfold CorrectionParams.result CorrectionParams.exponent CorrectionParams.numerator
    blockStep correctionParams
  congr 1
  have hsum : ∑ c, S.M c j * (r' c - r c) =
      S.M (d.coord i) j * (r' (d.coord i) - r (d.coord i)) := by
    rw [sum_eq_single (d.coord i)]
    · intro c _ hc
      have hb : S.blk c ≠ i := by
        intro hb
        exact hc (hsingle_coord S d hd i c (hb.trans (hd.1 i).symm))
      rw [hoff c hb,sub_self,mul_zero]
    · simp
  rw [hsum]

/-- Actual corrected price error, relative to the exact price correction
at the approximate primal block response already selected. -/
theorem correction_approx (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (i : Fin S.q) {r' : Fin S.N → ℝ} (hoff : ∀ c, S.blk c ≠ i → r' c = r c) (j : Fin S.p)
    {x : CorrectionInput} {q M : ℝ}
    (h : (correctionParams S d r v i r' j).Approx x q M)
    (he : CorrectionParams.exponentError q M ≤ 1 / 4)
    (hc : 2 * (1 + |(S.blockStep r v i r').2 j|) ≤ (x.2.1 : ℝ)) :
    |value x.1 (correctPrice x) - (S.blockStep r v i r').2 j| ≤
      2 * (1 + |(S.blockStep r v i r').2 j|) * CorrectionParams.exponentError q M := by
  rw [← correctionParams_eq hd i hoff] at hc ⊢
  exact CorrectionParams.correct_price_approx h he hc

end BlockFlow.Rbcd.ScalarData
