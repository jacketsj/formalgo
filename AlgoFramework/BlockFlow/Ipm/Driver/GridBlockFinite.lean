import BlockFlow.Ipm.Driver.GridBlockEncoding
import BlockFlow.Ipm.Driver.GridPriceStep
import BlockFlow.Rbcd.Scalar.GridSampler.CacheUpdate

/-! Actual finite local outputs on the decoded current state. The root
and represented rate come from the same internally generated scalar
coefficient row; finite corrected prices consume that represented rate.
Only original support entries are written. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Impl Engine.FixedGrid Engine.FixedGrid.Price Finset

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- One block call's decoded approximate root response. -/
noncomputable def finiteResponse (d : SysData ℝ S.N S.p S.q) (n : Nat)
    (r : Fin S.N → Parts) (i : Fin S.q) (y : Parts) : Fin S.N → ℝ :=
  Function.update (fun c => value n (r c)) (d.coord i) (value n y)

/-- Finite correction input for an original supported matrix entry. -/
noncomputable def finiteCorrection (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (r : Fin S.N → Parts) (v : Fin S.p → Parts) (i : Fin S.q)
    (y rate : Parts) (j : Fin S.p) : CorrectionInput :=
  (n,blockPriceCap R k,BlockData.clip (blockNumeratorCap R k g) (v j),
    truncateReal n (S.M (d.coord i) j),r (d.coord i),y,rate)

/-- A sparse block correction writes only the original support. -/
noncomputable def finiteBlockPrice (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (r : Fin S.N → Parts) (v : Fin S.p → Parts) (i : Fin S.q)
    (y rate : Parts) (j : Fin S.p) : Parts :=
  if S.M (d.coord i) j = 0 then v j else correctPrice (finiteCorrection S d R k g n r v i y rate j)

/-- The represented scalar rate stored in the internally generated
coefficient row. -/
def finiteBlockRate (x : BlockSolve.Input) : Parts := (BlockSolve.rootInput x).2.1.2.2.1

theorem finiteBlockRate_approx (a : ScalarData S) {R : ℝ} {k n : Nat} (hR : 2≤R)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {i : Fin S.q} {x : BlockSolve.Input}
    (hn : (BlockSolve.rootInput x).1=n)
    (h : (a.gridParams r v i d).Rounded (BlockSolve.rootInput x).1 (BlockSolve.rootInput x).2.1
      (blockCoeffsError R k)) :
    |value n (finiteBlockRate x)-S.blockRate r v i| ≤ scalarGridError R k := by
  have h' := h.R
  change |value (BlockSolve.rootInput x).1 (finiteBlockRate x)-S.blockRate r v i| ≤ _ at h'
  rw [hn] at h'
  exact h'.trans (blockGrid_budget hR k).1

/-- Every computed corrected price fits the uniform finite-price
error. Off-support coordinates remain exactly unchanged. -/
theorem finiteBlockPrice_approx (hd : d.Rep S) {R : ℝ} {k g n : Nat} (hR : 2≤R)
    (hgrid : blockGridMin R k≤n) (hgu : n≤BlockFlow.Ipm.GridTrim.gridAt R g)
    (r : Fin S.N → Parts) (v : Fin S.p → Parts) (hc : ∀ j, canonical (v j)) (i : Fin S.q)
    (y rate : Parts) (hr : |value n (r (d.coord i))| ≤ blockMagnitude R k)
    (hv : ∀ j, |value n (v j)| ≤ blockMagnitude R k) (hy : |value n y| ≤ blockMagnitude R k)
    (hRate : |value n rate-S.blockRate (fun c => value n (r c)) (fun j => value n (v j)) i| ≤ scalarGridError R k)
    (hPrice : ∀ j, |(S.blockStep (fun c => value n (r c)) (fun j => value n (v j)) i
      (finiteResponse d n r i y)).2 j| ≤ blockMagnitude R k) (j : Fin S.p) :
    |value n (finiteBlockPrice S d R k g n r v i y rate j) -
      (S.blockStep (fun c => value n (r c)) (fun j => value n (v j)) i (finiteResponse d n r i y)).2 j| ≤
        priceGridError R k := by
  let rv := fun c => value n (r c)
  let vv := fun j => value n (v j)
  let ra := finiteResponse d n r i y
  have hn := (BlockFlow.Ipm.GridTrim.gridAt_pos R _).trans_le hgrid
  have hoff (c : Fin S.N) (h : S.blk c ≠ i) : ra c = rv c := by
    have hc' : c ≠ d.coord i := fun he => h (he ▸ hd.1 i)
    unfold ra finiteResponse
    exact Function.update_of_ne hc' _ _
  unfold finiteBlockPrice
  split
  · rename_i hz
    have heq : (S.blockStep rv vv i ra).2 j = vv j := by
      rw [← correctionParams_eq hd i hoff j]
      unfold CorrectionParams.result CorrectionParams.exponent CorrectionParams.numerator correctionParams
      simp [hz,Hinv_H]
    change |vv j-(S.blockStep rv vv i ra).2 j| ≤ _
    rw [heq,sub_self,abs_zero]
    exact (priceGrid_bounds hR k).2.2.2.2.1
  · have hclip := blockClip_eq hR hn hgu (hc j) (hv j)
    let x := finiteCorrection S d R k g n r v i y rate j
    have hApprox : (correctionParams S d rv vv i ra j).Approx x (scalarGridError R k) (blockMagnitude R k) := by
      unfold x finiteCorrection
      rw [hclip]
      exact gridCorrection_input hd hR i ra j hgrid rfl
        ((truncateReal_bound hn _).2.le.trans (blockGridError_of_scale hR hgrid)) rfl
        (by simp [ra,finiteResponse]) hRate
        ⟨(entry_abs_le_one S _ _).trans (blockMagnitude_ge hR k),hr,by simpa [ra,finiteResponse] using hy⟩
    exact gridCorrection_error hd hR i ra j hoff hApprox (hPrice j) (by rfl)

/-- Actual finite cached price prediction at the same static data and
same decoded state. -/
noncomputable def finitePredInput (S : SaddleSystem) (R : ℝ) (k n : Nat)
    (r : Fin S.N → Parts) (v : Fin S.p → Parts) (j : Fin S.p) : CachedInput :=
  (blockPriceCap R k,(n,v j,truncateReal n (S.g j),truncateReal n S.mu),finiteColumnCache S n r j)

theorem finitePredict_approx (hd : d.Rep S) {R : ℝ} {k n : Nat} (hR : 2≤R)
    (hgrid : blockGridMin R k≤n) (r : Fin S.N → Parts) (v : Fin S.p → Parts)
    (hr : ∀ c, |value n (r c)| ≤ blockMagnitude R k) (hv : ∀ j, |value n (v j)| ≤ blockMagnitude R k)
    (hg : ∀ j, |S.g j| ≤ blockMagnitude R k) (hN : (S.N : ℝ)≤blockMagnitude R k)
    (hpred : ∀ j, |S.predict (fun c => value n (r c)) (fun j => value n (v j)) j| ≤ blockMagnitude R k)
    (j : Fin S.p) :
    |value n (cachedPredict (finitePredInput S R k n r v j)) -
      S.predict (fun c => value n (r c)) (fun j => value n (v j)) j| ≤ priceGridError R k := by
  have hn := (BlockFlow.Ipm.GridTrim.gridAt_pos R _).trans_le hgrid
  have h := finiteCached_approx hd hn (blockGridError_of_scale hR hgrid) (blockMagnitude_ge hR k)
    (blockGrid_budget hR k).2.2.2.1 hN r v hr hv hg j (blockPriceCap R k)
  exact gridPrediction_error hR j h (hpred j) (by rfl)

end BlockFlow.Ipm.Driver
