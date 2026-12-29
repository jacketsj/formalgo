import BlockFlow.Ipm.Driver.GridSamplerBudget
import BlockFlow.Ipm.Driver.GridPriceStep
import BlockFlow.Rbcd.Scalar.GridResponseRegion
import BlockFlow.Rbcd.Budget.Rate

/-! Drift of a single decoded finite update. The selector uses the
rounded static magnitudes and rounded-up cap. The response provider
has the original approximate root contract and the price provider
has the finite correction/prediction error. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Impl
open BlockFlow.Rbcd.Budget BlockFlow.Rbcd.SaddleSystem Finset
open Engine.Independent Engine.Stochastic

variable {S : SaddleSystem}

/-- The ideal decoded local update. Actual finite calls may provide
these response and price values on demand. The idle branch keeps both
vectors unchanged. -/
noncomputable def gridStep (S : SaddleSystem) {Ω : Type}
    (sel : Ω → Option (Fin (S.p + S.q))) (resp' : Fin S.q → Fin S.N → ℝ)
    (rounded : Fin (S.p + S.q) → Fin S.p → ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (x : Ω) : (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  match sel x with
  | none => (r,v)
  | some k => ((S.optStep resp' r v k).1,rounded k)

/-- Local domain preservation follows from the approximate-response
contract and the fact that a price-only step retains the primal. -/
theorem gridStep_dom {Ω : Type} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hr : S.Dom r) (sel : Ω → Option (Fin (S.p + S.q))) (resp' : Fin S.q → Fin S.N → ℝ)
    (rounded : Fin (S.p + S.q) → Fin S.p → ℝ) (hd : ∀ i, S.Dom (resp' i)) (x : Ω) :
    S.Dom (gridStep S sel resp' rounded r v x).1 := by
  unfold gridStep
  split
  · exact hr
  · rename_i k _
    refine Fin.addCases (motive := fun k => S.Dom (S.optStep resp' r v k).1) ?_ ?_ k
    · intro j; simpa only [optStep,Fin.addCases_left,priceStep] using hr
    · intro i; simpa only [optStep,Fin.addCases_right,blockStep] using hd i

/-- One step's sampling error coefficient follows from the rounded
count law. The original draw size contributes `numerator / D`; the
extra normalized count error uses the separate grid budget. -/
private theorem count_noise_le {R U : ℝ} {k D L : Nat} (hR : 2 ≤ R) (hD : 0 < D)
    (hU : 0 ≤ U) (hUM : U ≤ blockMagnitude R k)
    (hp : (S.p : ℝ) ≤ blockMagnitude R k) (hq : (S.q : ℝ) ≤ blockMagnitude R k) :
    (((D+1 : ℝ)*(L+2) + (D : ℝ)^2*(gridRateError R k+blockGridError R k)) /
      (D : ℝ)^2) * ((S.p+S.q : ℝ) * (2*(2048*U)^2)) ≤
      numerator U S.p S.q L / D + gridSamplerError R k := by
  let C := (S.p+S.q : ℝ) * (2*(2048*U)^2)
  let e := gridRateError R k + blockGridError R k
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hC : 0 ≤ C := by unfold C; positivity
  have h1 : ((D+1 : ℝ)*(L+2)/(D : ℝ)^2)*C ≤ numerator U S.p S.q L / D := by
    calc
      _ ≤ (2*D*(L+2)/(D : ℝ)^2)*C := by
        gcongr
        linarith
      _ = _ := by unfold C numerator; field_simp; ring
  have h2 : e*C ≤ gridSamplerError R k := by
    have hh := gridSamplerError_bound (S := S) hR hU hUM hp hq
    unfold e C
    linarith only [hh,show (gridRateError R k+blockGridError R k) *
      ((S.p+S.q : ℝ)*(2*(2048*U)^2)) =
      (gridRateError R k+blockGridError R k)*(S.p+S.q : ℝ)*(2*(2048*U)^2) by ring]
  change (((D+1 : ℝ)*(L+2) + (D : ℝ)^2*e)/(D : ℝ)^2)*C ≤ _
  rw [add_div,add_mul,show (D : ℝ)^2*e/(D : ℝ)^2 = e by field_simp]
  exact add_le_add h1 h2

/-- The rounded local transition satisfies the original drift with two
explicit additional terms. The response and price tolerances are
relative to the exact system evaluated at the decoded current state. -/
theorem grid_step_drift (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {R U s ε : ℝ} {k D L : Nat} [NeZero D] (hR : 2 ≤ R)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs) (hu : Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s) (hε : 0 < ε)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : S.Dom r)
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U)
    (hM : a.priceBound (cutoff U) ≤ blockMagnitude R k) (hq : (S.q : ℝ) ≤ blockMagnitude R k)
    (mag : S.SamplingMagnitudes) (hmag : mag.Accurate (blockGridError R k))
    {Bgrid : ℝ} (hBgrid : rate U s ≤ Bgrid) (hBer : Bgrid-rate U s ≤ blockGridError R k)
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L)
    (resp resp' : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (hresp' : ∀ i, S.IsApproxBlockResponse r v i (a.rootError (cutoff U) ε) (resp' i))
    (hb' : ∀ i c, |resp' i c| ≤ a.responseBound (cutoff U))
    (rounded : Fin (S.p + S.q) → Fin S.p → ℝ)
    (hprice : ∀ l j, |rounded l j - (S.optStep resp' r v l).2 j| ≤ priceGridError R k) :
    let step := gridStep S (mag.system.sel2 Bgrid D r v) resp' rounded r v
    ∑ x, ((Law.uniform (Fin D × Fin D)).mass x : ℝ) * S.lyap rs vs (step x).1 (step x).2 ≤
      (1-S.mu/rate U s)*S.lyap rs vs r v +
      (numerator U S.p S.q L / D + lam (a.priceBound (cutoff U)) s * ε +
        gridSamplerError R k + priceLyapError R k) := by
  classical
  let Y := a.priceBound (cutoff U)
  let M := blockMagnitude R k
  let q := blockGridError R k
  let δ := (D+1 : ℝ)*(L+2) + (D : ℝ)^2*(gridRateError R k+q)
  let sel : Fin D × Fin D → Option (Fin (S.p + S.q)) := mag.system.sel2 Bgrid D r v
  let ideal (x : Fin D × Fin D) := match sel x with
    | none => (r,v)
    | some l => S.optStep resp' r v l
  let e := priceLyapError R k
  intro step
  have hU0 : 0 ≤ U := by linarith [hu.one_le]
  have hcover : cutoff U ≤ Y := (a.responseBound_cover _).trans (a.responseBound_le_priceBound _)
  have hUY : U ≤ Y := by unfold cutoff at hcover; linarith
  have hUM := hUY.trans hM
  have hY0 : 0 ≤ Y := hU0.trans hUY
  have hN : (S.N : ℝ) ≤ M := (show (S.N : ℝ) ≤ U by linarith [hu.dim,Nat.cast_nonneg (α := ℝ) S.p]).trans hUM
  have hp : (S.p : ℝ) ≤ M := (show (S.p : ℝ) ≤ U by linarith [hu.dim,Nat.cast_nonneg (α := ℝ) S.N]).trans hUM
  have hcoord {n m : Nat} {x : Fin n → ℝ} {y : Fin m → ℝ}
      (hn : (∑ i, |x i|) + ∑ j, |y j| ≤ cutoff U) (i : Fin n) : |x i| ≤ Y := by
    have h := single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have hn0 : 0 ≤ ∑ j, |y j| := by positivity
    linarith
  have hrY (c : Fin S.N) := hcoord hreg.le c
  have hvY (j : Fin S.p) := hcoord (by rw [add_comm]; exact hreg.le :
    (∑ j, |v j|) + ∑ c, |r c| ≤ cutoff U) j
  have hsolNorm : (∑ c, |rs c|) + ∑ j, |vs j| ≤ cutoff U := hu.norm.trans (by unfold cutoff; linarith)
  have hrsY (c : Fin S.N) := hcoord hsolNorm c
  have hvsY (j : Fin S.p) := hcoord (by rw [add_comm]; exact hsolNorm :
    (∑ j, |vs j|) + ∑ c, |rs c| ≤ cutoff U) j
  have hK : ∀ i, (S.blockDim i : ℝ) ≤ 1 := by
    intro i
    simp [blockDim,rep_blk_filter_eq_singleton S d hd i]
  have htot : S.totalRate r v ≤ rate U s := by
    have hr' : ∑ c, |r c| ≤ cutoff U := le_trans (le_add_of_nonneg_right (by positivity)) hreg.le
    have hv' : ∑ j, |v j| ≤ cutoff U := le_trans (le_add_of_nonneg_left (by positivity)) hreg.le
    exact (S.totalRate_le hs hs0 hK r v).trans (le_trans (by gcongr) (hu.rate_bound hs0))
  have hB0 := rate_ge_one hu.one_le hs0
  have hq0 : 0 ≤ q := div_nonneg zero_le_one (pow_nonneg (by linarith [le_dyadicScale R]) _)
  have hδ : 0 ≤ δ := by
    change 0 ≤ (D+1 : ℝ)*(L+2) + (D : ℝ)^2*(1024*M^4*q+q)
    positivity
  have hsel := mag.count_error hB0 hBgrid hBer r v htot hL
    (D := D) (fun l => mag.optWeight_error hq0 (blockMagnitude_ge hR k) hmag hN hp hq
      (fun c => (hrY c).trans hM) (fun j => (hvY j).trans hM) l)
  have hregion := a.grid_response_region hd hr hreg hε resp resp' hresp hresp' hb'
  have hcount : ∀ l, |((univ.filter fun x : Fin D × Fin D => sel x = some l).card : ℝ) -
      (Fintype.card (Fin D × Fin D) : ℝ) * S.optWeight r v l / rate U s| ≤ δ := by
    intro l
    simpa only [sel,δ,gridRateError,q,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using hsel l
  have hdrift := S.drift_general hr hsol resp resp' hresp (fun i => (hresp' i).2.1)
    hY0 hs0 hs hrsY hvsY hregion.1 hregion.2.1 hregion.2.2.1 hregion.2.2.2.1 hregion.2.2.2.2 hε.le
    (by linarith : 0 < rate U s) htot sel hδ hcount
  have hsum := grid_options_bound hu hr hreg resp hresp
  have hscale : (δ / Fintype.card (Fin D × Fin D)) *
      (∑ l, (S.lyap rs vs (S.optStep resp r v l).1 (S.optStep resp r v l).2 + S.lyap rs vs r v)) ≤
      numerator U S.p S.q L / D + gridSamplerError R k := by
    have hd0 : 0 ≤ δ / (Fintype.card (Fin D × Fin D) : ℝ) := div_nonneg hδ (by positivity)
    refine (mul_le_mul_of_nonneg_left hsum hd0).trans ?_
    simpa only [δ,q,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using
      (count_noise_le (S := S) (L := L) hR (NeZero.pos D) hU0 hUM hp hq)
  have hround (x : Fin D × Fin D) : S.lyap rs vs (step x).1 (step x).2 ≤
      S.lyap rs vs (ideal x).1 (ideal x).2 + e := by
    cases hselx : sel x with
    | none =>
      change S.lyap rs vs (gridStep S sel resp' rounded r v x).1
        (gridStep S sel resp' rounded r v x).2 ≤ S.lyap rs vs (ideal x).1 (ideal x).2 + e
      simp only [gridStep,hselx,ideal]
      have hE : 0 ≤ e := mul_nonneg (mul_nonneg (by norm_num)
        (pow_nonneg (zero_le_one.trans (blockMagnitude_ge hR k)) 5)) (priceGrid_bounds hR k).1
      linarith
    | some l =>
      have hv' (j : Fin S.p) : |(S.optStep resp' r v l).2 j| ≤ M := by
        refine Fin.addCases (motive := fun l => |(S.optStep resp' r v l).2 j| ≤ M) ?_ ?_ l
        · intro l
          simp only [optStep,Fin.addCases_left]
          exact (a.grid_price_option_bound hr hreg resp hresp l j).trans
            ((a.responseBound_le_priceBound _).trans hM)
        · intro i
          simp only [optStep,Fin.addCases_right]
          exact (hregion.2.2.2.1 i j).trans hM
      have hpert := gridPrice_lyap hR (rs := rs) (r' := (S.optStep resp' r v l).1)
        hp (fun j => (hvsY j).trans hM) hv' (hprice l)
      change S.lyap rs vs (gridStep S sel resp' rounded r v x).1
        (gridStep S sel resp' rounded r v x).2 ≤ S.lyap rs vs (ideal x).1 (ideal x).2 + e
      simp only [gridStep,hselx,ideal]
      linarith [(abs_le.mp hpert).2]
  have hbase : ∑ x, ((Law.uniform (Fin D × Fin D)).mass x : ℝ) * S.lyap rs vs (ideal x).1 (ideal x).2 ≤
      (1-S.mu/rate U s)*S.lyap rs vs r v +
      numerator U S.p S.q L / D + lam Y s*ε + gridSamplerError R k := by
    simp only [ideal]
    exact hdrift.trans (by linarith only [hscale])
  have hf := uniform_drift_add hround hbase
  linarith

end BlockFlow.Ipm.Driver
