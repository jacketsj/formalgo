import BlockFlow.Rbcd.Scalar.Response

/-! The original scalar region estimates apply to every certified
finite root, independently of the particular bisection implementation. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow BlockFlow.Impl Finset SaddleSystem
variable {S : SaddleSystem} (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}

/-- The root residual and magnitude contract gives the original local
response error and both price caps. -/
theorem grid_response_region (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {Bcut ε : ℝ} (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (hε : 0 < ε)
    (resp resp' : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (hresp' : ∀ i, S.IsApproxBlockResponse r v i (a.rootError Bcut ε) (resp' i))
    (hb' : ∀ i c, |resp' i c| ≤ a.responseBound Bcut) :
    (∀ i c, |resp i c| ≤ a.priceBound Bcut) ∧
    (∀ i c, |resp' i c| ≤ a.priceBound Bcut) ∧
    (∀ i j, |(S.blockStep r v i (resp i)).2 j| ≤ a.priceBound Bcut) ∧
    (∀ i j, |(S.blockStep r v i (resp' i)).2 j| ≤ a.priceBound Bcut) ∧
    (∀ i, ∑ c with S.blk c=i, |resp' i c-resp i c| ≤ ε) := by
  have he := a.exact_norm hr hreg resp hresp
  have hclose (i : Fin S.q) := a.close_coord hd hε (hresp i) (hresp' i) (he i).1 (hb' i)
  have hY := a.responseBound_le_priceBound Bcut
  refine ⟨fun i c => ((he i).1 c).trans hY,fun i c => (hb' i c).trans hY,
    fun i j => ((he i).2 j).trans hY,?_,?_⟩
  · intro i j
    exact a.approx_price_bound hd (hresp i) (hresp' i) ((hclose i).trans (min_le_right _ _))
      (he i).2 j
  · intro i
    rw [rep_blk_filter_eq_singleton S d hd i,sum_singleton]
    exact (hclose i).trans (min_le_left _ _)

/-- The price-only option is independent of the chosen approximate
block response, and fits the same region bound. -/
theorem grid_price_option_bound {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} {Bcut : ℝ}
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse r v i (resp i))
    (j l : Fin S.p) : |(S.priceStep r v j).2 l| ≤ a.responseBound Bcut := by
  have hn := S.norm_after_option hr resp hresp (Fin.castAdd S.q j)
  simp only [optStep,Fin.addCases_left] at hn
  have hM : 7 * (S.N + S.p + Bcut) ≤ a.responseBound Bcut :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hl := single_le_sum (f := fun l => |(S.priceStep r v j).2 l|) (fun _ _ => abs_nonneg _)
    (mem_univ l)
  have hn0 : 0 ≤ ∑ c, |(S.priceStep r v j).1 c| := by positivity
  linarith

end BlockFlow.Rbcd.ScalarData
