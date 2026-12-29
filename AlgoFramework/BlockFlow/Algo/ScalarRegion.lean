import BlockFlow.Algo.AttemptRegion
import BlockFlow.Rbcd.Scalar.Regularity
import BlockFlow.Rbcd.Scalar.Response

/-!
# P12b: instantiate the attempt-region contract for scalar barriers

The lower-layer estimates supply explicit caps. The leading trial bound
uses `U`, the row-sum bound, and `μ`; the barrier coefficients enter only
through the local response and accuracy caps. `Y`, the residual radius and
its Lipschitz constant are chosen before the solver accuracy is chosen.
-/

namespace BlockFlow.Algo

open BlockFlow.Rbcd BlockFlow.Impl Finset

/-- Discharge all local-response and regularity hypotheses of one attempt
from the rational barrier form and initial data bounds. -/
theorem attemptRegion_of_scalar {S : SaddleSystem} (a : ScalarData S)
    (d : SysData ℝ S.N S.p S.q) (hd : d.Rep S)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hsol : S.IsSolution rs vs)
    {U s Rmax Bcut Bmin Bmax ε : ℝ} (hu : Budget.Initial S rs vs U)
    (hs : ∀ c, ∑ j, |S.M c j| ≤ s) (hs0 : 0 ≤ s)
    (hb : a.Bounds Bmin Bmax) (hRmax : 0 ≤ Rmax) (hε : 0 < ε)
    (hRle : ∀ r v, S.Dom r → (∑ c, |r c|) + ∑ j, |v j| < Bcut →
      ∀ i, S.blockRate r v i ≤ Rmax)
    (resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i)) :
    AttemptRegion S d rs resp Bcut (a.priceBound Bcut) ε (a.lipschitz U s Bmin Bmax)
      (a.radius U s Bmin Bmax) (ScalarData.upCap Bcut)
      (ScalarData.downCap Bcut U Rmax Bmin Bmax) (a.bisCap Bcut U Rmax Bmin Bmax ε) := by
  have hf (c : Fin S.N) : |S.F 0 c| ≤ U :=
    (single_le_sum (f := fun d => |S.F 0 d|)
      (fun _ _ => abs_nonneg _) (mem_univ c)).trans hu.primal
  have controls (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (hr : S.Dom r)
      (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (i : Fin S.q) :
      let r' := respFun S d (ScalarData.upCap Bcut) (ScalarData.downCap Bcut U Rmax Bmin Bmax)
        (a.bisCap Bcut U Rmax Bmin Bmax ε) r v i
      S.Dom r' ∧
        (∀ c, |resp r v i c| ≤ a.priceBound Bcut ∧ |r' c| ≤ a.priceBound Bcut ∧
          ∀ j, |(S.blockStep r v i (resp r v i)).2 j| ≤ a.priceBound Bcut ∧
            |(S.blockStep r v i r').2 j| ≤ a.priceBound Bcut) ∧
        ∑ c with S.blk c = i, |r' c - resp r v i c| ≤ ε := by
    intro r'
    have ha := a.response_approx hd hb hRmax hε hf hr hreg i (hRle r v hr hreg i)
    dsimp only at ha
    have he := a.exact_norm hr hreg (resp r v) (hresp r v hr) i
    have hc := a.close_coord hd hε (hresp r v hr i) ha.1 he.1 ha.2
    have hca : |r' (d.coord i) - resp r v i (d.coord i)| ≤ 1 := hc.trans (min_le_right _ _)
    have hcp : ∑ c with S.blk c = i, |r' c - resp r v i c| ≤ ε := by
      rw [rep_blk_filter_eq_singleton S d hd i, sum_singleton]
      exact hc.trans (min_le_left _ _)
    have hp := a.approx_price_bound hd (hresp r v hr i) ha.1 hca he.2
    have hY := a.responseBound_le_priceBound Bcut
    exact ⟨ha.1.1, fun c => ⟨(he.1 c).trans hY, (ha.2 c).trans hY,
      fun j => ⟨(he.2 j).trans hY, hp j⟩⟩, hcp⟩
  refine ⟨(a.responseBound_cover Bcut).trans (a.responseBound_le_priceBound Bcut),
    a.radius_pos hu.one_le hs0 hb, a.lipschitz_nonneg hb,
    fun r v hr hreg i => (controls r v hr hreg i).1,
    fun r v hr hreg i => (controls r v hr hreg i).2.1,
    fun r v hr hreg i => (controls r v hr hreg i).2.2, ?_⟩
  intro r _ hnear
  exact (a.neighborhood hsol hu hs hs0 hb hnear).2

end BlockFlow.Algo
