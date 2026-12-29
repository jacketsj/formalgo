import BlockFlow.Ipm.Nonlinear.Words.Runtime.FinalCheck
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Provider
import BlockFlow.Impl.Finite.ResidualError

/-! # Cached final price residuals
The residual checker receives ordinary-grid signed numerators. The
existing residual kernel evaluates on the squared grid, using the
retained exact signed dot, then one signed truncation converts back
to the checker's grid. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite BlockFlow.Rbcd.Budget
open BlockFlow.Gen Finset

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

/-- Convert a signed squared-grid numerator to the ordinary grid. -/
def downGrid (n : ℕ) (p : Parts) : Parts := trunc n (FixedGrid.normalize p)

-- Sketch: normalize the signed numerator before division, apply the
-- existing one-numerator-unit truncation bound, and decode at n.
theorem downGrid_error {n : ℕ} (hn : 0<n) (p : Parts) :
    |value n (downGrid n p)-Residual.squaredValue n p| < 1/(n:ℝ) := by
  have h := trunc_error (FixedGrid.normalize p) n (normalize_canonical p) hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [raw_normalize] at h
  change |value n (downGrid n p)-value (n*n) p|<_
  unfold downGrid value
  push_cast
  rw [show raw p/((n:ℝ)*n) = (raw p/(n:ℝ))/(n:ℝ) by ring,← sub_div,abs_div,abs_of_pos hnR]
  exact div_lt_div_of_pos_right h hnR

/-- Use the same static price column and retained dynamic cache as the
price-only update. The residual's threshold argument is unused. -/
def PriceTable.residualInput (p : PriceTable) (n : ℕ) (z : Mutable) (j : ℕ) :
    Residual.PriceInput :=
  let c := Storage.read p.2.2 j
  let w := Storage.read z.1.2.1 j
  (n,p.2.1,c.1,w.1,w.2.1,0)

def PriceTable.residual (p : PriceTable) (n : ℕ) (z : Mutable) (j : ℕ) : Parts :=
  downGrid n (Residual.priceRaw (p.residualInput n z j))

def PriceTable.residuals (p : PriceTable) (n : ℕ) (z : Mutable) : List Parts :=
  (List.range p.2.2.length).map (p.residual n z)

-- Sketch: the signed cache dot has error bounded by the primal
-- one-norm times the entry truncation error. Add the offset error,
-- the existing regularizer product error and the final grid conversion.
theorem PriceTable.residual_error {q : Precision t} {n : ℕ} (hn : 0<n)
    {p : PriceTable} (hp : p.Rep t n) {z : Mutable} (hc : CacheRep q n z)
    (hl : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U)
    (j : Fin S.p) :
    |value n (p.residual n z j.val)-S.priceResidual (observe S n z).1 (observe S n z).2 j| ≤
      6*q.M*(1/(n:ℝ)) := by
  let r := (observe S n z).1
  let v := (observe S n z).2
  let w := Storage.read z.1.2.1 j.val
  let δ := 1/(n:ℝ)
  have hδ : 0≤δ := by unfold δ; positivity
  have hM : 1≤q.M := by
    have h := q.cover
    unfold cutoff at h
    linarith [t.initial.one_le]
  have hr : ∑ c, |r c|≤q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hl
    linarith [q.cover,show 0≤∑ j, |v j| from sum_nonneg fun _ _ => abs_nonneg _]
  have hv : |v j|≤q.M := by
    change (∑ c, |r c|)+(∑ j, |v j|)<cutoff t.U at hl
    have hv : ∑ j, |v j|≤q.M := by
      linarith [q.cover,show 0≤∑ c, |r c| from sum_nonneg fun _ _ => abs_nonneg _]
    exact (single_le_sum (fun _ _=>abs_nonneg _) (mem_univ j)).trans hv
  have hdot := signed_cache_error j (hc.dot j) hδ hr
    (fun c => (truncateReal_bound hn (S.M c j)).2.le)
  have hsq : Residual.squaredValue n w.2.1=Dot.dotValue n w.2 := by
    unfold Residual.squaredValue Dot.dotValue value
    push_cast
    rw [pow_two]
  have hμ : |S.mu|≤1 := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one
  have hreg := muH_grid_error hn hM hμ w.1 hv
  have hg := (truncateReal_bound hn (S.g j)).2.le
  have hraw : Residual.squaredValue n (Residual.priceRaw (p.residualInput n z j.val)) =
      value n (truncateReal n (S.g j))+Dot.dotValue n w.2+
        value n (truncateReal n S.mu)*value n (Dyadic.forward n w.1) := by
    change Residual.squaredValue (p.residualInput n z j.val).1 (Residual.priceRaw (p.residualInput n z j.val))=_
    rw [Residual.priceRaw_value (x:=p.residualInput n z j.val) hn]
    unfold PriceTable.residualInput
    rw [hp.column j,hp.mu]
    change _ + Residual.squaredValue n w.2.1 + _=_
    rw [hsq]
    rfl
  let y := Residual.priceRaw (p.residualInput n z j.val)
  have he : |Residual.squaredValue n y-S.priceResidual r v j|≤δ+q.M*δ+3*q.M*δ := by
    change |Residual.squaredValue n (Residual.priceRaw (p.residualInput n z j.val))-
      S.priceResidual r v j|≤_
    rw [hraw]
    unfold priceResidual
    change |value n (truncateReal n (S.g j))+Dot.dotValue n w.2+
       value n (truncateReal n S.mu)*value n (Dyadic.forward n w.1)-
       (S.g j+S.MT r j+S.mu*BlockFlow.H (value n w.1))|≤_
    rw [show value n (truncateReal n (S.g j))+Dot.dotValue n w.2+
      value n (truncateReal n S.mu)*value n (Dyadic.forward n w.1)-
       (S.g j+S.MT r j+S.mu*BlockFlow.H (value n w.1)) =
       (value n (truncateReal n (S.g j))-S.g j)+(Dot.dotValue n w.2-S.MT r j)+
       (value n (truncateReal n S.mu)*value n (Dyadic.forward n w.1)-S.mu*BlockFlow.H (value n w.1)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hg hdot) hreg)
  change |value n (downGrid n y)-S.priceResidual r v j|≤_
  refine ((abs_sub_le _ (Residual.squaredValue n y) _).trans
    (add_le_add (downGrid_error hn y).le he)).trans ?_
  have hδM : δ≤q.M*δ := by simpa using mul_le_mul_of_nonneg_right hM hδ
  change δ+(δ+q.M*δ+3*q.M*δ)≤6*q.M*δ
  linarith

/-- A single extra precision bound funds every final price row. -/
noncomputable def _root_.BlockFlow.Ipm.Nonlinear.Cap.Stored.Trial.priceResidualBits
    (t : Trial S D K) : ℕ :=
  scaleBits (6*t.magnitude/FinalCheck.toleranceHalf t)

theorem price_residual_budget_grid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (hp : 2^t.priceResidualBits≤n) :
    6*(t.grid n hs).M*(1/(n:ℝ))≤FinalCheck.toleranceHalf t := by
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n from Nat.one_le_two_pow.trans hs)
  have htol : 0<FinalCheck.toleranceHalf t := by
    unfold FinalCheck.toleranceHalf slack
    have := t.budget.target
    have := t.region.lip_nonneg
    have := t.hs
    positivity
  have h := (le_dyadicScale (6*t.magnitude/FinalCheck.toleranceHalf t)).trans (by
    change (2:ℝ)^t.priceResidualBits≤n
    exact_mod_cast hp)
  change 6*t.magnitude*(1/(n:ℝ))≤FinalCheck.toleranceHalf t
  rw [mul_one_div]
  exact (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using (div_le_iff₀ htol).mp h)

namespace FinalCheck

/-- A primal residual provider already supplies the first N records;
the price records are computed from the same represented state. -/
def withPrices (p : PriceTable) (n : ℕ) (primal : Provider) : Provider :=
  fun z => primal z ++ p.residuals n z

def PrimalAccurate (q : Precision t) (n : ℕ) (a : Layout) (primal : Provider) : Prop :=
  ∀ z, Retained q n a (CacheRep q n) z → Live S n a z →
    (primal z).length=S.N ∧ ∀ c : Fin S.N,
      |value n (Storage.read (primal z) c.val)-S.primalResidual (observe S n z).1 (observe S n z).2 c| ≤ toleranceHalf t

-- Sketch: the appended price list uses exactly the static column count.
-- Indexed reads before and after the primal prefix are the corresponding
-- provider reads. The represented stopping norm supplies the live bound.
theorem withPrices_accurate {q : Precision t} {n : ℕ} {a : Layout}
    (ha : Config q n a) {p : PriceTable} (hp : p.Rep t n)
    (hprec : 6*q.M*(1/(n:ℝ))≤toleranceHalf t)
    {primal : Provider} (hr : PrimalAccurate q n a primal) :
    Accurate q n a (CacheRep q n) (withPrices p n primal) := by
  intro z hz hl
  obtain ⟨hlen,hpr⟩ := hr z hz hl
  have hlive : (∑ c, |(observe S n z).1 c|)+∑ j, |(observe S n z).2 j|<cutoff t.U :=
    lt_of_not_ge fun h => (not_le.mpr hl.2) ((ha.stopped hz.1).mpr h)
  refine ⟨?_,?_,?_⟩
  · simp [withPrices,PriceTable.residuals,hlen,hp.cols]
  · intro c
    have hc : c.val<(primal z).length := hlen.symm ▸ c.isLt
    have he : Storage.read (withPrices p n primal z) c.val=Storage.read (primal z) c.val := by
      simp [withPrices,Engine.Coordinates.read,List.getElem?_append_left hc]
    rw [he]
    exact hpr c
  · intro j
    have hj : j.val<p.2.2.length := hp.cols.symm ▸ j.isLt
    have he : Storage.read (withPrices p n primal z) (S.N+j.val)=p.residual n z j.val := by
      change ((primal z ++ p.residuals n z)[S.N+j.val]?.getD default)=_
      rw [List.getElem?_append_right (by omega),hlen,Nat.add_sub_cancel_left]
      unfold PriceTable.residuals
      rw [List.getElem?_eq_getElem (by simpa using hj),List.getElem_map,List.getElem_range]
      rfl
    rw [he]
    exact (p.residual_error ha.positive hp hz.2 hlive j).trans hprec

theorem withPrices_accurate_grid (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (hres : 2^t.priceResidualBits≤n)
    {a : Layout} (ha : Config (t.grid n hs) n a) {p : PriceTable} (hp : p.Rep t n)
    {primal : Provider} (hr : PrimalAccurate (t.grid n hs) n a primal) :
    Accurate (t.grid n hs) n a (CacheRep (t.grid n hs) n) (withPrices p n primal) :=
  withPrices_accurate ha hp (price_residual_budget_grid t hs hres) hr

end FinalCheck
end BlockFlow.Ipm.Nonlinear.Words.Runtime
