import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceStep
import Engine.FixedGridLeaves

/-! Exact leaf representation from one emitted fixed-grid column update.
The same cache can serve any represented saddle system, including rounded
static magnitudes and arbitrary vector blocks. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored

-- Sketch: The actual columnUpdate emits rateRaw and columnLeaf on
-- the squared grid. The priceLeaf_value and columnLeaf_value identities
-- decode those numerators exactly, before replacing the supplied local
-- quantities with the represented system values.
theorem columnUpdate_mass (S : SaddleSystem) {n : ℕ} (hn : 0<n)
    (r : Fin S.N → ℝ) (v' : Fin S.p → ℝ) (j : Fin S.p)
    (v g : Parts) (col : ℕ) (cache : Dot.Totals)
    (hval : value n v = v' j) (hg : |value n g|=|S.g j|)
    (hweight : Dot.weightValue n cache = ∑ i, S.mBlock i j*S.bCoef r i)
    (hcol : (col:ℝ)/(n:ℝ) = S.colTotal j) :
    let u := Updates.columnUpdate j.val n v g col cache
    (u.2.2.2.1:ℝ)/(n:ℝ)^2 = S.priceRate r v' j ∧
      (u.2.2.2.2:ℝ)/(n:ℝ)^2 = 200*S.aCoef v' j*S.colTotal j := by
  change leafValue n (rateRaw (n,v,g,(0,0)) cache)=S.priceRate r v' j ∧
    leafValue n (columnLeaf n v col)=200*S.aCoef v' j*S.colTotal j
  constructor
  · rw [priceLeaf_value (n,v,g,(0,0)) cache hn]
    change 200*(1+|value n v|+|value n g|+Dot.weightValue n cache)=_
    rw [hval,hg,hweight]
    rfl
  · rw [columnLeaf_value hn,hval,hcol]
    rfl

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

-- Sketch: priceUpdate uses cachedPredict and keeps the old dot cache.
-- The supplied predictor error is compared to the original system;
-- the exact sampler leaves use the rounded-magnitude system and its
-- represented cache. Update the decoded price only at the selected key.
theorem priceUpdate_valid (q : Precision t) {n : ℕ} (hn : 0<n) (z : Mutable)
    (j : Fin S.p) (x : CachedInput) (col : ℕ)
    (hgrid : x.2.1.1=n)
    (hpred : |value n (cachedPredict x)-S.predict (observe S n z).1 (observe S n z).2 j|≤q.p)
    (hg : |value n x.2.1.2.2.1|=|q.mag.system.g j|)
    (hweight : Dot.weightValue n x.2.2 =
      ∑ i, q.mag.system.mBlock i j*q.mag.system.bCoef (observe S n z).1 i)
    (hcol : (col:ℝ)/(n:ℝ) = q.mag.system.colTotal j) :
    PriceValid q n z j (Updates.priceUpdate (j.val,x,col)) := by
  have hmass := columnUpdate_mass q.mag.system hn (observe S n z).1
    (Function.update (observe S n z).2 j (value n (cachedPredict x))) j
    (cachedPredict x) x.2.1.2.2.1 col x.2.2 (by simp) hg hweight hcol
  have he : Updates.priceUpdate (j.val,x,col)=
      Updates.columnUpdate j.val n (cachedPredict x) x.2.1.2.2.1 col x.2.2 := by
    change Updates.columnUpdate j.val x.2.1.1 (cachedPredict x) x.2.1.2.2.1 col x.2.2 = _
    rw [hgrid]
  rw [he]
  exact ⟨rfl,hpred,hmass.1,hmass.2⟩

end BlockFlow.Ipm.Nonlinear.Words.Runtime
