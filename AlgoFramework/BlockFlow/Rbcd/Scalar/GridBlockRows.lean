import BlockFlow.Rbcd.Scalar.GridPrice
import Engine.FixedGridBlockData

/-! Certify the internally evaluated predictions and weighted row sums
on the actual recorded singleton block. The per-entry premise concerns
only the original finite row data and cached column summaries. The
observed prices are computed by the finite nested predictor. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow Impl SaddleSystem Gen.BregGrid Finset
open Engine.FixedGrid Engine.FixedGrid.Price

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

/-- Bounds for a finite row carrying one cached predicted-price input
per supported matrix entry. The uniform observed error includes all
nested predictor errors. -/
structure GridRows (d : SysData ℝ S.N S.p S.q) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (i : Fin S.q) (x : BlockData.Input) (q ed ew M D qRow : ℝ) : Prop where
  len : x.1.length = d.rowLen (d.coord i)
  coeff : ∀ k : Fin (d.rowLen (d.coord i)),
    |value (BlockData.baseHeader x).1 (BlockData.rowAt x k.val).1 - d.rowVal (d.coord i) k| ≤ qRow
  current : ∀ k : Fin (d.rowLen (d.coord i)),
    |value (BlockData.baseHeader x).1 (BlockData.rowAt x k.val).2.1 - v (d.rowCol (d.coord i) k)| ≤ qRow
  cache : ∀ k : Fin (d.rowLen (d.coord i)),
    (predictParams S r v (d.rowCol (d.coord i) k)).Approx
      (cachedPrepare (BlockData.predictorInput x (BlockData.rowAt x k.val))) q ed ew M D
  coeff_bound : ∀ k : Fin (d.rowLen (d.coord i)), |d.rowVal (d.coord i) k| ≤ M
  current_bound : ∀ k : Fin (d.rowLen (d.coord i)), |v (d.rowCol (d.coord i) k)| ≤ M
  pred_bound : ∀ k : Fin (d.rowLen (d.coord i)), |S.predict r v (d.rowCol (d.coord i) k)| ≤ M
  exponentSmall : PriceParams.exponentError q ed ew M D ≤ 1 / 4
  exponent_nonneg : 0 ≤ PriceParams.exponentError q ed ew M D
  power_cap : 2 * (1 + M) ≤ (BlockData.priceCap x : ℝ)
  pred_budget : 2 * (1 + M) * PriceParams.exponentError q ed ew M D ≤ qRow

/-- Every row observation is actually obtained by the compiled cached
predictor and satisfies the common sparse data-error relation. -/
theorem GridRows.observed_approx {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {x : BlockData.Input} {q ed ew M D qRow : ℝ}
    (h : GridRows d r v i x q ed ew M D qRow) :
    List.Forall₂ (Dot.ApproxRow (BlockData.baseHeader x).1 qRow M)
      (x.1.map (BlockData.observed x)) (rhsRows S d r v i) := by
  apply List.forall₂_of_length_eq_of_get
  · simpa [rhsRows] using h.len
  · intro n hn hm
    have hlen : n < d.rowLen (d.coord i) := by simpa [rhsRows] using hm
    let k : Fin (d.rowLen (d.coord i)) := ⟨n,hlen⟩
    let j := d.rowCol (d.coord i) k
    let ri := BlockData.rowAt x n
    have hpred := cached_predict_approx (S := S) (r := r) (v := v) j (h.cache k)
      h.exponentSmall ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.pred_bound k)) (by norm_num)).trans h.power_cap)
    have herror : |value (BlockData.baseHeader x).1 (cachedPredict (BlockData.predictorInput x ri)) -
      S.predict r v j| ≤ qRow := hpred.trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (h.pred_bound k)) (by norm_num)) h.exponent_nonneg).trans h.pred_budget)
    have hli : n < x.1.length := by simpa using hn
    have hri : x.1[n] = ri := by
      unfold ri BlockData.rowAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some]
    simp only [List.get_eq_getElem,List.getElem_map,rhsRows,List.getElem_ofFn]
    change Dot.ApproxRow (BlockData.baseHeader x).1 qRow M (BlockData.observed x x.1[n])
      (d.rowVal (d.coord i) k,v j,S.predict r v j)
    rw [hri]
    exact ⟨h.coeff k,h.current k,herror,h.coeff_bound k,h.current_bound k,h.pred_bound k⟩

/-- The actual nested sparse reduction supplies the dot and weighted
summary error premise of the block coefficient calculation. -/
theorem GridRows.prepared_approx (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {i : Fin S.q} {x : BlockData.Input} {q ed ew M D qRow : ℝ}
    (h : GridRows d r v i x q ed ew M D qRow)
    (hS : 0 < (BlockData.baseHeader x).1) (hunit : 1 / ((BlockData.baseHeader x).1 : ℝ) ≤ qRow)
    (hbase : |value (BlockData.baseHeader x).1 (BlockData.baseHeader x).2.1 - r (d.coord i)| ≤ qRow)
    (hF0 : |value (BlockData.baseHeader x).1 (BlockData.baseHeader x).2.2.1 - S.F 0 (d.coord i)| ≤ qRow)
    (hmu : |value (BlockData.baseHeader x).1 (BlockData.baseHeader x).2.2.2 - S.mu| ≤ qRow)
    (hr : |r (d.coord i)| ≤ M) (hf : |S.F 0 (d.coord i)| ≤ M) (hμ : |S.mu| ≤ M)
    (hdot : |(rhsParams S d r v i).dot| ≤ D) :
    (rhsParams S d r v i).Approx (BlockData.prepared x) qRow
      (x.1.length * (qRow * qRow + 2 * M * qRow)) (x.1.length * (qRow * qRow + (1 + 2 * M) * qRow)) M D := by
  have ht := Dot.totals_approx hS h.observed_approx
  rw [rhsRows_dot hd, rhsRows_weight hd,List.length_map] at ht
  have hw : 0 ≤ (rhsParams S d r v i).weight := by
    change 0 ≤ ∑ j : Fin S.p, |S.M (d.coord i) j| * (1 + |v j|)
    exact sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (by positivity))
  exact ⟨hS,hunit,hbase,hF0,hmu,rfl,ht.1,ht.2,hr,hf,hμ,hdot,hw⟩

end BlockFlow.Rbcd.ScalarData
