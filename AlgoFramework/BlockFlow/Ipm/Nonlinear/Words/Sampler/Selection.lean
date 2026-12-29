import BlockFlow.Ipm.Nonlinear.Words.Sampler.ColumnSelection

namespace BlockFlow.Ipm.Nonlinear.Words.Sampler

open BlockFlow.Rbcd SaddleSystem
open Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Gen.NaturalSampler

/-- The original two-level integer selector agrees pointwise with the
represented system. The idle sentinel is the combined axis count,
exactly as in the existing max-flow word sampler. -/
-- Sketch: Apply select_eq_threshold to the represented top heap.
-- For a column, validity gives the root's padded mass sum; ordered
-- support and per-entry scaling identify that sum with colTotal.
-- If the sum is positive, Forest.selectAt_eq and select_eq_threshold
-- realize the compact draw, and select_compressed restores original
-- block indices. If the sum is zero, the selector returns its idle
-- sentinel. Finish by the original price/block/column dispatch.
theorem sample_eq {S : SaddleSystem} {σTop σCol : ℝ} {H B D : Nat} [NeZero D]
    {cols : ColumnMasses S.p S.q} {tables : SamplerTables}
    (ht : SamplerTablesRep S σCol cols H tables)
    {w : Fin (S.p+S.q+S.p) → Nat} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    {top : TopTree} (hTop : TopTreeRep S σTop w r v top)
    (hB : 0 < B) (x : Fin D × Fin D) :
    sample ((S.p,S.q),tables,top,(B,D,H),(x.1.val,x.2.val)) =
      (S.sel2 ((B : ℝ) / σTop) D r v x).elim (S.p+S.q) Fin.val := by
  let z := select (top.1,top.2.1,top.2.2,B,D,x.1.val)
  have hfirst := select_eq_threshold hB top.2.2 w hTop.power hTop.fit hTop.size
    hTop.valid hTop.scale_pos x.1
  have hweights : (fun l => (w l : ℝ) / σTop) = S.leafWeight r v := funext hTop.scaled
  change (if h : z < S.p+S.q+S.p then some ⟨z,h⟩ else none) =
    BlockFlow.Gen.Selection.select D ((B : ℝ)/σTop) (fun l => (w l : ℝ)/σTop) x.1 at hfirst
  rw [hweights] at hfirst
  unfold sample
  change finishPick (z,((S.p,S.q),tables,(B,D,H),x.2.val)) = _
  unfold SaddleSystem.sel2
  rw [← hfirst]
  by_cases hz : z < S.p+S.q+S.p
  · rw [dif_pos hz]
    let l : Fin (S.p+S.q+S.p) := ⟨z,hz⟩
    change finishPick (l.val,((S.p,S.q),tables,(B,D,H),x.2.val)) = _
    refine Fin.addCases (motive := fun l =>
      finishPick (l.val,((S.p,S.q),tables,(B,D,H),x.2.val)) =
        (Fin.addCases (motive := fun _ => Option (Fin (S.p+S.q)))
          (Fin.addCases (motive := fun _ => Option (Fin (S.p+S.q)))
            (fun j => some (Fin.castAdd S.q j)) (fun i => some (Fin.natAdd S.p i)))
          (fun j => if 0 < S.colTotal j then
              (BlockFlow.Gen.Selection.select D (S.colTotal j)
                (fun i => S.mBlock i j) x.2).map (Fin.natAdd S.p)
            else none) l).elim (S.p+S.q) Fin.val) ?_ ?_ l
    · intro i
      simp only [Fin.addCases_left,Fin.val_castAdd,finishPick,optionCount]
      rw [if_pos i.isLt]
      refine Fin.addCases (motive := fun i : Fin (S.p+S.q) =>
        i.val = (Fin.addCases (motive := fun _ => Option (Fin (S.p+S.q)))
          (fun j => some (Fin.castAdd S.q j))
          (fun k => some (Fin.natAdd S.p k)) i).elim (S.p+S.q) Fin.val) ?_ ?_ i
      · intro j
        simp
      · intro k
        simp
    · intro j
      simp only [Fin.addCases_right,Fin.val_natAdd,finishPick,optionCount]
      rw [if_neg (by omega : ¬ S.p+S.q+j.val < S.p+S.q),if_pos (by omega)]
      have hr : secondRequest (S.p+S.q+j.val,((S.p,S.q),tables,(B,D,H),x.2.val)) =
          ((S.p,S.q),tables,j.val,D,x.2.val,H) := by
        simp [secondRequest,optionCount]
      rw [hr]
      exact columnPick_eq ht j x.2
  · rw [dif_neg hz]
    unfold finishPick optionCount
    dsimp only
    rw [if_neg (by omega),if_neg hz]
    rfl

end BlockFlow.Ipm.Nonlinear.Words.Sampler
