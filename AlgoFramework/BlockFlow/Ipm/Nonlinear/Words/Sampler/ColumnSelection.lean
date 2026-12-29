import BlockFlow.Ipm.Nonlinear.Words.Sampler.ColumnTotal

/-!
# Exact compact forest selection at a positive integer mass scale

The actual packed forest query reads one column's local tree,
then translates a selected compact leaf through the stored key
array. The root-total identity and the ordered support theorem
identify this with the original saddle-system second-level draw.
-/
namespace BlockFlow.Ipm.Nonlinear.Words.Sampler

open BlockFlow.Rbcd SaddleSystem
open Engine.FixedGrid.Storage Engine.NaturalMassTree
open BlockFlow.Gen.NaturalSampler Finset

-- Sketch: The descriptor's actual height is within the public
-- cap. Its forest root equals the scaled original column total.
-- At positive total, the existing integer threshold theorem
-- selects a compact leaf, and ordered support compression
-- restores the original block index. At zero total the integer
-- ticket exceeds the root, so the actual selector is idle.
theorem columnPick_eq {S : SaddleSystem} {σ : ℝ} {H D : Nat} [NeZero D]
    {cols : ColumnMasses S.p S.q} {t : SamplerTables}
    (ht : SamplerTablesRep S σ cols H t) (j : Fin S.p) (x : Fin D) :
    columnPick ((S.p,S.q),t,j.val,D,x.val,H) =
      (if 0 < S.colTotal j then
        (BlockFlow.Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x).map
          (Fin.natAdd S.p)
       else none).elim (S.p+S.q) Fin.val := by
  let sp := columnSpan t j.val
  let seg := columnHeap t j.val
  let μ := Forest.readAt seg 1
  let f := Forest.selectAt (sp.2.2.2.1,sp.2.2.2.2,seg,μ,D,x.val)
  have hquery : Forest.selectAt (columnForestInput
      (columnFrame ((S.p,S.q),t,j.val,D,x.val,H))) = f := by
    change Forest.selectAt (min sp.2.2.2.1 H,sp.2.2.2.2,seg,μ,D,x.val) = f
    rw [min_eq_left (ht.height j)]
  have hf : f = select (sp.2.2.2.1,sp.2.2.2.2,Forest.slice seg,μ,D,x.val) :=
    Forest.selectAt_eq _
  have htotal : (μ : ℝ) / σ = S.colTotal j := ht.root_scaled j
  unfold columnPick
  dsimp only
  rw [hquery]
  change columnFinish ((S.p,S.q),t.2.1,sp) f = _
  by_cases hμ : 0 < μ
  · have hpos : 0 < S.colTotal j := by
      rw [← htotal]
      exact div_pos (by exact_mod_cast hμ) ht.scale_pos
    rw [if_pos hpos]
    have hpick := select_eq_threshold hμ (Forest.slice seg) (cols.mass j) (ht.power j)
      (ht.supportFit j) (by simp [seg,columnHeap,sp]) (ht.valid j) ht.scale_pos x
    rw [← hf,htotal] at hpick
    have hw : (fun l => (cols.mass j l : ℝ) / σ) = (fun i => S.mBlock i j) ∘ cols.key j := by
      funext l
      exact ht.scaled j l
    rw [hw] at hpick
    have hnonneg (i : Fin S.q) : 0 ≤ S.mBlock i j := by
      unfold SaddleSystem.mBlock
      exact sum_nonneg (fun c _ => abs_nonneg _)
    have hsel :
        (if h : f < cols.len j then some (⟨f,h⟩ : Fin (cols.len j)) else none).map (cols.key j) =
          BlockFlow.Gen.Selection.select D (S.colTotal j) (fun i => S.mBlock i j) x := by
      rw [hpick]
      exact select_compressed hpos hnonneg (ht.ordered j) (ht.support j) x
    by_cases hlt : f < cols.len j
    · rw [dif_pos hlt] at hsel
      rw [← hsel]
      have hk : f < sp.2.2.2.2 := hlt.trans_le (ht.supportFit j)
      have hkey := ht.key j ⟨f,hlt⟩
      unfold columnFinish
      dsimp only
      rw [ht.count j,if_pos ⟨hlt,hk⟩,hkey,if_pos (cols.key j ⟨f,hlt⟩).isLt]
      rfl
    · rw [dif_neg hlt] at hsel
      rw [← hsel]
      unfold columnFinish
      dsimp only
      rw [ht.count j,if_neg (fun h => hlt h.1)]
      rfl
  · have hz : μ = 0 := by omega
    have hzero : S.colTotal j = 0 := by
      rw [← htotal,hz]
      simp
    rw [hzero,if_neg (lt_irrefl _)]
    have hsentinel : f = sp.2.2.2.2 := by
      unfold f Forest.selectAt
      rw [hz,show Forest.readAt seg 1=μ from rfl,hz]
      simp [ticket]
    unfold columnFinish
    dsimp only
    rw [hsentinel,if_neg (fun h => (lt_irrefl _) h.2)]
    rfl

end BlockFlow.Ipm.Nonlinear.Words.Sampler
