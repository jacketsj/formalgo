import BlockFlow.Ipm.Nonlinear.Words.Runtime.PriceCache
import BlockFlow.Ipm.Nonlinear.Cache.Formula

/-! # Local integer cache change
The aggregate signed dot increment is on the squared grid. The
block-column magnitude and old/new block coefficient are on the
ordinary grid. Their products give exact removable/inserted weights. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

/-- One sparse column modification after its block-local reductions. -/
def changeBlockCache (old : Dot.Totals) (d : Parts)
    (mass before after : ℕ) : Dot.Totals :=
  (add old.1 d,old.2-mass*before+mass*after)

-- Sketch: signed addition preserves the dot numerator. The old block
-- product must be present in the unsigned cached weight; subtraction
-- then agrees with real subtraction, followed by the new contribution.
theorem changeBlockCache_value (n : ℕ) (old : Dot.Totals) (d : Parts)
    (mass before after : ℕ) (h : mass*before≤old.2) :
    Dot.dotValue n (changeBlockCache old d mass before after) =
      Dot.dotValue n old + raw d/(n:ℝ)^2 ∧
    Dot.weightValue n (changeBlockCache old d mass before after) =
      Dot.weightValue n old + (mass:ℝ)/(n:ℝ)*((after:ℝ)/(n:ℝ)-(before:ℝ)/(n:ℝ)) := by
  constructor
  · simp [changeBlockCache,Dot.dotValue,raw_add,add_div]
  · simp only [changeBlockCache,Dot.weightValue,Nat.cast_add,Nat.cast_sub h,Nat.cast_mul]
    ring

variable {S : SaddleSystem} {D K : ℕ} {t : Trial S D K}

-- Sketch: the stored weight represents a sum of nonnegative block
-- contributions. Its selected term therefore fits in the cache exactly.
theorem CacheRep.removable {q : Precision t} {n : ℕ} {z : Mutable}
    (hc : CacheRep q n z) (hn : 0<n) (i : Fin S.q) (j : Fin S.p)
    (mass before : ℕ)
    (hm : (mass:ℝ)/(n:ℝ)=q.mag.system.mBlock i j)
    (hb : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i) :
    mass*before≤(Storage.read z.1.2.1 j.val).2.2 := by
  have hp : ((mass*before:ℕ):ℝ)/(n:ℝ)^2 =
      q.mag.system.mBlock i j*q.mag.system.bCoef (observe S n z).1 i := by
    rw [← hm,← hb]
    push_cast
    ring
  have hle := single_le_sum
    (f:=fun l=>q.mag.system.mBlock l j*q.mag.system.bCoef (observe S n z).1 l)
    (fun l _=>mul_nonneg (mBlock_nonneg_gen _ l j) (bCoef_nonneg_gen _ _ l)) (mem_univ i)
  rw [← hp,← hc.weight j] at hle
  unfold Dot.weightValue at hle
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  exact_mod_cast (div_le_div_iff_of_pos_right (pow_pos hnR 2)).mp hle

-- Sketch: each local word update computes the two decoded increments
-- expected by CacheRep.block_of_delta, provided old and new block
-- norm numerators and the local incidence numerator are represented.
theorem CacheRep.change_value {q : Precision t} {n : ℕ} {z : Mutable}
    (hc : CacheRep q n z) (hn : 0<n) (i : Fin S.q) (j : Fin S.p)
    (w : Fin S.N → ℝ) (hoff : ∀ c, S.blk c≠i → w c=(observe S n z).1 c)
    (d : Parts) (mass before after : ℕ)
    (hm : (mass:ℝ)/(n:ℝ)=q.mag.system.mBlock i j)
    (hb : (before:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i)
    (ha : (after:ℝ)/(n:ℝ)=q.mag.system.bCoef w i) :
    let old := (Storage.read z.1.2.1 j.val).2
    let new := changeBlockCache old d mass before after
    Dot.dotValue n new = Dot.dotValue n old + raw d/(n:ℝ)^2 ∧
    Dot.weightValue n new = Dot.weightValue n old + q.mag.system.mBlock i j*
      Cache.deltaB S (observe S n z).1 w i := by
  intro old new
  have h := changeBlockCache_value n old d mass before after (hc.removable hn i j mass before hm hb)
  refine ⟨h.1,?_⟩
  rw [h.2,hm,ha,hb,Cache.bCoef_update q.mag.system hoff i,if_pos rfl]
  change _ + _ * (_ + Cache.deltaB S _ _ i - _) = _
  congr 1
  ring

end BlockFlow.Ipm.Nonlinear.Words.Runtime
