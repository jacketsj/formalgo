import BlockFlow.Ipm.Nonlinear.Words.Runtime.Provider
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Initial
import BlockFlow.Ipm.Nonlinear.Words.Runtime.BlockMass

/-! # Initial weighted cache on compact sampler columns

Reuse the ordered support and integer masses of the static sampler.
At zero the contribution of a block is its mass times its dimension.
Singleton blocks recover the old weight, and empty blocks contribute zero. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Seed
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored Finset

variable {S : SaddleSystem} {n : ℕ}

abbrev Incidence := ℕ × ℕ

def weighted (n : ℕ) (entries : List Incidence) :=
  n * (entries.map fun e => e.1 * e.2).sum

def dimension (S : SaddleSystem) (i : Fin S.q) : ℕ := (univ.filter fun c => S.blk c = i).card

def entries (S : SaddleSystem) (cols : Sampler.ColumnMasses S.p S.q) (j : Fin S.p) :=
  List.ofFn fun l => (cols.mass j l, dimension S (cols.key j l))

theorem weighted_value (hn : 0 < n)
    {cols : Sampler.ColumnMasses S.p S.q} {H : ℕ} {tab : SamplerTables}
    (ht : Sampler.SamplerTablesRep S n cols H tab) (j : Fin S.p) :
    (weighted n (entries S cols j) : ℝ)/(n:ℝ)^2 =
      ∑ i, S.mBlock i j * S.bCoef 0 i := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have htgt : (∑ i, S.mBlock i j * S.bCoef 0 i) =
      ∑ l, S.mBlock (cols.key j l) j * S.bCoef 0 (cols.key j l) := by
    rw [← sum_subset (subset_univ (univ.image (cols.key j))) (by
      intro i _ hi
      rw [ht.support j i (fun l he => hi (mem_image.mpr ⟨l,mem_univ _,he⟩)),zero_mul])]
    exact sum_image (ht.ordered j).injective.injOn
  rw [htgt]
  simp only [weighted,entries,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro l _
  rw [← ht.scaled j l]
  simp [bCoef,dimension]
  field_simp

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Seed
