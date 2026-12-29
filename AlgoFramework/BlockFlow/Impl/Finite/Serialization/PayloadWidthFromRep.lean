import BlockFlow.Impl.Finite.Serialization.PayloadWordsPublic
import BlockFlow.Gen.RealRationalWidth
import BlockFlow.Impl.Build.Size

/-! A per-column common denominator controls every signed matrix
entry and every prefix mass of the represented sparse system.
Only the representation theorem and the column normalization are
used; the ordering chosen by the builder does not matter. -/

namespace BlockFlow.Impl.Finite.Serialization.PayloadWords
open Engine BlockFlow.Gen BlockFlow.Rbcd Finset

variable {S : SaddleSystem} (d : SysData ℚ S.N S.p S.q)
variable (hd : d.real.Rep S)

theorem rowCells_columnCells (d : SysData ℚ S.N S.p S.q) (hd : d.real.Rep S) :
    rowCells d + columnCells d = Build.records d := by
  let e : Fin S.q ≃ Fin S.N :=
    ⟨d.coord, S.blk, hd.1, hd.2.1⟩
  unfold rowCells columnCells Build.records
  rw [List.sum_ofFn, List.sum_ofFn]
  exact congrArg (fun t => t + ∑ j, d.colLen j) (Equiv.sum_comp e d.rowLen)

include hd in
theorem columnCells_le_records : columnCells d ≤ Build.records d := by
  rw [← rowCells_columnCells d hd]
  omega

include hd in
theorem rowCells_le_records : rowCells d ≤ Build.records d := by
  rw [← rowCells_columnCells d hd]
  omega

variable {w : Nat}

theorem matrix_abs_le (c : Fin S.N) (j : Fin S.p) : |S.M c j| ≤ 1 :=
  (Finset.single_le_sum (fun c _ => abs_nonneg (S.M c j)) (Finset.mem_univ c)).trans
    (S.col_sum j)

private theorem block_nonneg (i : Fin S.q) (j : Fin S.p) : 0 ≤ S.mBlock i j :=
  Finset.sum_nonneg (fun c _ => abs_nonneg (S.M c j))

private theorem block_le_one (i : Fin S.q) (j : Fin S.p) : S.mBlock i j ≤ 1 := by
  unfold SaddleSystem.mBlock
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun c _ _ => abs_nonneg (S.M c j))).trans (S.col_sum j)

include hd in
/-- The stored signed coefficient is the corresponding normalized
matrix entry, whose magnitude is at most one. -/
theorem rowWidth (hgrid : ∀ j, ∃ D : Nat, 0 < D ∧ D ≤ 2 ^ w ∧
    ∀ c, RealDenom D (S.M c j)) (c : Fin S.N) (i : Fin (d.rowLen c)) :
    RatWidth (w+1) (d.rowVal c i) := by
  obtain ⟨D, hD, hcap, h⟩ := hgrid (d.rowCol c i)
  have he : (d.rowVal c i : ℝ) = S.M c (d.rowCol c i) := (hd.2.2.2.2.1 c i).1
  have h' : RealDenom D (d.rowVal c i : ℝ) := he ▸ h c
  have hm : |(d.rowVal c i : ℝ)| ≤ (2 ^ 0 : Nat) := by
    rw [he]
    simpa using matrix_abs_le c (d.rowCol c i)
  exact h'.width hD hcap hm

include hd in
/-- Prefixes are sums of absolute column coefficients, so the very
same denominator is valid before and after every accumulation.
The column length controls the magnitude even without using the
stronger bound of one on the full prefix. -/
theorem prefixWidth (hgrid : ∀ j, ∃ D : Nat, 0 < D ∧ D ≤ 2 ^ w ∧
    ∀ c, RealDenom D (S.M c j)) (hq : S.q ≤ 2 ^ w)
    (j : Fin S.p) (i : Fin (d.colLen j + 1)) :
    RatWidth (2*w+1) (d.colPre j i) := by
  obtain ⟨D, hD, hcap, h⟩ := hgrid j
  have hb (k : Fin S.q) : RealDenom D (S.mBlock k j) :=
    RealDenom.sum _ _ (fun c _ => (h c).abs)
  have he : (d.colPre j i : ℝ) =
      ∑ k with k.val < i.val, S.mBlock (d.colBlk j k) j :=
    hd.2.2.2.2.2.2.2.1 j i
  have hprefix : RealDenom D (d.colPre j i : ℝ) := by
    rw [he]
    exact RealDenom.sum _ _ (fun k _ => hb (d.colBlk j k))
  have hjlen : d.colLen j ≤ S.q := by
    have hi : Function.Injective (d.colBlk j) := hd.2.2.2.2.2.1 j
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (d.colBlk j) hi
  have hm : |(d.colPre j i : ℝ)| ≤ (2 ^ w : Nat) := by
    rw [he, abs_of_nonneg (Finset.sum_nonneg fun k _ => block_nonneg (d.colBlk j k) j)]
    calc
      _ ≤ ∑ k with k.val < i.val, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => block_le_one (d.colBlk j k) j
      _ ≤ (d.colLen j : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin _))
      _ ≤ _ := by exact_mod_cast hjlen.trans hq
  have hw := hprefix.width hD hcap hm
  exact hw.mono (by omega)

end BlockFlow.Impl.Finite.Serialization.PayloadWords
