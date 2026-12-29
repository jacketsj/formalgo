import BlockFlow.Impl.Finite.Serialization.Cast
import BlockFlow.Impl.Finite.AssembleSampler
import Engine.FixedGridRatioPlan

/-!
# Computing the compact sampling columns with integers

Two consecutive entries of a stored prefix array give the exact
magnitude of the corresponding matrix entry. The resulting routine
performs one subtraction and one conversion per stored entry, even
for a column with many zero rounded weights.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Gen BlockFlow.Gen.NaturalSampler BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.SaddleSystem Engine.FixedGrid Finset

def signedNumerator (r : ℚ) : Parts := (r.num.toNat, (-r.num).toNat)

def encode (n : ℕ) (r : ℚ) : Parts := ofRatio n (signedNumerator r) r.den

theorem signedNumerator_eq (r : ℚ) : raw (signedNumerator r) = r.num := by
  have hi : (r.num.toNat : ℤ) - (-r.num).toNat = r.num := by omega
  unfold raw signedNumerator
  exact_mod_cast hi

-- Sketch: Normalize the two signed halves and apply the quotient law.
theorem encode_eq (n : ℕ) (r : ℚ) : encode n r = truncateReal n r := by
  rw [encode, ofRatio_eq_truncateReal, signedNumerator_eq, Rat.cast_def r]

variable {N p q : ℕ} {S : SaddleSystem}

def delta (d : SysData ℚ N p q) (j : Fin p) (l : Fin (d.colLen j)) :=
  d.colPre j l.succ - d.colPre j l.castSucc

def columns (d : SysData ℚ N p q) (n : ℕ) : Columns p :=
  ⟨d.colLen, fun j l => (d.colBlk j l).val, fun j l => magnitude (encode n (delta d j l))⟩

private theorem delta_prefix {k : ℕ} (w : Fin k → ℝ) (l : Fin k) :
    (∑ i with i.val < l.succ.val, w i) - (∑ i with i.val < l.castSucc.val, w i) = w l := by
  have he : (univ.filter fun i : Fin k => i.val < l.succ.val) =
      insert l (univ.filter fun i => i.val < l.castSucc.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [he, sum_insert (by simp), add_sub_cancel_right]

variable (d : SysData ℚ S.N S.p S.q) (hd : d.real.Rep S)

include hd

-- Sketch: Isolate the last index of the longer prefix. The
-- corresponding block contains exactly the indicated coordinate.
theorem delta_eq (j : Fin S.p) (l : Fin (d.colLen j)) :
    (delta d j l : ℝ) = |S.M (d.coord (d.colBlk j l)) j| := by
  rw [delta, Rat.cast_sub]
  change d.real.colPre j l.succ - d.real.colPre j l.castSucc = _
  have h := hd.2.2.2.2.2.2.2.1
  rw [h, h]
  refine (delta_prefix (fun k => S.mBlock (d.real.colBlk j k) j) l).trans ?_
  rw [mBlock, rep_blk_filter_eq_singleton S d.real hd, sum_singleton]
  rfl

theorem columns_eq (n : ℕ) : columns d n = compactColumns (S := S) d.real n := by
  unfold columns compactColumns
  congr 1
  funext j l
  rw [encode_eq, delta_eq d hd, finiteColumnWeights,
    truncateReal_magnitude, truncateReal_magnitude, abs_abs]
  rfl

end BlockFlow.Impl.Finite.Serialization
