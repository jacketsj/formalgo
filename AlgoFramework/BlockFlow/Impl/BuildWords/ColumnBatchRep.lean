import BlockFlow.Impl.BuildWords.ColumnBatch
import BlockFlow.Impl.BuildWords.CutWidthBatchRep
import BlockFlow.Impl.BuildWords.CutNumeratorBatchRep

/-! The physical column normalization receives actual rational words
from the cut width, cut numerator, and load residual batches. Their
common-denominator bounds supply the fixed-depth tape's public cap. -/

namespace BlockFlow.Impl.BuildWords.ColumnBatch
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)
variable (bal : Fin n→ℚ) (cap : Fin m→ℚ) (loads : Fin J→ℚ)

def mass (k : Fin L) : ℚ := CutEvents.mass x (CutCrossingRep.crossingEvents x k)
def numerator (k : Fin L) : ℚ := CutNumerator.numerator x bal cap (x.cuts k)

def base : Fin (L+J) → ℚ := Fin.addCases (mass x) x.load

def num : Fin (L+J) → ℚ := Fin.addCases (numerator x bal cap) loads

def scale : Fin (L+J) → ℚ := Fin.addCases (fun _ => 1) (fun _ => 4)

def denominator (j : Fin (L+J)) : ℚ := base x j*scale j

def offset (j : Fin (L+J)) : ℚ := num x bal cap loads j/denominator x j/x.h

def pack (C : Nat) : Input :=
  (C,encode x.h,List.ofFn (fun k => encode (mass x k)),
    List.ofFn (fun k => encode (numerator x bal cap k)),
    List.ofFn (fun j => encode (x.load j)),List.ofFn (fun j => encode (loads j)))

private theorem row_cut (C : Nat) (k : Fin L) :
    row (pack x bal cap loads C) k.val =
      (encode (mass x k),encode (numerator x bal cap k),encode 1) := by
  have h₁ : (((1,0),1) : Words) = encode 1 := rfl
  simp [row,pack,cuts,k.isLt,h₁]

private theorem row_load (C : Nat) (j : Fin J) :
    row (pack x bal cap loads C) (L+j.val) =
      (encode (x.load j),encode (loads j),encode 4) := by
  have h₄ : (((4,0),1) : Words) = encode 4 := rfl
  have he : ¬L+j.val<L := by omega
  simp [row,pack,cuts,he,j.isLt,h₄]

theorem prepare_pack (C : Nat) :
    prepare (pack x bal cap loads C) = NormalizeBatch.pack C x.h (base x) (num x bal cap loads) scale := by
  unfold prepare NormalizeBatch.pack
  have hn : count (pack x bal cap loads C) = L+J := by simp [count,cuts,groups,pack]
  rw [hn]
  change (C,encode x.h,L+J,_) = _
  congr 3
  apply List.ext_getElem
  · simp
  · intro i hi hj
    let u : Fin (L+J) := ⟨i,by simpa using hj⟩
    have he (u : Fin (L+J)) : row (pack x bal cap loads C) u.val =
        (encode (base x u),encode (num x bal cap loads u),encode (scale u)) := by
      refine Fin.addCases (fun k => ?_) (fun j => ?_) u
      · simpa [base,num,scale] using row_cut x bal cap loads C k
      · simpa [base,num,scale] using row_load x bal cap loads C j
    simpa [u] using he u

def inputWidth (W V : Nat) : Nat :=
  max (CutNumeratorBatch.resultWidth W V) (CutWidthBatch.resultWidth W V)+3

private theorem members_length {V : Nat} (hcap : Build.capacity x≤2^V) (k : Fin L) :
    (x.cuts k).length≤2^V := by
  have hlen (us : List (Fin (n+m))) : us.length ≤ BuildRat.CutWidth.fee x us := by
    induction us with
    | nil => simp [BuildRat.CutWidth.fee]
    | cons u us ih =>
      have he : 1≤BuildRat.CutWidth.memberFee x u := by
        unfold BuildRat.CutWidth.memberFee
        split <;> omega
      simp only [List.length_cons,BuildRat.CutWidth.fee,List.map_cons,List.sum_cons] at *
      omega
  exact (hlen _).trans ((BuildRat.cutFee_le_capacity x k).trans hcap)

private theorem fits_of_within {w : Nat} {a : Words} (h : Guard.within (2^w) a) :
    Engine.SignedRatio.Fits a w := by
  have hp : 1≤2^w := Nat.one_le_two_pow
  unfold Guard.within Guard.cap at h
  rw [max_eq_right hp] at h
  exact ⟨h.1,h.2⟩

private theorem mass_fits {P D W V : Nat} (h : BuildRat.SourceWidth x P D W)
    (hcap : Build.capacity x≤2^V) (k : Fin L) :
    Engine.SignedRatio.Fits (encode (mass x k)) (inputWidth W V) := by
  have hs := CutWidthBatch.safe x h hcap (C := 2^(CutWidthBatch.resultWidth W V)) le_rfl
  have ht := hs.partials k ((CutWidthBatch.rows x k).length)
  rw [SegmentSums.accum_final,CutWidthBatch.rows_mass] at ht
  exact (fits_of_within ht).mono (by unfold inputWidth; omega)

private theorem numerator_fits {P D W V : Nat} (h : BuildRat.SourceWidth x P D W)
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hi : ∀ v, (x.inc v).length≤2^W)
    (hcap : Build.capacity x≤2^V) (k : Fin L) :
    Engine.SignedRatio.Fits (encode (numerator x bal cap k)) (inputWidth W V) := by
  have hs := CutNumeratorBatch.safe x bal cap h hr hi (members_length x hcap)
    (C := 2^(CutNumeratorBatch.resultWidth W V)) le_rfl
  have ht := hs.partials k (x.cuts k).length
  rw [SegmentSums.accum_final] at ht
  exact (fits_of_within ht).mono (by unfold inputWidth; omega)

theorem output_exact {P D W V C : Nat} (h : BuildRat.SourceWidth x P D W)
    (hr : BuildRat.ResidualCaps x P D W bal cap loads) (hi : ∀ v, (x.inc v).length≤2^W)
    (hcap : Build.capacity x≤2^V) (hc : 2^(Registers.width (inputWidth W V) 3)≤C) :
    output (pack x bal cap loads C) = List.ofFn (fun j : Fin (L+J) =>
      (1,encode (denominator x j),encode (offset x bal cap loads j))) := by
  unfold output
  rw [prepare_pack]
  have hW : W ≤ inputWidth W V := by
    unfold inputWidth CutNumeratorBatch.resultWidth VertexNumerator.resultWidth
    omega
  have h3 : 3 ≤ inputWidth W V := by unfold inputWidth; omega
  apply NormalizeBatch.build_exact hc ((width_fits h.step_width).mono hW)
  intro u
  refine Fin.addCases (fun k => ?_) (fun j => ?_) u
  · simp only [base,num,scale,Fin.addCases_left]
    refine ⟨mass_fits x h hcap k,numerator_fits x bal cap loads h hr hi hcap k,?_⟩
    exact (width_fits RatWidth.one).mono (by omega)
  · simp only [base,num,scale,Fin.addCases_right]
    have hl := (hr.load_den j).width h.grid_pos (hr.load_mag j) h.grid_le
      (show BuildRat.residualMagnitude W≤2^(10*W+6) from le_rfl)
    have hL : W+(10*W+6)+1 ≤ inputWidth W V := by
      unfold inputWidth CutNumeratorBatch.resultWidth VertexNumerator.resultWidth
      omega
    exact ⟨(width_fits (h.load_width j)).mono hW,(width_fits hl).mono hL,
      (width_fits (by norm_num [RatWidth] : RatWidth 3 4)).mono h3⟩

end BlockFlow.Impl.BuildWords.ColumnBatch
