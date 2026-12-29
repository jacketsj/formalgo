import BlockFlow.Impl.CMGGame.NaturalCapsRetain
import BlockFlow.Impl.CMGPrep.NaturalWeightsExact
import BlockFlow.Gen.GridBound
import Engine.WordMetricRows

/-! A common-grid numerator column has a physical canonical
reduction price linear in its length times the grid/value bit bound.
This counts the actual reduction instructions, also on zeros. -/

namespace BlockFlow.Impl.CMGGame.NaturalCapsWords
open Engine Engine.RationalWords Formalgo Formalgo.Lib.IR BlockFlow.Gen
open BlockFlow.Impl.CMGPrep.NaturalDegree

-- Sketch: Every nonnegative numerator is bounded by the product
-- of its positive common grid and the decoded magnitude.
theorem numerator_le {D M u : Nat} (hD : 0<D) (h : |numValue D u|≤M) : u≤D*M := by
  have hd : (0:ℚ)<D := by exact_mod_cast hD
  rw [abs_of_nonneg (by unfold numValue; positivity),numValue,div_le_iff₀ hd] at h
  exact_mod_cast (show (u:ℚ)≤(D:ℚ)*M by simpa [mul_comm] using h)

-- Sketch: A column of length t with same-grid magnitudes at most
-- 2^b has input code length t+3 and maximum word at most 2^b.
theorem capWork_sparse (D b : Nat) (us : List Nat) (hD : D≤2^b)
    (hu : ∀ u∈us,u≤2^b) (hlen : us.length+3≤2^b) :
    capWork (D,us)≤(36*(b+1)+64)*us.length+3 := by
  let x : ScaleBatch.Input := (us,1,D)
  have hf : WordMetric.Fits (2^b) x := WordMetric.prod
    (WordMetric.list (by omega) (fun u hu' => WordMetric.nat (hu u hu')))
    (WordMetric.prod (WordMetric.nat Nat.one_le_two_pow) (WordMetric.nat hD))
  have hcode : (Code.encode (Value := Nat) x).length≤2^b := by
    change ((Code.encode (Value := Nat) us) ++ Code.encode (Value := Nat) (1,D)).length≤_
    rw [List.length_append,WordMetric.listLength us (k := 1) (fun _=>rfl)]
    change us.length*1+1+2≤_
    omega
  have hm := WordMetric.metric_le hf hcode
  have hb := WordMetric.log_le hm
  rw [← Nat.log2_eq_log_two] at hb
  change us.length*(36*((inputMetric x).log2+1)+64)+2+1≤_
  have hstep := Nat.mul_le_mul_left us.length (show 36*((inputMetric x).log2+1)+64≤36*(b+1)+64 by omega)
  rw [Nat.mul_comm (36*(b+1)+64) us.length]
  omega

end BlockFlow.Impl.CMGGame.NaturalCapsWords
