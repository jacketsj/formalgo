import BlockFlow.Impl.Fair.ForestWords.GraphCost
import BlockFlow.Impl.Fair.ForestWords.MaximumExact
import BlockFlow.Impl.RationalOrderWord

/-! The compiled maximum forest has a near-linear structural price.
The stable rational order costs one logarithmic arithmetic factor;
Kruskal and oriented incidence ordering use the logarithmic vertex
and edge bounds. The entire primitive input code is charged. -/
namespace BlockFlow.Impl.Fair.ForestWords.Maximum
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m W l : Nat} (x : Euler.Input n m) (c : Fin m → ℚ)

theorem sourceWords_length : (words (sourceInput x c W)).length=5*m+5 := by
  unfold sourceInput
  rw [pair_length]
  change (words (ArcRowsWords.sourceInput x)).length+
    (words (List.ofFn (fun e => encode (c e)),2^W)).length=_
  rw [graphWords_length,pair_length]
  change 2*m+3+((words (List.ofFn (fun e => encode (c e)))).length+1)=_
  rw [WordMetric.listLength _ (k := 3) (fun _ => rfl),List.length_ofFn]
  omega


/-- Includes allocation, all indexed unions, stable sorting and DFS
through the exact represented input. -/
theorem source_total_le (hn : n ≤ 2^l) (hm : m ≤ 2^l) :
    total work (sourceInput x c W)  ≤  500*(n+m+1)*(W+l+1) := by
  have hsort := RationalOrder.total_le (fun e => -c e) W
  have hsort' : Rank.Sort.work (sortInput (sourceInput x c W)) ≤ 54*(m+1)*(W+1) := by
    rw [sortInput_source]
    unfold total at hsort
    omega
  have horder : (ordered (sourceInput x c W)).2.length=m := by
    rw [order_length]
    simp [sourceInput]
  have hscan : UnionFindWords.Kruskal.work (ordered (sourceInput x c W)) ≤
      30*(n+m+1)*(l+1) := by
    unfold UnionFindWords.Kruskal.work UnionFindWords.Kruskal.limit
      UnionFindWords.Kruskal.n UnionFindWords.Kruskal.m
    rw [horder]
    change 4*n+m+2*(n.log2+1)+20+(2*(n.log2+1)+13)*m ≤ _
    have hl := log2_pow_le hn
    have hp := Nat.mul_le_mul_right m hl
    nlinarith
  have hg : Engine.Library.ForestWords.graphWork (selected (sourceInput x c W)) ≤
      200*(n+m+1)*(l+1) := by
    change Engine.Library.ForestWords.graphWork
      (ArcRowsWords.sourceInput x,(selected (sourceInput x c W)).2) ≤ _
    exact graphWork_le x _ hn hm
  unfold total work
  rw [sourceWords_length]
  have hv : (sourceInput x c W).2.1.length=m := by simp [sourceInput]
  rw [hv]
  nlinarith

/-- The actual input metric is at most the stated dyadic width.
The generic TD word-size lemma therefore gives affine logarithmic
word length for the compiled maximum forest. -/
theorem source_metric_le (hn : n ≤ 2^l) (hm : m ≤ 2^l) (h : ∀ e, RatWidth W (c e)) :
    inputMetric (sourceInput x c W) ≤ 2^(W+l+4) := by
  have hl : 2^l ≤ 2^(W+l+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw : 2^W ≤ 2^(W+l+4) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · unfold sourceInput
    exact WordMetric.prod (graphWords_fits x (hn.trans hl) (hm.trans hl))
      (WordMetric.prod (WordMetric.ofFn (hm.trans hl) (fun e => WordMetric.ratio (width_fits (h e)) hw))
        (WordMetric.nat hw))
  · rw [sourceWords_length]
    have hB : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
    calc
      _  ≤  16*2^l := by omega
      _ = 2^(l+4) := by rw [pow_add,Nat.mul_comm]; rfl
      _  ≤  _ := Nat.pow_le_pow_right (by decide) (by omega)

end BlockFlow.Impl.Fair.ForestWords.Maximum
