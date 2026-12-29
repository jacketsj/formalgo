import BlockFlow.Impl.Fair.ForestWords.GraphCost
import BlockFlow.Impl.Fair.ForestWords.RouteExact

/-! Exact route accounting. Each postorder position has at most one
guarded addition and constant indexed work. The input metric includes
the original endpoint and parent arrays, the postorder and the
actual canonical demand words. -/
namespace BlockFlow.Impl.Fair.ForestWords.Route
open Engine Engine.Library Engine.RationalWords Engine.Library.RationalForestRoute
open BlockFlow.Gen BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Impl.Finite.RationalService (width_fits)

variable {n m A W l C : Nat} (x : Euler.Input n m) (p : Postorder n m)
variable (b : Fin n → ℚ)

theorem sourceWords_length : (words (sourceInput x p b C)).length=
    2*m+4*n+p.vertices.length+7 := by
  unfold sourceInput
  rw [pair_length]
  change (words (ArcRowsWords.sourceInput x,BlockFlow.Gen.ForestRoute.Words.postorderWords p)).length+
    (words (C,List.ofFn (fun i => encode (b i)))).length=_
  rw [pair_length (ArcRowsWords.sourceInput x,BlockFlow.Gen.ForestRoute.Words.postorderWords p),
    pair_length (C,List.ofFn (fun i => encode (b i)))]
  change (words (ArcRowsWords.sourceInput x)).length+
    (words (BlockFlow.Gen.ForestRoute.Words.postorderWords p)).length+
    (1+(words (List.ofFn (fun i => encode (b i)))).length)=_
  rw [graphWords_length,postorderWords_length,WordMetric.listLength _ (k := 3) (fun _ => rfl),
    List.length_ofFn]
  omega


/-- Full physical rational route price with the arithmetic cap
charged only through its binary logarithm. No width growth depends
on the number of already completed postorder vertices. -/
theorem source_total_le (hC : C ≤ 2^A) :
    total work (sourceInput x p b C)  ≤
      200*(n+m+p.vertices.length+1)*(A+1) := by
  have hcap : Guard.cap C ≤ 2^A := max_le (Nat.pow_pos (by decide)) hC
  have hl := log2_pow_le hcap
  unfold total
  rw [sourceWords_length]
  have hlen : (sourceInput x p b C).1.2.2.length=p.vertices.length := by
    simp [sourceInput,BlockFlow.Gen.ForestRoute.Words.postorderWords]
  unfold work
  rw [hlen]
  change 3*m+p.vertices.length*(24*((Guard.cap C).log2+1)+71+5)+8+
    (2*m+4*n+p.vertices.length+7)+1 ≤ _
  have hp := Nat.mul_le_mul_left p.vertices.length hl
  nlinarith

theorem source_metric_le (hn : n ≤ 2^l) (hm : m ≤ 2^l) (hp : p.vertices.length ≤ 2^l)
    (hC : C ≤ 2^A) (hb : ∀ v, RatWidth W (b v)) :
    inputMetric (sourceInput x p b C) ≤ 2^(A+W+l+5) := by
  have hL : 2^l ≤ 2^(A+W+l+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hA : 2^A ≤ 2^(A+W+l+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW : 2^W ≤ 2^(A+W+l+5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hM : 2*m ≤ 2^(A+W+l+5) := by
    calc
      _  ≤  2*2^l := Nat.mul_le_mul_left 2 hm
      _ = 2^(l+1) := by rw [pow_succ,Nat.mul_comm]
      _  ≤  _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · unfold sourceInput
    exact WordMetric.prod (WordMetric.prod (graphWords_fits x (hn.trans hL) (hm.trans hL))
      (postorderWords_fits p (hn.trans hL) hM (hp.trans hL)))
      (WordMetric.prod (WordMetric.nat (hC.trans hA))
        (WordMetric.ofFn (hn.trans hL) (fun v => WordMetric.ratio (width_fits (hb v)) hW)))
  · rw [sourceWords_length]
    have hB : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
    calc
      _  ≤  16*2^l := by omega
      _ = 2^(l+4) := by rw [pow_add,Nat.mul_comm]; rfl
      _  ≤  _ := Nat.pow_le_pow_right (by decide) (by omega)

end BlockFlow.Impl.Fair.ForestWords.Route
