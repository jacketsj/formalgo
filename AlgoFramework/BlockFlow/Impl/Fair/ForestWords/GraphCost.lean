import BlockFlow.Gen.ForestRoute.Words.Correct
import Engine.WordMetricRows
import Engine.Library.ForestWords.Retained

/-! The shared graph and postorder encodings have fixed structural
sizes. The oriented DFS's stable incidence preparation has a single
logarithmic address factor, and the remaining traversal is linear. -/
namespace BlockFlow.Impl.Fair.ForestWords
open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open Formalgo MachineKit.Control

variable {n m : Nat} (x : Euler.Input n m)

theorem pair_length {A B : Type} [Code A Nat] [Code B Nat] (z : A × B) :
    (words z).length=(words z.1).length+(words z.2).length := by
  change (words z.1++words z.2).length=_
  exact List.length_append

theorem graphWords_length : (words (ArcRowsWords.sourceInput x)).length=2*m+3 := by
  unfold ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
  rw [pair_length,pair_length,WordMetric.listLength _ (k := 2) (fun _ => rfl)]
  simp
  change 1+(1+(m*2+1))=_
  omega

theorem graphWords_fits {B : Nat} (hn : n ≤ B) (hm : m ≤ B) :
    WordMetric.Fits B (ArcRowsWords.sourceInput x) := by
  unfold ArcRowsWords.sourceInput NaturalIncidence.Endpoint.finiteInput
  exact WordMetric.prod (WordMetric.nat hn) (WordMetric.prod (WordMetric.nat hm)
    (WordMetric.ofFn hm (fun e => WordMetric.prod
      (WordMetric.nat ((x.graph.src e).isLt.le.trans hn))
      (WordMetric.nat ((x.graph.dst e).isLt.le.trans hn)))))

theorem postorderWords_length (p : Postorder n m) :
    (words (BlockFlow.Gen.ForestRoute.Words.postorderWords p)).length=n+p.vertices.length+2 := by
  unfold BlockFlow.Gen.ForestRoute.Words.postorderWords
  rw [pair_length,WordMetric.listLength _ (k := 1) (fun _ => rfl),
    WordMetric.listLength _ (k := 1) (fun _ => rfl)]
  simp
  omega

theorem postorderWords_fits (p : Postorder n m) {B : Nat}
    (hn : n ≤ B) (hm : 2*m ≤ B) (hp : p.vertices.length ≤ B) :
    WordMetric.Fits B (BlockFlow.Gen.ForestRoute.Words.postorderWords p) := by
  unfold BlockFlow.Gen.ForestRoute.Words.postorderWords
  refine WordMetric.prod (WordMetric.ofFn hn (fun v => WordMetric.nat ?_)) (WordMetric.list (by simp [hp]) ?_)
  · unfold BlockFlow.Gen.ForestRoute.Words.parentCode
    split
    · omega
    · next a he =>
      have h := ArcRowsWords.code_lt a
      omega
  · intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact WordMetric.nat (v.isLt.le.trans hn)

theorem log2_pow_le {v b : Nat} (h : v ≤ 2^b) : v.log2 ≤ b := by
  rw [Nat.log2_eq_log_two,← (Nat.log2_two_pow (n := b)),Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

/-- The graph stage uses a linear number of incidence cells, with
the logarithmic radix fee determined by the public vertex/edge cap. -/
theorem graphWork_le (mask : List Nat) {l : Nat} (hn : n ≤ 2^l) (hm : m ≤ 2^l) :
    Engine.Library.ForestWords.graphWork (ArcRowsWords.sourceInput x,mask)  ≤
      200*(n+m+1)*(l+1) := by
  let B := 2^l
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hb : n*(2*m+1)+2*m  ≤  2^(2*l+3) := by
    calc
      _  ≤  B*(2*B+1)+2*B := by gcongr
      _  ≤  8*(B*B) := by nlinarith only [hB,Nat.mul_le_mul_right B hB]
      _ = _ := by
        unfold B
        rw [show 2*l+3=3+l+l by omega, pow_add,pow_add]
        ring
  have hl : (n*(2*m+1)+2*m).log2+1 ≤ 2*l+4 := by have := log2_pow_le hb; omega
  unfold Engine.Library.ForestWords.graphWork ArcRowsWords.work
  change ((n*(2*m+1)+2*m).log2+1)*(5*(2*m)+18)+3*(2*m)+11+
    10*(2*m)+2*n+24+6*m+5+13*n+8*m+14 ≤ _
  have hprod := Nat.mul_le_mul_right (5*(2*m)+18) hl
  nlinarith

end BlockFlow.Impl.Fair.ForestWords
