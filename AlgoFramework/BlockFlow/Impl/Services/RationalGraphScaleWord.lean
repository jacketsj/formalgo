import Engine.RationalScaleBatchWord
import BlockFlow.Impl.Services.RationalGraphMeasured

/-! # Physical preparation of scaled split capacities

The finite primal point stores natural numerators on one shared
grid. The graph service multiplies the same grid weights by its
public dyadic factor. A compiled batch realizes the original
scaled vector with one canonical reduction per stored numerator.
-/

namespace BlockFlow.Impl.Services

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Impl.Hierarchy
open Formalgo.Lib.IR

variable {m : Nat}

def scaleWordsInput (num : Fin m → Nat) (S ell : Nat) : ScaleBatch.Input :=
  (List.ofFn num,2^(25*ell),S)

-- Sketch: The packed source list preserves original edge order;
-- the exact scaled value is the eager graph service's capacity.
theorem scaleWordsInput_values (num : Fin m → Nat) (S ell : Nat) :
    ScaleBatch.values (scaleWordsInput num S ell) =
      List.ofFn (fun e => encode
        (Method.readVector (rationalScalePlan (fun e => (num e : ℚ)/S) ell).value e)) := by
  rw [scaleWordsInput,ScaleBatch.values_encode,rationalScalePlan_value]
  rw [List.map_ofFn]
  congr 1
  funext e
  push_cast
  rfl

-- Sketch: The raw input has one natural per edge and three
-- header words. All fit the same publicly supplied cap.
theorem scaleWordsInput_metric {num : Fin m → Nat} {S ell w : Nat}
    (hm : m ≤ 2^w) (hz : 2^(25*ell) ≤ 2^w) (hS : S ≤ 2^w)
    (hu : ∀ e, num e ≤ 2^w) :
    inputMetric (scaleWordsInput num S ell) ≤ 2^(w+2) := by
  have hp : 2^w ≤ 2^(w+2) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · apply WordMetric.prod
    · apply WordMetric.list (by simpa using hm.trans hp)
      intro u h
      obtain ⟨e,rfl⟩ := List.mem_ofFn.mp h
      exact WordMetric.nat ((hu e).trans hp)
    · exact WordMetric.prod (WordMetric.nat (hz.trans hp)) (WordMetric.nat (hS.trans hp))
  · change (((List.ofFn num).length :: (List.ofFn num).flatMap (fun u => [u])) ++
      [2^(25*ell),S]).length ≤ _
    simp only [List.flatMap_singleton',List.length_append,List.length_cons,List.length_ofFn,List.length_nil]
    change m+1+2 ≤ _
    rw [pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := w)
    omega

-- Sketch: The actual batch fee is linear in edge count and in
-- the common input bit bound, even on the empty graph.
theorem scaleWordsInput_work {num : Fin m → Nat} {S ell w : Nat}
    (hm : m ≤ 2^w) (hz : 2^(25*ell) ≤ 2^w) (hS : S ≤ 2^w)
    (hu : ∀ e, num e ≤ 2^w) :
    ScaleBatch.work (scaleWordsInput num S ell) ≤ m*(36*(w+3)+64)+2 := by
  have hl := WordMetric.log_le (scaleWordsInput_metric hm hz hS hu)
  rw [← Nat.log2_eq_log_two] at hl
  unfold ScaleBatch.work
  have hlen : (scaleWordsInput num S ell).1.length = m := List.length_ofFn
  rw [hlen]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

end BlockFlow.Impl.Services
