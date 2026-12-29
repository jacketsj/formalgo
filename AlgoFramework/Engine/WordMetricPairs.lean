import Engine.WordMetric

/-! Separate actual encoded-frame metric bounds for products.
Each component's word maximum and length contribute at most
its own metric. -/
namespace Engine.WordMetric
open Formalgo Formalgo.Lib.IR

-- Sketch: The encoded product is the concatenation. Both its
-- word maximum and the sum of component lengths satisfy the bound.
theorem metric_pair_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric (a,b)≤inputMetric a+inputMetric b := by
  apply metric_le
  · exact prod (fun w hw=>(le_inputMetric a hw).trans (Nat.le_add_right _ _))
      (fun w hw=>(le_inputMetric b hw).trans (Nat.le_add_left _ _))
  · change (Code.encode (Value:=ℕ) a ++ Code.encode (Value:=ℕ) b).length≤_
    rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric _) (length_le_inputMetric _)

-- Sketch: A component occupies a sublist of the actual product.
theorem metric_fst_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric a≤inputMetric (a,b) := by
  apply metric_le
  · intro w hw
    exact le_inputMetric (a,b) (List.mem_append_left _ hw)
  · have h := length_le_inputMetric (a,b)
    change (Code.encode (Value:=ℕ) a ++ Code.encode (Value:=ℕ) b).length≤_ at h
    rw [List.length_append] at h
    omega

theorem metric_snd_le {A B : Type} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric b≤inputMetric (a,b) := by
  apply metric_le
  · intro w hw
    exact le_inputMetric (a,b) (List.mem_append_right _ hw)
  · have h := length_le_inputMetric (a,b)
    change (Code.encode (Value:=ℕ) a ++ Code.encode (Value:=ℕ) b).length≤_ at h
    rw [List.length_append] at h
    omega

-- Sketch: The natural encoder has exactly one stored word.
@[simp] theorem metric_nat (x : ℕ) : inputMetric x=max x 1 := rfl

end Engine.WordMetric
