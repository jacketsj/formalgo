import Engine.Library.MergeSort.Plan

/-!
# Charged finite index enumeration

Generate the suffix of a finite index range by one charged
cons for each index. The resulting full list is finRange;
there is no hidden repeated list mapping.
-/

namespace Engine.Method

/-- Build the final k indices in ascending order. -/
def finRangeTailPlan (n : ℕ) : (k : ℕ) → k ≤ n → Charged (List (Fin n))
  | 0, _ => Charged.pay 1 []
  | k + 1, h =>
    (finRangeTailPlan n k (by omega)).thenDo fun es =>
      Charged.pay 3 (⟨n - (k + 1), by omega⟩ :: es)

/-- Its entries are precisely the offset finite enumeration. -/
-- Sketch: The first entry uses offset n−k, and the recursive
-- tail's offset is one larger.
theorem finRangeTailPlan_value (n k : ℕ) (h : k ≤ n) :
    (finRangeTailPlan n k h).value =
      List.ofFn (fun i : Fin k => (⟨n - k + i.val, by omega⟩ : Fin n)) := by
  induction k with
  | zero => simp [finRangeTailPlan]
  | succ k ih =>
    simp only [finRangeTailPlan, Charged.thenDo_value, Charged.pay_value, List.ofFn_succ]
    rw [ih]
    congr 1
    congr 1
    funext i
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

/-- The recorded enumeration cost is linear in its length. -/
-- Sketch: Each cons pays three local events.
theorem finRangeTailPlan_cost (n k : ℕ) (h : k ≤ n) :
    (finRangeTailPlan n k h).cost = 3 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finRangeTailPlan, ih, Nat.mul_succ]

/-- The full finite index enumeration. -/
def finRangePlan (n : ℕ) : Charged (List (Fin n)) :=
  finRangeTailPlan n n le_rfl

/-- The actual enumeration is the mathematical finRange. -/
-- Sketch: The offset vanishes at full length.
@[simp] theorem finRangePlan_value (n : ℕ) :
    (finRangePlan n).value = List.finRange n := by
  rw [finRangePlan, finRangeTailPlan_value]
  simp [List.finRange]

/-- All finite index generation work is explicitly charged. -/
-- Sketch: Substitute the full length in the suffix cost formula.
@[simp] theorem finRangePlan_cost (n : ℕ) : (finRangePlan n).cost = 3 * n + 1 :=
  finRangeTailPlan_cost n n le_rfl

end Engine.Method
