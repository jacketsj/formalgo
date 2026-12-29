import Mathlib.Algebra.BigOperators.Fin

/-! Deterministic reductions over an explicit finite index range, with
mathematical specifications stated over `Fin`. -/

namespace Engine.IndexFold

open scoped BigOperators

/-- Sum the entries at indices from zero through `n - 1`. -/
def sum (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun s i => s + f i) 0

@[simp] theorem sum_zero (f : Nat → Nat) : sum 0 f = 0 := rfl

theorem sum_succ (n : Nat) (f : Nat → Nat) : sum (n + 1) f = sum n f + f n := by
  simp [sum, List.range_succ, List.foldl_append]

/-- The indexed sum agrees with the finite mathematical sum. -/
theorem sum_fin (n : Nat) (f : Nat → Nat) : sum n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_succ, Fin.sum_univ_castSucc, ih]
    simp

/-- Choose an index of a least value, keeping the previous choice on ties.
The empty range uses zero as its ordinary fallback. -/
def least (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun j i => if f i < f j then i else j) 0

@[simp] theorem least_zero (f : Nat → Nat) : least 0 f = 0 := rfl

theorem least_succ (n : Nat) (f : Nat → Nat) :
    least (n + 1) f = if f n < f (least n f) then n else least n f := by
  simp [least, List.range_succ, List.foldl_append]

/-- The chosen index lies in any nonempty input range. -/
theorem least_lt {n : Nat} (f : Nat → Nat) (hn : 0 < n) : least n f < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [least_succ]
    split
    · omega
    · by_cases hz : n = 0
      · simp [hz]
      · have h := ih (by omega)
        omega

/-- The least chosen value is no greater than the value at any valid index. -/
theorem least_le {n i : Nat} (f : Nat → Nat) (hi : i < n) : f (least n f) ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [least_succ]
    by_cases h : f n < f (least n f)
    · rw [if_pos h]
      by_cases hi' : i < n
      · exact h.le.trans (ih hi')
      · have he : i = n := by omega
        simp [he]
    · rw [if_neg h]
      by_cases hi' : i < n
      · exact ih hi'
      · have he : i = n := by omega
        simpa [he] using Nat.le_of_not_gt h

/-- Bundle the exact chosen natural index with its finite minimality property. -/
theorem least_fin {n : Nat} (f : Nat → Nat) (hn : 0 < n) :
    ∃ i : Fin n, i.val = least n f ∧ ∀ j : Fin n, f i.val ≤ f j.val :=
  ⟨⟨least n f, least_lt f hn⟩, rfl, fun j => least_le f j.isLt⟩

/-- Choose an index of a greatest value, keeping the previous choice on ties. -/
def greatest (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun j i => if f j < f i then i else j) 0

@[simp] theorem greatest_zero (f : Nat → Nat) : greatest 0 f = 0 := rfl

theorem greatest_succ (n : Nat) (f : Nat → Nat) :
    greatest (n + 1) f = if f (greatest n f) < f n then n else greatest n f := by
  simp [greatest, List.range_succ, List.foldl_append]

theorem greatest_lt {n : Nat} (f : Nat → Nat) (hn : 0 < n) : greatest n f < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [greatest_succ]
    split
    · omega
    · by_cases hz : n = 0
      · simp [hz]
      · have h := ih (by omega)
        omega

theorem le_greatest {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ f (greatest n f) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [greatest_succ]
    by_cases h : f (greatest n f) < f n
    · rw [if_pos h]
      by_cases hi' : i < n
      · exact (ih hi').trans h.le
      · have he : i = n := by omega
        simp [he]
    · rw [if_neg h]
      by_cases hi' : i < n
      · exact ih hi'
      · have he : i = n := by omega
        simpa [he] using Nat.le_of_not_gt h

/-- Bundle the exact chosen natural index with its finite maximality property. -/
theorem greatest_fin {n : Nat} (f : Nat → Nat) (hn : 0 < n) :
    ∃ i : Fin n, i.val = greatest n f ∧ ∀ j : Fin n, f j.val ≤ f i.val :=
  ⟨⟨greatest n f, greatest_lt f hn⟩, rfl, fun j => le_greatest f j.isLt⟩

end Engine.IndexFold
