import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Finite pairings, interchange of row and column sums, and elementary
bounds on weighted sums. -/

namespace Engine.FinitePairing

open scoped BigOperators

variable {R ι κ : Type*} [Fintype ι] [Fintype κ]

-- These reductions take their scalar type from the arguments. In a
-- larger field expression, coerce the resulting scalar. Propagating
-- the field back into the input would instead ask for a vector cast.
/-- Pair two finite families by the sum of their pointwise products. -/
@[elab_without_expected_type]
def pair [Semiring R] (x y : ι → R) : R := ∑ i, x i * y i

/-- The action of a rectangular family on a vector. -/
@[elab_without_expected_type]
def mulVec [Semiring R] (a : ι → κ → R) (x : κ → R) (i : ι) : R := ∑ j, a i j * x j

/-- Exchange the two indices of a rectangular family. -/
def transpose (a : ι → κ → R) (j : κ) (i : ι) : R := a i j

/-- The sum of the entries of a finite family. -/
@[elab_without_expected_type]
def total [AddCommMonoid R] (x : ι → R) : R := ∑ i, x i

@[simp] theorem pair_const [Semiring R] (x : ι → R) (b : R) :
    pair x (fun _ => b) = total x * b := by
  simp only [pair, total, Finset.sum_mul]

section Ordered
variable [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Interchange two finite sums, transposing the rectangular family. -/
theorem adjoint (a : ι → κ → R) (x : κ → R) (w : ι → R) :
    pair w (mulVec a x) = pair x (mulVec (transpose a) w) := by
  simp only [pair, mulVec, transpose, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ac_rfl

/-- Nonnegative weights preserve pointwise inequalities. -/
theorem pair_mono (x y z : ι → R) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, y i ≤ z i) :
    pair x y ≤ pair x z :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx i)

/-- For a strict sum inequality, compare positive weights and require
strict inequality at one of them. -/
theorem pair_lt_pair (x y z : ι → R) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, 0 < x i → y i ≤ z i) (strict : ∃ i, 0 < x i ∧ y i < z i) :
    pair x y < pair x z := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : 0 < x i
    · exact mul_le_mul_of_nonneg_left (h i hi) (hx i)
    · have hz : x i = 0 := le_antisymm (le_of_not_gt hi) (hx i)
      simp [hz]
  · obtain ⟨i, hp, hl⟩ := strict
    exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hl hp⟩

theorem pair_nonneg (x y : ι → R) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    0 ≤ pair x y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)

theorem total_nonneg (x : ι → R) (hx : ∀ i, 0 ≤ x i) : 0 ≤ total x :=
  Finset.sum_nonneg fun i _ => hx i

/-- A uniform upper bound on entries gives a bound on their weighted sum. -/
theorem pair_le (x y : ι → R) (b : R) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ b) :
    pair x y ≤ total x * b := by
  simpa only [pair_const] using pair_mono x y (fun _ => b) hx hy

/-- The corresponding uniform lower bound. -/
theorem le_pair (x y : ι → R) (c : R) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, c ≤ y i) :
    total x * c ≤ pair x y := by
  simpa only [pair_const] using pair_mono x (fun _ => c) y hx hy

/-- Row upper bounds and transposed column lower bounds compare the
weighted totals after interchanging the two sums. -/
theorem interchange_le (a : ι → κ → R) (x : κ → R) (w : ι → R) (b c : R)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, 0 ≤ w i)
    (upper : ∀ i, mulVec a x i ≤ b) (lower : ∀ j, c ≤ mulVec (transpose a) w j) :
    total x * c ≤ total w * b :=
  (le_pair x _ c hx lower).trans ((adjoint a x w).symm.le.trans (pair_le w _ b hw upper))

end Ordered

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem exists_pos_weight (x : ι → R) (hx : ∀ i, 0 ≤ x i) (ht : 0 < total x) :
    ∃ i, 0 < x i := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hx i)).mp ht
  exact ⟨i, hi⟩

/-- Some coordinate of positive weight is at most the weighted mean. -/
theorem exists_le_mean (x y : ι → R) (hx : ∀ i, 0 ≤ x i) (ht : 0 < total x) :
    ∃ i, 0 < x i ∧ y i ≤ pair x y / total x := by
  classical
  by_contra hn
  have hstrict : ∀ i, 0 < x i → pair x y / total x < y i :=
    fun i hi => lt_of_not_ge (fun hl => hn ⟨i, hi, hl⟩)
  obtain ⟨i, hi⟩ := exists_pos_weight x hx ht
  have hs := pair_lt_pair x (fun _ => pair x y / total x) y hx
    (fun j hj => (hstrict j hj).le) ⟨i, hi, hstrict i hi⟩
  rw [pair_const, mul_comm (total x), div_mul_cancel₀ _ ht.ne'] at hs
  exact (lt_irrefl _) hs

/-- Some coordinate of positive weight is at least the weighted mean. -/
theorem exists_mean_le (x y : ι → R) (hx : ∀ i, 0 ≤ x i) (ht : 0 < total x) :
    ∃ i, 0 < x i ∧ pair x y / total x ≤ y i := by
  classical
  by_contra hn
  have hstrict : ∀ i, 0 < x i → y i < pair x y / total x :=
    fun i hi => lt_of_not_ge (fun hl => hn ⟨i, hi, hl⟩)
  obtain ⟨i, hi⟩ := exists_pos_weight x hx ht
  have hs := pair_lt_pair x y (fun _ => pair x y / total x) hx
    (fun j hj => (hstrict j hj).le) ⟨i, hi, hstrict i hi⟩
  rw [pair_const, mul_comm (total x), div_mul_cancel₀ _ ht.ne'] at hs
  exact (lt_irrefl _) hs

end Engine.FinitePairing
