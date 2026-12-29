import Engine.FinitePairing

/-! Factor common scales out of finite sums and rectangular products,
and bound totals using pointwise comparisons. -/

namespace Engine.FinitePairing

open scoped BigOperators

variable {R ι κ : Type*} [Fintype ι] [Fintype κ]

section Field

variable [Field R]

/-- Divide every coordinate by the same scalar. -/
theorem total_div (x : ι → R) (b : R) :
    total (fun i => x i / b) = total x / b := by
  simp only [total, div_eq_mul_inv, Finset.sum_mul]

/-- The common divisor of the right-hand vector factors out of a pairing. -/
theorem pair_div_right (x y : ι → R) (b : R) :
    pair x (fun i => y i / b) = pair x y / b := by
  simp only [pair, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

omit [Fintype ι] in
/-- Scaling the vector by division scales each row's product equally. -/
theorem mulVec_div (a : ι → κ → R) (x : κ → R) (b : R) (i : ι) :
    mulVec a (fun j => x j / b) i = mulVec a x i / b :=
  pair_div_right (a i) x b

end Field

/-- The total of a constant vector is its value repeated once per coordinate. -/
@[simp] theorem total_const [AddCommMonoid R] (b : R) :
    total (fun _ : ι => b) = Fintype.card ι • b := by
  simp [total]

omit [Fintype ι] in
/-- Cast a natural rectangular product into any semiring. -/
@[simp] theorem cast_mulVec [Semiring R] (a : ι → κ → Nat) (x : κ → Nat) (i : ι) :
    ((mulVec a x i : Nat) : R) =
      mulVec (fun i j => (a i j : R)) (fun j => (x j : R)) i := by
  simp only [mulVec, Nat.cast_sum, Nat.cast_mul]

section Ordered

variable [Semiring R] [Preorder R] [AddLeftMono R]

/-- A pointwise upper bound times the number of coordinates bounds the total. -/
theorem total_le_card_mul (x : ι → R) (b : R) (upper : ∀ i, x i ≤ b) :
    total x ≤ (Fintype.card ι : R) * b := by
  calc
    total x ≤ total (fun _ : ι => b) := Finset.sum_le_sum (fun i _ => upper i)
    _ = _ := by rw [total_const, nsmul_eq_mul]

/-- A pointwise lower bound times the number of coordinates bounds the
total from below. -/
theorem card_mul_le_total (x : ι → R) (b : R) (lower : ∀ i, b ≤ x i) :
    (Fintype.card ι : R) * b ≤ total x := by
  calc
    (Fintype.card ι : R) * b = total (fun _ : ι => b) := by rw [total_const, nsmul_eq_mul]
    _ ≤ total x := Finset.sum_le_sum (fun i _ => lower i)

end Ordered

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Fintype ι] in
/-- A positive uniform upper bound on the row products normalizes them
to at most one. -/
theorem mulVec_div_le_one (a : ι → κ → R) (x : κ → R) {b : R} (hb : 0 < b)
    (upper : ∀ i, mulVec a x i ≤ b) :
    ∀ i, mulVec a (fun j => x j / b) i ≤ 1 := by
  intro i
  rw [mulVec_div, div_le_iff₀ hb, one_mul]
  exact upper i

end OrderedField
end Engine.FinitePairing

