import Engine.FixedGridError

/-! Explicit intermediate word-size bounds for the signed grid operations.
Products are formed before truncation. A bound on the decoded result alone
is therefore insufficient for safe word execution. These lemmas give an
absolute polynomial envelope, as well as the useful magnitude relation
for a canonical result kept on a fixed grid over several operations. -/

namespace Engine.FixedGrid

theorem part_le_magnitude (p : Parts) : p.1 ≤ magnitude p ∧ p.2 ≤ magnitude p := by
  unfold magnitude
  omega

theorem add_magnitude (p q : Parts) : magnitude (add p q) ≤ magnitude p + magnitude q := by
  apply (normalize_magnitude (p.1 + q.1, p.2 + q.2)).trans
  unfold magnitude
  omega

theorem sub_magnitude (p q : Parts) : magnitude (sub p q) ≤ magnitude p + magnitude q := by
  apply (normalize_magnitude (p.1 + q.2, p.2 + q.1)).trans
  unfold magnitude
  omega

/-- Both signed product components are bounded before subtraction and
division. Each individual product is at most its component sum. -/
theorem crossProducts_le (p q : Parts) :
    p.1 * q.1 + p.2 * q.2 ≤ magnitude p * magnitude q ∧
    p.1 * q.2 + p.2 * q.1 ≤ magnitude p * magnitude q := by
  unfold magnitude
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  omega

/-- Division must fit a scaled numerator before dividing by the magnitude
of the denominator. This holds also when the denominator is zero. -/
theorem divisionIntermediates_le (S : Nat) (p q : Parts) :
    magnitude (scale S (normalize p)) ≤ S * magnitude p ∧
    magnitude (normalize q) ≤ magnitude q := by
  rw [scale_magnitude]
  exact ⟨Nat.mul_le_mul_left _ (normalize_magnitude p), normalize_magnitude q⟩

/-- For inputs whose individual components and scale are bounded by M,
all products and component sums used by one scalar arithmetic call have
a common polynomial bound. The output is no larger than the indicated
additive, multiplicative or scaled-numerator envelope. -/
theorem singleCallBounds (S : Nat) (p q : Parts) (M : Nat)
    (hS : S ≤ M) (hp : p.1 ≤ M ∧ p.2 ≤ M) (hq : q.1 ≤ M ∧ q.2 ≤ M) :
    let W := 4 * (M + 1) ^ 2
    magnitude p + magnitude q < W ∧
    magnitude p * magnitude q < W ∧
    S * magnitude p < W := by
  have hp' : magnitude p ≤ 2*M := by unfold magnitude; omega
  have hq' : magnitude q ≤ 2*M := by unfold magnitude; omega
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · have h : magnitude p + magnitude q ≤ 4*M := by omega
    apply h.trans_lt
    nlinarith
  · have h := Nat.mul_le_mul hp' hq'
    apply h.trans_lt
    nlinarith
  · have h := Nat.mul_le_mul hS hp'
    apply h.trans_lt
    nlinarith

/-- In a canonical grid representation a real magnitude cap gives the
word numerator cap without any additional dependence on the number of
preceding scalar operations. -/
theorem magnitude_le_of_value_le (S : Nat) (hS : 0 < S) (p : Parts) (hp : canonical p)
    {M : ℝ} (hM : |value S p| ≤ M) : (magnitude p : ℝ) ≤ (S : ℝ) * M := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  rw [magnitude_eq_abs p hp]
  unfold value at hM
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs] at hM
  rwa [mul_comm] at hM

end Engine.FixedGrid
