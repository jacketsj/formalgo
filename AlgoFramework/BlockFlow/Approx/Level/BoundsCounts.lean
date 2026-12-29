import BlockFlow.Approx.Level.Params

/-!
# Explicit polylogarithmic round and depth bounds for a level

LRW §5.4 with D19/D22 constants. If n,m≤B, capacities lie in [1,B+1],
and the per-game failure target is (B+1)⁻ʳ, the mass envelope M=n m W
is at most (B+1)³. Let L=1+clog₂(B+1). Then the actual round budget is
≤829440 (r+8)L² and the recursion depth is ≤36 times that bound times L.
Both bounds use the integer ceiling-logarithm schedule already defined by
the game and the level, rather than assuming an asymptotic size relation.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Positive ceiling-logarithm factor at size envelope B+1. -/
def logCount (B : ℕ) : ℕ := Nat.clog 2 (B + 1) + 1

/-- Explicit quadratic logarithmic upper bound on T. -/
def roundBound (B r : ℕ) : ℕ := 829440 * (r + 8) * logCount B ^ 2

/-- Explicit cubic logarithmic upper bound on the depth count. -/
def depthBound (B r : ℕ) : ℕ := 36 * roundBound B r * logCount B

-- Sketch: Add one to a nonnegative natural logarithm count.
theorem logCount_pos (B : ℕ) : 0 < logCount B := by unfold logCount; omega

-- Sketch: The constant and r+8 factors are positive, and logCount≥1.
theorem roundBound_ge (B r : ℕ) : 3 ≤ roundBound B r := by
  unfold roundBound
  have hL : 1 ≤ logCount B := logCount_pos B
  calc
    3 ≤ 829440 * 8 * 1 := by decide
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.one_le_pow _ _ hL)

-- Sketch: The level mass envelope is the product n*m*W, each factor at most B+1.
theorem mass_bound (p : Params G c) (B : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) : p.M ≤ ((B : ℝ) + 1) ^ 3 := by
  have hn' : (n : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ B + 1)
  have hm' : (m : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ B + 1)
  unfold Params.M
  calc
    _ ≤ ((B : ℝ) + 1) * ((B : ℝ) + 1) * ((B : ℝ) + 1)  := by gcongr; exact p.W_nonneg
    _ = _ := by ring

-- Sketch: Apply the explicit small-potential schedule bound with D=M≤(B+1)³.
-- Its batch factor is 138240·6L, and the remaining factor
-- 2 + clog₂(B+1)(r+6) is at most (r+8)L.
theorem Params.T_le_roundBound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    p.T ≤ roundBound B r := by
  unfold Params.T
  rw [hδ]
  have hM0 : 0 ≤ p.M := mul_nonneg (by positivity) p.W_nonneg
  have hbound := cmgRoundBudget_polylog n B 3 r hM0 hn (mass_bound p B hn hm hW)
  apply hbound.trans
  apply max_le (roundBound_ge B r)
  let k := Nat.clog 2 (B + 1)
  have hfac : 2 + k * (3 + r + 3) ≤ (r + 8) * logCount B := by
    have h1 : k * (3 + r + 3) ≤ k * (r + 8) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ≤ r + 8 := by omega
    calc
      _ ≤ (r + 8) + k * (r + 8) := Nat.add_le_add h2 h1
      _ = _ := by unfold logCount k; ring
  calc
    _ ≤ 138240 * cmgLambdaNat B * ((r + 8) * logCount B) := Nat.mul_le_mul_left _ hfac
    _ = _ := by unfold cmgLambdaNat roundBound logCount; ring

-- Sketch: Since M≤(B+1)³≤(2^k)³, its ratio against 1/2 is at most
-- 2^(1+3k), where k=clog₂(B+1). Its dyadic halvings count is at most 1+3k≤3L.
theorem Params.halvings_le_logCount (p : Params G c) (B : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) : halvingsFor p.M (1 / 2) ≤ 3 * logCount B := by
  let k := Nat.clog 2 (B + 1)
  have hX : (B : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
    unfold k
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (B + 1)
  have hratio : p.M / (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 + k * 3) := by
    calc
      _ = 2 * p.M := by ring
      _ ≤ 2 * ((B : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left (mass_bound p B hn hm hW) (by norm_num)
      _ ≤ 2 * ((2 : ℝ) ^ k) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX _) (by norm_num)
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  have hceil : ⌈p.M / (1 / 2 : ℝ)⌉₊ ≤ 2 ^ (1 + k * 3) :=
    Nat.ceil_le.mpr (by exact_mod_cast hratio)
  have hhalv : halvingsFor p.M (1 / 2) ≤ 1 + k * 3 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hceil
  refine hhalv.trans ?_
  unfold logCount k
  omega

-- Sketch: Multiply the T envelope by the depth batch factor 12 and the halvings
-- envelope 3L. This is the specified cubic bound on the level recursion depth.
theorem Params.depth_le_depthBound (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r) :
    p.depth ≤ depthBound B r := by
  unfold Params.depth depthBound
  calc
    _ ≤ (12 * roundBound B r) * (3 * logCount B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (p.T_le_roundBound B r hn hm hW hδ))
        (p.halvings_le_logCount B hn hm hW)
    _ = _ := by ring

end BlockFlow.Approx.Level
