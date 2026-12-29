import BlockFlow.Approx.Level.AuxBoundsCalls
import BlockFlow.Gen.CutOverlap

/-!
# Response counts in a fair-pair call

D26 uses a multiplicative-weights solver for each residual call and
each symmetric correction call. Their index type consists of both signs
of the fixed cut rows and one additional row. Its cardinality is bounded
by the per-vertex overlap and singleton coverage of the auxiliary list.
The inverse learning rate is 36 times the inverse error tolerance.
-/

namespace BlockFlow.Approx.Level

open BlockFlow.Gen BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- Number of signed constraints, including the extra progress or empty row. -/
def fairRowsBound (B : ℕ) : ℕ := 2 * ((levelCountBound B + 1) * (B + 3) + 1)

/-- Inverse error tolerance of the outer residual primitive. -/
def invFairAccuracyBound (B r : ℕ) : ℕ :=
  24 * fairCallsBound B r * auxQualityBound B r * invEpsBound B r

/-- Response bound of one outer residual call. -/
def residualMWUBound (B r : ℕ) : ℕ := 8 * logCount B * (36 * invFairAccuracyBound B r) ^ 2

/-- Response bound of one symmetric correction call. Its error tolerance is 1/(2q). -/
def correctionMWUBound (B r : ℕ) : ℕ := 8 * logCount B * (72 * auxQualityBound B r) ^ 2

/-- Total number of multiplicative-weights responses for a fair-pair call:
outer residual calls plus the dyadic number of symmetric corrections. -/
def fairResponsesBound (B r : ℕ) : ℕ :=
  fairCallsBound B r * residualMWUBound B r + 2 * logCount B * correctionMWUBound B r

-- Sketch: Nonempty cuts charge at least one incidence, so overlap bounds their
-- number by (L+1)(n+3). Append the extra row and account for both signs.
theorem fairRows_le_bound (B : ℕ) (hn : n ≤ B) {L : ℕ} (hL : L ≤ levelCountBound B)
    {cuts : List (Finset (Fin (n + 3)))} (h : Overlap cuts (L + 1))
    (hne : ∀ C ∈ cuts, C.Nonempty) : Fintype.card (Option (Fin cuts.length) × Bool) ≤ fairRowsBound B := by
  have hlen := h.length_le hne
  have h' := hlen.trans (Nat.mul_le_mul (Nat.succ_le_succ hL) (Nat.add_le_add_right hn 3))
  change cuts.length ≤ (levelCountBound B + 1) * (B + 3) at h'
  unfold fairRowsBound
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  exact (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h' 1))

-- Sketch: The row envelope is at most 32·logCount·(B+1), and both variable
-- factors are bounded by powers of two. Thus one plus its ceiling logarithm
-- is at most 8 logCount.
theorem fairRowsLog_le (B : ℕ) : Nat.clog 2 (fairRowsBound B) + 1 ≤ 8 * logCount B := by
  let X := B + 1
  let L := logCount B
  have hL : 1 ≤ L := logCount_pos B
  have hX : 1 ≤ X := by unfold X; omega
  have hcnt : levelCountBound B + 1 ≤ 5 * L := by unfold levelCountBound L at *; omega
  have hV : B + 3 ≤ 3 * X := by unfold X; omega
  have hprod : 1 ≤ L * X := Nat.mul_le_mul hL hX
  have hb : fairRowsBound B ≤ 32 * L * X := by
    unfold fairRowsBound
    calc
      _ ≤ 2 * (5 * L * (3 * X) + 1) := Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.mul_le_mul hcnt hV) _)
      _ = 30 * (L * X) + 2 := by ring
      _ ≤ 32 * (L * X) := by omega
      _ = _ := by ring
  have hxpow : X ≤ 2 ^ Nat.clog 2 X := Nat.le_pow_clog (by decide) _
  have hlpow : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hbpow : fairRowsBound B ≤ 2 ^ (5 + L + Nat.clog 2 X) := by
    calc
      _ ≤ 32 * L * X := hb
      _ ≤ (2 ^ 5) * (2 ^ L) * (2 ^ Nat.clog 2 X) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) hlpow) hxpow
      _ = _ := by simp [pow_add]
  have hclog := Nat.clog_le_of_le_pow hbpow
  unfold X L logCount at *
  omega

-- Sketch: Invert the tolerance formula to get 24Nq/ε, then substitute the
-- envelopes of N, q, and the inverse fairness tolerance.
theorem Params.invFairAccuracy_le (p : Params G c) (B r : ℕ) (hn : n ≤ B) (hm : m ≤ B)
    (hW : p.W ≤ (B : ℝ) + 1) (hδ : p.δ = 1 / ((B : ℝ) + 1) ^ r)
    {N : ℕ} {q : ℝ} (hN : N ≤ fairCallsBound B r) (hq0 : 0 ≤ q) (hq : q ≤ auxQualityBound B r) :
    1 / Fair.accuracy p.ε q N ≤ (invFairAccuracyBound B r : ℝ) := by
  have hN' : (N : ℝ) ≤ fairCallsBound B r := by exact_mod_cast hN
  have h₁ := mul_le_mul_of_nonneg_left hN' (show (0 : ℝ) ≤ 24 by norm_num)
  have hN0 : (0 : ℝ) ≤ 24 * (fairCallsBound B r : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h₁ hq hq0 hN0
  have hq0' : (0 : ℝ) ≤ (auxQualityBound B r : ℝ) := Nat.cast_nonneg _
  have h₃ := mul_le_mul h₂ (p.invEps_le B r hn hm hW hδ)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) p.ε_pos.le) (mul_nonneg hN0 hq0')
  unfold Fair.accuracy invFairAccuracyBound
  rw [one_div_div]
  push_cast
  simpa only [div_eq_mul_inv, one_mul] using h₃

-- Sketch: In the explicit MWU count, the logarithmic factor is bounded by the
-- row count envelope and the inverse squared learning rate is at most (36E)^2.
-- Its ceiling is therefore bounded by this integer square.
theorem fairMWURounds_le (B : ℕ) {num E : ℕ} {η : ℝ} (hrows : num ≤ fairRowsBound B)
    (hη : 0 < η) (hInv : 1 / η ≤ E) : Weights.rounds num (η / 36) ≤ 8 * logCount B * (36 * E) ^ 2 := by
  have hlog := (Nat.succ_le_succ (Nat.clog_mono_right _ hrows)).trans (fairRowsLog_le B)
  have hsq : 1 / (η / 36) ^ 2 ≤ ((36 * E : ℕ) : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hInv (show (0 : ℝ) ≤ 36 by norm_num)
    calc
      _ = (36 * (1 / η)) ^ 2 := by field_simp [hη.ne']
      _ ≤ (36 * (E : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h _
      _ = _ := by push_cast; ring
  have hceil : ⌈1 / (η / 36) ^ 2⌉₊ ≤ (36 * E) ^ 2 := Nat.ceil_le.mpr (by exact_mod_cast hsq)
  exact Nat.mul_le_mul hlog hceil

-- Sketch: Use the outer fairness tolerance's inverse envelope in the generic
-- MWU round-count lemma.
theorem residualMWURounds_le (B r : ℕ) {num : ℕ} {η : ℝ} (hrows : num ≤ fairRowsBound B)
    (hη : 0 < η) (hInv : 1 / η ≤ invFairAccuracyBound B r) :
    Weights.rounds num (η / 36) ≤ residualMWUBound B r := fairMWURounds_le B hrows hη hInv

-- Sketch: The correction primitive requests error 1/(2q), whose inverse is 2q.
-- Hence the inverse learning rate is at most 72 times the auxiliary quality envelope.
theorem correctionMWURounds_le (B r : ℕ) {num : ℕ} {q : ℝ} (hrows : num ≤ fairRowsBound B)
    (hq0 : 0 < q) (hq : q ≤ auxQualityBound B r) :
    Weights.rounds num ((1 / (2 * q)) / 36) ≤ correctionMWUBound B r := by
  have hInv : 1 / (1 / (2 * q)) ≤ ((2 * auxQualityBound B r : ℕ) : ℝ) := by
    rw [one_div_div, div_one]
    push_cast
    exact mul_le_mul_of_nonneg_left hq (by norm_num)
  convert fairMWURounds_le B hrows (show 0 < 1 / (2 * q) by positivity) hInv using 1
  unfold correctionMWUBound
  ring

-- Sketch: There are at most 4(B+1) auxiliary edges, so their ceiling logarithm
-- is at most 2+clog₂(B+1)≤2 logCount. The correction recursion uses this count.
theorem correctionDepth_le (B : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    Nat.clog 2 (m + (n + (n + n))) ≤ 2 * logCount B := by
  have hX : B + 1 ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by decide) _
  have h : m + (n + (n + n)) ≤ 2 ^ (2 + Nat.clog 2 (B + 1)) := by
    calc
      _ ≤ 4 * (B + 1) := by omega
      _ ≤ (2 ^ 2) * 2 ^ Nat.clog 2 (B + 1) := Nat.mul_le_mul_left _ hX
      _ = _ := by rw [pow_add]
  have hlog := Nat.clog_le_of_le_pow h
  unfold logCount
  omega

-- Sketch: Sum the per-call bounds over the allowed outer and correction counts.
theorem fairResponseCount_le (B r : ℕ) {a d u v : ℕ}
    (ha : a ≤ fairCallsBound B r) (hd : d ≤ 2 * logCount B)
    (hu : u ≤ residualMWUBound B r) (hv : v ≤ correctionMWUBound B r) :
    a * u + d * v ≤ fairResponsesBound B r :=
  Nat.add_le_add (Nat.mul_le_mul ha hu) (Nat.mul_le_mul hd hv)

end BlockFlow.Approx.Level
