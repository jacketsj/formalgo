import Engine.Algorithm
import Engine.Order
import BlockFlow.Core.Scale
import BlockFlow.Gen.Breg

/-!
# Computing `H` and its inverse by binary search over powers of two

This module formalizes the evaluation paragraph of paper §5.2:
the piecewise-linear function `H` with `H(2^j - 1) = j` (and its odd
extension), its inverse `H⁻¹`, and their evaluation by a binary search
which locates the relevant power of two.  The algorithms are written
over an arbitrary linearly ordered field `𝕜`, as required by PLAN D3;
the paper's real function is the specialization `𝕜 = ℝ`.

The evaluators take an explicit natural cutoff (`N` for `H`, `B` for
`H⁻¹`) because an arbitrary ordered field need not be Archimedean.  The
cutoffs are polynomial in the data scale `R` in the applications of
§5.2; the scale theorems below give the paper's `O(log R)` work bound.
-/

namespace BlockFlow
namespace Gen
namespace BregCompute

open Engine
open scoped Classical

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-! ## The piecewise-linear functions -/

/-- The `j`-th power of two in an ordered field. -/
def twoPow (𝕜 : Type*) [Field 𝕜] (j : ℕ) : 𝕜 := (2 : 𝕜) ^ j

/-- The value of `H` on the nonnegative piece `[2^j - 1, 2^(j+1) - 1]`. -/
def hPositive (j : ℕ) (t : 𝕜) : 𝕜 :=
  (t + 1) / twoPow 𝕜 j + ((j : 𝕜) - 1)

/-- The odd extension of `hPositive` to all of `𝕜`: the paper's `H`. -/
def hFormula (j : ℕ) (x : 𝕜) : 𝕜 :=
  if 0 ≤ x then hPositive j x else -hPositive j (-x)

/-- The inverse formula on the nonnegative branch `[j, j + 1]`. -/
def invPositive (j : ℕ) (y : 𝕜) : 𝕜 :=
  twoPow 𝕜 j * (y - (j : 𝕜) + 1) - 1

/-- The odd extension of `invPositive` to all of `𝕜`: the paper's `H⁻¹`. -/
def invFormula (j : ℕ) (y : 𝕜) : 𝕜 :=
  if 0 ≤ y then invPositive j y else -invPositive j (-y)

/-- The inverse formula with the power of two already supplied. -/
def invFormulaWithPow (j : ℕ) (p : 𝕜) (y : 𝕜) : 𝕜 :=
  if 0 ≤ y then p * (y - (j : 𝕜) + 1) - 1
  else -(p * ((-y) - (j : 𝕜) + 1) - 1)

/-! ## Binary search over a natural interval -/

/-- Fuel-bounded binary search for the largest `j ∈ [lo, hi]` satisfying
a monotone (true then false) boolean predicate.  The fuel is at least the
initial interval length. -/
def largestTrueAux (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo then lo
      else
        let mid := (lo + hi + 1) / 2
        if p mid then largestTrueAux p fuel mid hi
        else largestTrueAux p fuel lo (mid - 1)

/-- Search on `[0, N]` with enough fuel (`N + 1`). -/
def largestTrue (p : ℕ → Bool) (N : ℕ) : ℕ :=
  largestTrueAux p (N + 1) 0 N

/-- The exponent selected for evaluating `H` at `x` with cutoff `N`. -/
def hExponent (N : ℕ) (x : 𝕜) : ℕ :=
  largestTrue (fun j => decide (twoPow 𝕜 j ≤ |x| + 1)) N

/-- The exponent selected for evaluating `H⁻¹` at `y` with cutoff `B`. -/
def invExponent (B : ℕ) (y : 𝕜) : ℕ :=
  largestTrue (fun j => decide ((j : 𝕜) ≤ |y|)) B

/-- Pure specification of the `H` evaluator with cutoff `N`. -/
def evalH (N : ℕ) (x : 𝕜) : 𝕜 :=
  hFormula (hExponent N x) x

/-- Pure specification of the `H⁻¹` evaluator with cutoff `B`. -/
def evalHinv (B : ℕ) (y : 𝕜) : 𝕜 :=
  invFormula (invExponent B y) y

/-! ## Kernels and Algorithm plans -/

/-- State for binary exponentiation of `2`. -/
private structure PowState (𝕜 : Type*) where
  exp : ℕ
  base : 𝕜
  acc : 𝕜

private def powStart (e : ℕ) : PowState 𝕜 :=
  { exp := e, base := 2, acc := 1 }

private def powGuard (s : PowState 𝕜) : Prop := 0 < s.exp

private def powNext (s : PowState 𝕜) : PowState 𝕜 :=
  if s.exp % 2 = 0 then
    { exp := s.exp / 2, base := s.base * s.base, acc := s.acc }
  else
    { exp := s.exp / 2, base := s.base * s.base, acc := s.acc * s.base }

/-- Binary exponentiation computing `2^e` in `O(log e)` field operations. -/
def powTwoKernel : Kernel ℕ 𝕜 :=
  (((Kernel.loop (powGuard) (Kernel.act (powNext))).prepare
      (powStart)).map (fun s => s.acc))

/-- Work estimate for binary exponentiation. -/
def powTwoCost (e : ℕ) : ℕ := 2 * Nat.log2 (e + 1) + 5

/-- State of the binary search for `H`. -/
private structure HSearchState (𝕜 : Type*) where
  lo : ℕ
  hi : ℕ
  x : 𝕜

private def hMid (s : HSearchState 𝕜) : ℕ := (s.lo + s.hi + 1) / 2

private def hSearchStart (p : ℕ × 𝕜) : HSearchState 𝕜 :=
  { lo := 0, hi := p.1, x := p.2 }

private def hSearchGuard (s : HSearchState 𝕜) : Prop := s.lo < s.hi

private def hMidKernel : Kernel (HSearchState 𝕜) (ℕ × HSearchState 𝕜) :=
  Kernel.act (fun s => (hMid s, s))

private def hPowKernel : Kernel (ℕ × HSearchState 𝕜) (𝕜 × HSearchState 𝕜) :=
  (powTwoKernel).first (HSearchState 𝕜)

private def hUpdate (z : 𝕜 × HSearchState 𝕜) : HSearchState 𝕜 :=
  let p := z.1
  let s := z.2
  let mid := hMid s
  if p ≤ |s.x| + 1 then
    { lo := mid, hi := s.hi, x := s.x }
  else
    { lo := s.lo, hi := mid - 1, x := s.x }

private def hSearchBody : Kernel (HSearchState 𝕜) (HSearchState 𝕜) :=
  (hMidKernel.thenDo hPowKernel).thenDo (Kernel.act (hUpdate))

/-- Kernel for the binary search selecting the exponent of `H`. -/
private def hSearchKernel : Kernel (ℕ × 𝕜) (ℕ × 𝕜) :=
  (((Kernel.loop (hSearchGuard) hSearchBody).prepare
      (hSearchStart)).map (fun s => (s.lo, s.x)))

/-- Kernel evaluating `H` with cutoff `N`: binary search plus one formula. -/
def evalHKernel : Kernel (ℕ × 𝕜) 𝕜 :=
  hSearchKernel.thenDo (Kernel.act (fun q => hFormula q.1 q.2))

/-- Work estimate for the `H` evaluator, quadratic in the binary
logarithm of the exponent cutoff. -/
def evalHCost (p : ℕ × 𝕜) : ℕ := 20 * (Nat.log2 (p.1 + 2) + 1) ^ 2 + 20

/-- State of the binary search for `H⁻¹`. -/
private structure ISearchState (𝕜 : Type*) where
  lo : ℕ
  hi : ℕ
  y : 𝕜

private def iMid (s : ISearchState 𝕜) : ℕ := (s.lo + s.hi + 1) / 2

private def iSearchStart (p : ℕ × 𝕜) : ISearchState 𝕜 :=
  { lo := 0, hi := p.1, y := p.2 }

private def iSearchGuard (s : ISearchState 𝕜) : Prop := s.lo < s.hi

private def iStep (s : ISearchState 𝕜) : ISearchState 𝕜 :=
  let mid := iMid s
  if (mid : 𝕜) ≤ |s.y| then
    { lo := mid, hi := s.hi, y := s.y }
  else
    { lo := s.lo, hi := mid - 1, y := s.y }

private def iSearchBody : Kernel (ISearchState 𝕜) (ISearchState 𝕜) :=
  Kernel.act (iStep)

/-- Kernel for the binary search selecting the integer part of `|y|`. -/
private def iSearchKernel : Kernel (ℕ × 𝕜) (ℕ × 𝕜) :=
  (((Kernel.loop (iSearchGuard) iSearchBody).prepare
      (iSearchStart)).map (fun s => (s.lo, s.y)))

private def iPrepKernel : Kernel (ℕ × 𝕜) (ℕ × (ℕ × 𝕜)) :=
  Kernel.act (fun q => (q.1, q))

private def iPowKernel : Kernel (ℕ × (ℕ × 𝕜)) (𝕜 × (ℕ × 𝕜)) :=
  (powTwoKernel).first (ℕ × 𝕜)

private def iFinishKernel : Kernel (𝕜 × (ℕ × 𝕜)) 𝕜 :=
  Kernel.act (fun z => invFormulaWithPow z.2.1 z.1 z.2.2)

/-- Kernel evaluating `H⁻¹` with cutoff `B`. -/
def evalHinvKernel : Kernel (ℕ × 𝕜) 𝕜 :=
  (((iSearchKernel.thenDo iPrepKernel).thenDo iPowKernel).thenDo iFinishKernel)

/-- Work estimate for the `H⁻¹` evaluator, linear in the binary
logarithm of the cutoff. -/
def evalHinvCost (p : ℕ × 𝕜) : ℕ := 20 * (Nat.log2 (p.1 + 2) + 1) + 20

/-! ## Helper lemmas for the binary search and formulas -/

private lemma largestTrueAux_spec (p : ℕ → Bool) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi - lo < fuel →
    (∀ a b, lo ≤ a → a ≤ b → b ≤ hi → p b = true → p a = true) →
    p lo = true →
    let r := largestTrueAux p fuel lo hi
    lo ≤ r ∧ r ≤ hi ∧ p r = true ∧ ∀ k, r < k → k ≤ hi → p k = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle hlt _ _
    omega
  | succ fuel ih =>
    intro lo hi hle hlt hmono hlo
    simp only [largestTrueAux]
    by_cases hhi : hi ≤ lo
    · rw [if_pos hhi]
      have heq : hi = lo := le_antisymm hhi hle
      refine ⟨le_rfl, hle, hlo, ?_⟩
      intro k hk1 hk2
      omega
    · rw [if_neg hhi]
      have hlt_hi : lo < hi := Nat.lt_of_not_ge hhi
      let mid := (lo + hi + 1) / 2
      have hmid_gt : lo < mid := by
        dsimp [mid]; omega
      have hmid_le : mid ≤ hi := by
        dsimp [mid]; omega
      cases hpm : p mid with
      | false =>
        simp only [hpm, Bool.false_eq_true, if_false]
        have hle' : lo ≤ mid - 1 := by omega
        have hfuel' : mid - 1 - lo < fuel := by
          have : mid - 1 - lo < hi - lo := by omega
          omega
        have hmono' : ∀ a b, lo ≤ a → a ≤ b → b ≤ mid - 1 → p b = true → p a = true := by
          intro a b ha hab hb hpb
          exact hmono a b ha hab (by omega) hpb
        obtain ⟨h1, h2, h3, h4⟩ := ih lo (mid - 1) hle' hfuel' hmono' hlo
        refine ⟨h1, ?_, h3, ?_⟩
        · exact le_trans h2 (by dsimp [mid]; omega)
        intro k hk1 hk2
        by_cases hk : k ≤ mid - 1
        · exact h4 k hk1 hk
        · have hkmid : mid ≤ k := by omega
          cases hpk : p k with
          | false => rfl
          | true =>
            exfalso
            have hpmt : p mid = true := hmono mid k (le_of_lt hmid_gt) hkmid hk2 hpk
            rw [hpm] at hpmt
            exact Bool.false_ne_true hpmt
      | true =>
        simp only [hpm, if_true]
        have hfuel' : hi - mid < fuel := by
          have : hi - mid < hi - lo := by omega
          omega
        have hmono' : ∀ a b, mid ≤ a → a ≤ b → b ≤ hi → p b = true → p a = true := by
          intro a b ha hab hb hpb
          exact hmono a b (le_trans (le_of_lt hmid_gt) ha) hab hb hpb
        obtain ⟨h1, h2, h3, h4⟩ := ih mid hi hmid_le hfuel' hmono' hpm
        exact ⟨le_trans (le_of_lt hmid_gt) h1, h2, h3, h4⟩

private lemma largestTrue_spec (p : ℕ → Bool) (N : ℕ)
    (hmono : ∀ a b, a ≤ b → b ≤ N → p b = true → p a = true)
    (h0 : p 0 = true) :
    let r := largestTrue p N
    r ≤ N ∧ p r = true ∧ ∀ k, r < k → k ≤ N → p k = false := by
  have h := largestTrueAux_spec p (N + 1) 0 N (Nat.zero_le N) (by omega)
    (by
      intro a b ha hab hb hpb
      exact hmono a b hab hb hpb) h0
  dsimp only [largestTrue]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h2, h3, h4⟩

private lemma twoPow_pos (j : ℕ) : 0 < twoPow 𝕜 j := by
  unfold twoPow
  exact pow_pos (by norm_num) j

private lemma twoPow_one_le (j : ℕ) : (1 : 𝕜) ≤ twoPow 𝕜 j := by
  unfold twoPow
  exact one_le_pow₀ (by norm_num)

private lemma twoPow_mono {a b : ℕ} (h : a ≤ b) : twoPow 𝕜 a ≤ twoPow 𝕜 b := by
  unfold twoPow
  exact pow_le_pow_right₀ (by norm_num : (1 : 𝕜) ≤ 2) h

private lemma twoPow_succ_eq (j : ℕ) :
    twoPow 𝕜 (j + 1) = 2 * twoPow 𝕜 j := by
  unfold twoPow
  rw [pow_succ]
  ring

private lemma natCast_le_twoPow_sub_one (j : ℕ) :
    (j : 𝕜) ≤ twoPow 𝕜 j - 1 := by
  induction j with
  | zero =>
    simp [twoPow]
  | succ j ih =>
    rw [Nat.cast_add, Nat.cast_one]
    rw [twoPow_succ_eq]
    have h1 : (1 : 𝕜) ≤ twoPow 𝕜 j := twoPow_one_le j
    linarith

private lemma hPositive_succ_of_eq (j : ℕ) {t : 𝕜}
    (ht : t + 1 = twoPow 𝕜 (j + 1)) :
    hPositive (j + 1) t = hPositive j t := by
  have hP : twoPow 𝕜 j ≠ 0 := ne_of_gt (twoPow_pos j)
  have hpow := twoPow_succ_eq (𝕜 := 𝕜) j
  unfold hPositive
  rw [ht, hpow]
  push_cast
  field_simp
  ring

private lemma hFormula_succ_of_eq (j : ℕ) {x : 𝕜}
    (hx : |x| + 1 = twoPow 𝕜 (j + 1)) :
    hFormula (j + 1) x = hFormula j x := by
  have hpos := hPositive_succ_of_eq j (t := |x|) hx
  by_cases hxnonneg : 0 ≤ x
  · have hxabs : |x| = x := abs_of_nonneg hxnonneg
    unfold hFormula
    rw [if_pos hxnonneg, if_pos hxnonneg, ← hxabs]
    exact hpos
  · have hxneg : x < 0 := lt_of_not_ge hxnonneg
    have hxabs : |x| = -x := abs_of_neg hxneg
    unfold hFormula
    rw [if_neg hxnonneg, if_neg hxnonneg, ← hxabs]
    exact congrArg Neg.neg hpos

private lemma abs_hPositive_le (j : ℕ) {t : 𝕜} (ht : 0 ≤ t)
    (hlo : twoPow 𝕜 j ≤ t + 1) (hhi : t + 1 ≤ twoPow 𝕜 (j + 1)) :
    |hPositive j t| ≤ t := by
  let P := twoPow 𝕜 j
  have hPpos : 0 < P := twoPow_pos j
  have hPone : 1 ≤ P := twoPow_one_le j
  have hq1 : 1 ≤ (t + 1) / P := by
    rw [le_div_iff₀ hPpos]
    simpa using hlo
  have hj0 : (0 : 𝕜) ≤ j := Nat.cast_nonneg j
  have hnonneg : 0 ≤ hPositive j t := by
    unfold hPositive
    dsimp [P] at hq1
    linarith
  rw [abs_of_nonneg hnonneg]
  have hpow2 : twoPow 𝕜 (j + 1) = 2 * P := twoPow_succ_eq j
  have hupper : t + 1 ≤ 2 * P := by
    simpa [hpow2] using hhi
  have hjle : (j : 𝕜) ≤ P - 1 := natCast_le_twoPow_sub_one j
  have hPm1 : 0 ≤ P - 1 := by linarith
  have hmul : (j : 𝕜) * P ≤ (t + 1) * (P - 1) := by
    calc (j : 𝕜) * P ≤ (P - 1) * P := mul_le_mul_of_nonneg_right hjle (le_of_lt hPpos)
      _ ≤ (t + 1) * (P - 1) := by
        have h := mul_le_mul_of_nonneg_right hlo hPm1
        linarith [mul_comm P (P - 1)]
  have heq : hPositive j t * P = (t + 1) + (j : 𝕜) * P - P := by
    have hfun : hPositive j t = (t + 1) / P + ((j : 𝕜) - 1) := by
      unfold hPositive
      rfl
    rw [hfun]
    have hdiv : (t + 1) / P * P = t + 1 := div_mul_cancel₀ (t + 1) (ne_of_gt hPpos)
    calc ((t + 1) / P + ((j : 𝕜) - 1)) * P
        = (t + 1) / P * P + (((j : 𝕜) - 1) * P) := by ring
      _ = (t + 1) + (((j : 𝕜) - 1) * P) := by rw [hdiv]
      _ = (t + 1) + (j : 𝕜) * P - P := by ring
  have hmul2 : hPositive j t * P ≤ t * P := by
    rw [heq]
    have ht1 : t * P = (t + 1) * P - P := by ring
    rw [ht1]
    linarith
  exact le_of_mul_le_mul_right hmul2 hPpos

private lemma hExponent_spec (N : ℕ) (x : 𝕜) :
    let k := hExponent N x
    k ≤ N ∧ twoPow 𝕜 k ≤ |x| + 1 ∧
      ∀ r, k < r → r ≤ N → ¬ (twoPow 𝕜 r ≤ |x| + 1) := by
  let p : ℕ → Bool := fun j => decide (twoPow 𝕜 j ≤ |x| + 1)
  have hmono : ∀ a b, a ≤ b → b ≤ N → p b = true → p a = true := by
    intro a b hab _ hpb
    simp only [p, decide_eq_true_eq] at hpb ⊢
    exact le_trans (twoPow_mono hab) hpb
  have h0 : p 0 = true := by
    simp only [p, decide_eq_true_eq]
    have hz : twoPow 𝕜 0 = 1 := by unfold twoPow; exact pow_zero 2
    rw [hz]
    linarith [abs_nonneg x]
  have hs := largestTrue_spec p N hmono h0
  simp only [hExponent]
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, ?_, ?_⟩
  · simpa [p] using h2
  · intro r hr1 hr2
    have h := h3 r hr1 hr2
    simpa [p] using h

private lemma invExponent_spec (B : ℕ) (y : 𝕜) :
    let k := invExponent B y
    k ≤ B ∧ (k : 𝕜) ≤ |y| ∧
      ∀ r, k < r → r ≤ B → ¬ ((r : 𝕜) ≤ |y|) := by
  let p : ℕ → Bool := fun j => decide ((j : 𝕜) ≤ |y|)
  have hmono : ∀ a b, a ≤ b → b ≤ B → p b = true → p a = true := by
    intro a b hab _ hpb
    simp only [p, decide_eq_true_eq] at hpb ⊢
    exact le_trans (Nat.cast_le.mpr hab) hpb
  have h0 : p 0 = true := by
    simp only [p, decide_eq_true_eq]
    simpa using abs_nonneg y
  have hs := largestTrue_spec p B hmono h0
  simp only [invExponent]
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, ?_, ?_⟩
  · simpa [p] using h2
  · intro r hr1 hr2
    have h := h3 r hr1 hr2
    simpa [p] using h

private lemma invPositive_succ_of_eq (j : ℕ) {t : 𝕜}
    (ht : t = (j : 𝕜) + 1) :
    invPositive (j + 1) t = invPositive j t := by
  have hpow := twoPow_succ_eq (𝕜 := 𝕜) j
  unfold invPositive
  rw [ht, hpow]
  push_cast
  ring

private lemma invFormula_succ_of_eq (j : ℕ) {y : 𝕜}
    (hy : |y| = (j : 𝕜) + 1) :
    invFormula (j + 1) y = invFormula j y := by
  by_cases hynonneg : 0 ≤ y
  · have hyabs : |y| = y := abs_of_nonneg hynonneg
    have hyt : y = (j : 𝕜) + 1 := by linarith
    have hpos := invPositive_succ_of_eq j (t := y) hyt
    unfold invFormula
    rw [if_pos hynonneg, if_pos hynonneg, hpos]
  · have hyneg : y < 0 := lt_of_not_ge hynonneg
    have hneg : 0 ≤ -y := by linarith
    have hyabs : |y| = -y := abs_of_neg hyneg
    have hyt : -y = (j : 𝕜) + 1 := by linarith
    have hpos := invPositive_succ_of_eq j (t := -y) hyt
    unfold invFormula
    rw [if_neg hynonneg, if_neg hynonneg]
    exact congrArg Neg.neg hpos

/-! ## Correctness statements -/

/-- On the piece `[2^j - 1, 2^(j+1) - 1]`, the evaluator returns the
linear interpolation specified by the paper. -/
theorem evalH_formula (N : ℕ) (x : 𝕜) (j : ℕ)
    (hj : j ≤ N)
    (hlo : twoPow 𝕜 j ≤ |x| + 1)
    (hhi : |x| + 1 ≤ twoPow 𝕜 (j + 1)) :
    evalH N x = hFormula j x := by
  let p : ℕ → Bool := fun r => decide (twoPow 𝕜 r ≤ |x| + 1)
  have hmono : ∀ a b, a ≤ b → b ≤ N → p b = true → p a = true := by
    intro a b hab _ hpb
    simp only [p, decide_eq_true_eq] at hpb ⊢
    exact le_trans (twoPow_mono hab) hpb
  have h0 : p 0 = true := by
    simp only [p, decide_eq_true_eq]
    have hz : twoPow 𝕜 0 = 1 := by unfold twoPow; exact pow_zero 2
    rw [hz]
    linarith [abs_nonneg x]
  have hs := largestTrue_spec p N hmono h0
  obtain ⟨hkN, hktrue, hkfalse⟩ := hs
  have hktrue' : twoPow 𝕜 (largestTrue p N) ≤ |x| + 1 := by
    simpa [p] using hktrue
  have hkfalse' : ∀ r, largestTrue p N < r → r ≤ N →
      ¬ (twoPow 𝕜 r ≤ |x| + 1) := by
    intro r hr1 hr2
    have h := hkfalse r hr1 hr2
    simpa [p] using h
  have hjtrue : p j = true := by
    simp only [p, decide_eq_true_eq]
    exact hlo
  have hle_k : j ≤ largestTrue p N := by
    by_contra hle
    have hkj : largestTrue p N < j := Nat.lt_of_not_ge hle
    have h := hkfalse' j hkj hj
    exact h hlo
  rcases eq_or_lt_of_le hle_k with heq | hlt
  · unfold evalH hExponent
    change hFormula (largestTrue p N) x = hFormula j x
    rw [show largestTrue p N = j from heq.symm]
  · have hk_eq : largestTrue p N = j + 1 := by
      have hle' : largestTrue p N ≤ j + 1 := by
        by_contra hgt
        have hgt' : j + 1 < largestTrue p N := Nat.lt_of_not_ge hgt
        have h1 : twoPow 𝕜 (j + 2) ≤ twoPow 𝕜 (largestTrue p N) :=
          twoPow_mono (show j + 2 ≤ largestTrue p N by omega)
        have h2 : twoPow 𝕜 (j + 2) = 2 * twoPow 𝕜 (j + 1) :=
          twoPow_succ_eq (j + 1)
        have hPpos : 0 < twoPow 𝕜 (j + 1) := twoPow_pos (j + 1)
        linarith [hktrue', hhi, h1, h2]
      omega
    have hkeq : |x| + 1 = twoPow 𝕜 (j + 1) := by
      have hpowle : twoPow 𝕜 (j + 1) ≤ |x| + 1 := by
        simpa [hk_eq] using hktrue'
      exact le_antisymm hhi hpowle
    unfold evalH hExponent
    change hFormula (largestTrue p N) x = hFormula j x
    rw [hk_eq]
    exact hFormula_succ_of_eq j hkeq

/-- The evaluator is odd. -/
theorem evalH_odd (N : ℕ) (x : 𝕜) :
    evalH N (-x) = -evalH N x := by
  by_cases hx0 : x = 0
  · subst x
    have h0 : evalH N (0 : 𝕜) = 0 := by
      have h := evalH_formula N (0 : 𝕜) 0 (Nat.zero_le N)
        (by norm_num [twoPow]) (by norm_num [twoPow])
      rw [h]
      unfold hFormula hPositive
      norm_num [twoPow]
    rw [neg_zero, h0, neg_zero]
  · have hk : hExponent N (-x) = hExponent N x := by
      unfold hExponent
      rw [abs_neg]
    unfold evalH
    rw [hk]
    by_cases hxnn : 0 ≤ x
    · have hxpos : 0 < x := lt_of_le_of_ne hxnn (Ne.symm hx0)
      have hxneg : ¬ (0 ≤ -x) := by linarith
      unfold hFormula
      rw [if_neg hxneg, if_pos hxnn]
      ring
    · have hxneg : 0 ≤ -x := by linarith
      unfold hFormula
      rw [if_pos hxneg, if_neg hxnn]
      ring

/-- At the breakpoints, `H(2^j - 1) = j`. -/
theorem evalH_endpoint (N j : ℕ) (hj : j ≤ N) :
    evalH N (twoPow 𝕜 j - 1) = (j : 𝕜) := by
  have hnonneg : 0 ≤ twoPow 𝕜 j - 1 := by
    linarith [twoPow_one_le (𝕜 := 𝕜) j]
  have habs : |twoPow 𝕜 j - 1| = twoPow 𝕜 j - 1 := abs_of_nonneg hnonneg
  have habs1 : |twoPow 𝕜 j - 1| + 1 = twoPow 𝕜 j := by
    rw [habs]; ring
  have h := evalH_formula N (twoPow 𝕜 j - 1) j hj
    (by rw [habs1])
    (by
      rw [habs1, twoPow_succ_eq]
      linarith [twoPow_pos (𝕜 := 𝕜) j])
  rw [h]
  unfold hFormula
  rw [if_pos hnonneg]
  unfold hPositive
  have hPne : twoPow 𝕜 j ≠ 0 := ne_of_gt (twoPow_pos j)
  have hx1 : (twoPow 𝕜 j - 1) + 1 = twoPow 𝕜 j := by ring
  rw [hx1]
  field_simp [hPne]
  ring

/-- The paper's absolute-size bound `|H(x)| ≤ |x|` on the cutoff range. -/
theorem evalH_abs_le_abs (N : ℕ) (x : 𝕜)
    (hx : |x| + 1 ≤ twoPow 𝕜 N) :
    |evalH N x| ≤ |x| := by
  let k := hExponent N x
  have hspec := hExponent_spec N x
  dsimp only [k] at hspec
  obtain ⟨hkN, hklo, hkfalse⟩ := hspec
  have hkhi : |x| + 1 ≤ twoPow 𝕜 (k + 1) := by
    by_cases hlt : k < N
    · have hnot := hkfalse (k + 1) (Nat.lt_succ_self k) (by omega)
      exact le_of_lt (lt_of_not_ge hnot)
    · have hkN' : k = N := le_antisymm hkN (Nat.le_of_not_gt hlt)
      rw [hkN']
      calc |x| + 1 ≤ twoPow 𝕜 N := hx
        _ ≤ twoPow 𝕜 (N + 1) := twoPow_mono (Nat.le_succ N)
  have hf := evalH_formula N x k hkN hklo hkhi
  rw [hf]
  by_cases hxnn : 0 ≤ x
  · have hxabs : |x| = x := abs_of_nonneg hxnn
    have hmain := abs_hPositive_le k (abs_nonneg x) hklo hkhi
    rw [hxabs] at hmain
    unfold hFormula
    rw [if_pos hxnn, hxabs]
    exact hmain
  · have hxneg : x < 0 := lt_of_not_ge hxnn
    have hxabs : |x| = -x := abs_of_neg hxneg
    unfold hFormula
    rw [if_neg hxnn]
    have h1 : |hPositive k (-x)| ≤ -x := by
      apply abs_hPositive_le k (by linarith)
      · rw [← hxabs]; exact hklo
      · rw [← hxabs]; exact hkhi
    rw [abs_neg, hxabs]
    exact h1

/-- On the inverse piece `[j, j + 1]`, the evaluator returns the linear
inverse interpolation specified by the paper. -/
theorem evalHinv_formula (B : ℕ) (y : 𝕜) (j : ℕ)
    (hj : j ≤ B)
    (hyB : |y| ≤ (B : 𝕜))
    (hlo : (j : 𝕜) ≤ |y|)
    (hhi : |y| ≤ (j : 𝕜) + 1) :
    evalHinv B y = invFormula j y := by
  let k := invExponent B y
  have hspec := invExponent_spec B y
  dsimp only [k] at hspec
  obtain ⟨hkB, hklo, hkfalse⟩ := hspec
  have hjk : j ≤ k := by
    by_contra hle
    have hkj : k < j := Nat.lt_of_not_ge hle
    have hnot := hkfalse j hkj hj
    exact hnot hlo
  have hkle : k ≤ j + 1 := by
    by_contra hle
    have hgt : j + 1 < k := Nat.lt_of_not_ge hle
    have hcast : (j : 𝕜) + 2 ≤ (k : 𝕜) := by
      have hn : j + 2 ≤ k := by omega
      exact_mod_cast hn
    linarith
  rcases eq_or_lt_of_le hjk with heq | hlt
  · unfold evalHinv
    change invFormula (invExponent B y) y = invFormula j y
    rw [show invExponent B y = j from heq.symm]
  · have hk_eq : k = j + 1 := by omega
    have hy_eq : |y| = (j : 𝕜) + 1 := by
      have hkg : ((j : ℕ) + 1 : ℕ) ≤ k := by omega
      have hcast : (j : 𝕜) + 1 ≤ (k : 𝕜) := by
        have h' : (j : 𝕜) + 1 = (((j : ℕ) + 1 : ℕ) : 𝕜) := by push_cast; ring
        rw [h']
        exact_mod_cast hkg
      have hklo' : (k : 𝕜) ≤ |y| := hklo
      have : (j : 𝕜) + 1 ≤ |y| := le_trans hcast hklo'
      exact le_antisymm hhi this
    unfold evalHinv
    change invFormula (invExponent B y) y = invFormula j y
    have hk' : invExponent B y = j + 1 := by dsimp [k] at hk_eq; exact hk_eq
    rw [hk']
    exact invFormula_succ_of_eq j hy_eq

/-- The inverse evaluator is odd. -/
theorem evalHinv_odd (B : ℕ) (y : 𝕜) :
    evalHinv B (-y) = -evalHinv B y := by
  by_cases hy0 : y = 0
  · subst y
    have h0 : evalHinv B (0 : 𝕜) = 0 := by
      have h := evalHinv_formula B (0 : 𝕜) 0 (Nat.zero_le B)
        (by norm_num) (by norm_num) (by norm_num)
      rw [h]
      unfold invFormula invPositive
      norm_num [twoPow]
    rw [neg_zero, h0, neg_zero]
  · have hk : invExponent B (-y) = invExponent B y := by
      unfold invExponent
      rw [abs_neg]
    unfold evalHinv
    rw [hk]
    by_cases hynn : 0 ≤ y
    · have hypos : 0 < y := lt_of_le_of_ne hynn (Ne.symm hy0)
      have hyneg : ¬ (0 ≤ -y) := by linarith
      unfold invFormula
      rw [if_neg hyneg, if_pos hynn]
      ring
    · have hyneg : 0 ≤ -y := by linarith
      unfold invFormula
      rw [if_pos hyneg, if_neg hynn]
      ring

private lemma evalHinv_evalH_nonneg (N : ℕ) (x : 𝕜) (hx : |x| + 1 ≤ twoPow 𝕜 N)
    (hxnn : 0 ≤ x) : evalHinv N (evalH N x) = x := by
  let k := hExponent N x
  have hspec := hExponent_spec N x
  dsimp only [k] at hspec
  obtain ⟨hkN, hklo, hkfalse⟩ := hspec
  have hkhi : |x| + 1 ≤ twoPow 𝕜 (k + 1) := by
    by_cases hlt : k < N
    · have hnot := hkfalse (k + 1) (Nat.lt_succ_self k) (by omega)
      exact le_of_lt (lt_of_not_ge hnot)
    · have hkN' : k = N := le_antisymm hkN (Nat.le_of_not_gt hlt)
      rw [hkN']
      calc |x| + 1 ≤ twoPow 𝕜 N := hx
        _ ≤ twoPow 𝕜 (N + 1) := twoPow_mono (Nat.le_succ N)
  have hxabs : |x| = x := abs_of_nonneg hxnn
  have hklo' : twoPow 𝕜 k ≤ x + 1 := by simpa [hxabs] using hklo
  have hkhi' : x + 1 ≤ twoPow 𝕜 (k + 1) := by simpa [hxabs] using hkhi
  have hky : evalH N x = hPositive k x := by
    have hf := evalH_formula N x k hkN hklo hkhi
    rw [hf]
    unfold hFormula
    rw [if_pos hxnn]
  let P := twoPow 𝕜 k
  have hPpos : 0 < P := twoPow_pos k
  have hPne : P ≠ 0 := ne_of_gt hPpos
  have hpow2 : twoPow 𝕜 (k + 1) = 2 * P := twoPow_succ_eq k
  have hq1 : 1 ≤ (x + 1) / P := by
    rw [le_div_iff₀ hPpos]
    simpa [P] using hklo'
  have hq2 : (x + 1) / P ≤ 2 := by
    rw [div_le_iff₀ hPpos]
    have h := hkhi'
    rw [hpow2] at h
    simpa [P, mul_comm] using h
  have hy_form : evalH N x = (x + 1) / P + ((k : 𝕜) - 1) := by
    rw [hky]
    unfold hPositive
    rfl
  have hk_nonneg : (0 : 𝕜) ≤ k := Nat.cast_nonneg k
  have hy_k : (k : 𝕜) ≤ evalH N x := by
    rw [hy_form]; linarith
  have hy_k1 : evalH N x ≤ (k : 𝕜) + 1 := by
    rw [hy_form]; linarith
  have hy_nonneg : 0 ≤ evalH N x := le_trans hk_nonneg hy_k
  have habsy : |evalH N x| = evalH N x := abs_of_nonneg hy_nonneg
  have hy_B : |evalH N x| ≤ (N : 𝕜) := by
    rw [habsy]
    by_cases hlt : k < N
    · have hle : (k : 𝕜) + 1 ≤ (N : 𝕜) := by
        exact_mod_cast (show k + 1 ≤ N by omega)
      linarith
    · have hkN' : k = N := le_antisymm hkN (Nat.le_of_not_gt hlt)
      have hPle : twoPow 𝕜 k ≤ x + 1 := hklo'
      have hxle : x + 1 ≤ twoPow 𝕜 k := by
        have h : x + 1 ≤ twoPow 𝕜 N := by simpa [hxabs] using hx
        simpa [hkN'] using h
      have heqP : x + 1 = P := le_antisymm hxle (by simpa [P] using hPle)
      have hq : (x + 1) / P = 1 := by
        rw [heqP]
        field_simp [hPne]
      have hy_eq_k : evalH N x = (k : 𝕜) := by
        rw [hy_form]
        dsimp [P] at hq
        rw [hq]
        ring
      rw [hy_eq_k, hkN']
  have hinv := evalHinv_formula N (evalH N x) k hkN hy_B
    (by rwa [habsy]) (by rwa [habsy])
  rw [hinv]
  unfold invFormula
  rw [if_pos hy_nonneg]
  unfold invPositive
  rw [hy_form]
  field_simp [hPne]
  ring

private lemma evalH_evalHinv_nonneg (B : ℕ) (y : 𝕜) (hy : |y| ≤ (B : 𝕜))
    (hynn : 0 ≤ y) : evalH B (evalHinv B y) = y := by
  let j := invExponent B y
  have hspec := invExponent_spec B y
  dsimp only [j] at hspec
  obtain ⟨hjB, hjlo, hjfalse⟩ := hspec
  have hyabs : |y| = y := abs_of_nonneg hynn
  have hjlo' : (j : 𝕜) ≤ y := by simpa [hyabs] using hjlo
  have hjhi' : y ≤ (j : 𝕜) + 1 := by
    by_cases hlt : j < B
    · have hnot := hjfalse (j + 1) (Nat.lt_succ_self j) (by omega)
      have hnot' : ¬ (((j : ℕ) + 1 : ℕ) : 𝕜) ≤ y := by
        simpa [hyabs] using hnot
      have hcast : (((j : ℕ) + 1 : ℕ) : 𝕜) = (j : 𝕜) + 1 := by push_cast; ring
      rw [hcast] at hnot'
      exact le_of_lt (lt_of_not_ge hnot')
    · have hjB' : j = B := le_antisymm hjB (Nat.le_of_not_gt hlt)
      have h : y ≤ (B : 𝕜) := by simpa [hyabs] using hy
      have hBN : (j : 𝕜) = (B : 𝕜) := by rw [hjB']
      rw [hBN]
      linarith
  have hval : evalHinv B y = invPositive j y := by
    unfold evalHinv
    rw [show invExponent B y = j from rfl]
    unfold invFormula
    rw [if_pos hynn]
  let P := twoPow 𝕜 j
  have hPpos : 0 < P := twoPow_pos j
  have hPne : P ≠ 0 := ne_of_gt hPpos
  have hx_form : evalHinv B y = P * (y - (j : 𝕜) + 1) - 1 := by
    rw [hval]
    unfold invPositive
    rfl
  have hxy1 : evalHinv B y + 1 = P * (y - (j : 𝕜) + 1) := by
    rw [hx_form]; ring
  have hfac_lo : 1 ≤ y - (j : 𝕜) + 1 := by linarith
  have hfac_hi : y - (j : 𝕜) + 1 ≤ 2 := by linarith
  have h1 : P ≤ evalHinv B y + 1 := by
    rw [hxy1]
    calc P = P * 1 := (mul_one P).symm
      _ ≤ P * (y - (j : 𝕜) + 1) := mul_le_mul_of_nonneg_left hfac_lo (le_of_lt hPpos)
  have h2 : evalHinv B y + 1 ≤ twoPow 𝕜 (j + 1) := by
    rw [hxy1, twoPow_succ_eq]
    calc P * (y - (j : 𝕜) + 1) ≤ P * 2 :=
          mul_le_mul_of_nonneg_left hfac_hi (le_of_lt hPpos)
      _ = 2 * P := by ring
  have hx_nonneg : 0 ≤ evalHinv B y := by
    have hP1 : 1 ≤ P := twoPow_one_le j
    linarith
  have hxabs : |evalHinv B y| = evalHinv B y := abs_of_nonneg hx_nonneg
  have h1' : twoPow 𝕜 j ≤ |evalHinv B y| + 1 := by rwa [hxabs]
  have h2' : |evalHinv B y| + 1 ≤ twoPow 𝕜 (j + 1) := by rwa [hxabs]
  have hH := evalH_formula B (evalHinv B y) j hjB h1' h2'
  rw [hH]
  unfold hFormula
  rw [if_pos hx_nonneg]
  unfold hPositive
  have hx1 : evalHinv B y + 1 = P * (y - (j : 𝕜) + 1) := hxy1
  rw [hx1]
  field_simp [show twoPow 𝕜 j ≠ 0 from ne_of_gt (twoPow_pos j)]
  ring

/-- `H⁻¹` inverts `H` on the cutoff range. -/
theorem evalHinv_evalH (N : ℕ) (x : 𝕜)
    (hx : |x| + 1 ≤ twoPow 𝕜 N) :
    evalHinv N (evalH N x) = x := by
  by_cases hxnn : 0 ≤ x
  · exact evalHinv_evalH_nonneg N x hx hxnn
  · have hxneg : x < 0 := lt_of_not_ge hxnn
    have hz : 0 ≤ -x := by linarith
    have hxz_abs : |-x| = |x| := abs_neg x
    have hxz : |-x| + 1 ≤ twoPow 𝕜 N := by rwa [hxz_abs]
    have hpos := evalHinv_evalH_nonneg N (-x) hxz hz
    have hodd1 := evalH_odd N x
    have hodd2 := evalHinv_odd N (evalH N x)
    rw [hodd1] at hpos
    rw [hodd2] at hpos
    exact neg_injective hpos

/-- `H` inverts `H⁻¹` on the cutoff range. -/
theorem evalH_evalHinv (B : ℕ) (y : 𝕜)
    (hy : |y| ≤ (B : 𝕜)) :
    evalH B (evalHinv B y) = y := by
  by_cases hynn : 0 ≤ y
  · exact evalH_evalHinv_nonneg B y hy hynn
  · have hyneg : y < 0 := lt_of_not_ge hynn
    have hz : 0 ≤ -y := by linarith
    have hyz_abs : |-y| = |y| := abs_neg y
    have hyz : |-y| ≤ (B : 𝕜) := by rwa [hyz_abs]
    have hpos := evalH_evalHinv_nonneg B (-y) hyz hz
    have hodd1 := evalHinv_odd B y
    have hodd2 := evalH_odd B (evalHinv B y)
    rw [hodd1] at hpos
    rw [hodd2] at hpos
    exact neg_injective hpos

/-! ## Helper lemmas for binary exponentiation -/

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private lemma log2_div_two {n : ℕ} (hn : 2 ≤ n) :
    Nat.log2 (n / 2) + 1 = Nat.log2 n := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.log_div_base]
  have hpos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num : (1 : ℕ) < 2) hn
  omega

private def powMeasure (e : ℕ) : ℕ := if e = 0 then 0 else Nat.log2 e + 1

private lemma powMeasure_half {n : ℕ} (hn : 0 < n) :
    powMeasure (n / 2) + 1 ≤ powMeasure n := by
  by_cases h1 : n = 1
  · subst n
    norm_num [powMeasure]
  · have hn2 : 2 ≤ n := by omega
    have hdiv_pos : 0 < n / 2 := Nat.div_pos hn2 (by norm_num)
    unfold powMeasure
    rw [if_neg (Nat.ne_of_gt hdiv_pos), if_neg (by omega : n ≠ 0)]
    have hlog := log2_div_two hn2
    omega

private lemma powMeasure_le (e : ℕ) :
    2 * powMeasure e + 3 ≤ 2 * Nat.log2 (e + 1) + 5 := by
  by_cases he : e = 0
  · subst e
    norm_num [powMeasure]
  · have hval : powMeasure e = Nat.log2 e + 1 := by
      unfold powMeasure
      rw [if_neg he]
    rw [hval]
    have hle : Nat.log2 e ≤ Nat.log2 (e + 1) := log2_mono (Nat.le_succ e)
    omega

private lemma powMeasure_mono {a b : ℕ} (h : a ≤ b) : powMeasure a ≤ powMeasure b := by
  unfold powMeasure
  by_cases ha : a = 0
  · subst a
    simp
  · have hb : b ≠ 0 := by omega
    rw [if_neg ha, if_neg hb]
    have hm := log2_mono h
    omega

private lemma powMeasure_half_le {d d' : ℕ} (hd : 0 < d) (hd' : d' ≤ d / 2) :
    powMeasure d' + 1 ≤ powMeasure d := by
  have h1 := powMeasure_mono hd'
  have h2 := powMeasure_half hd
  omega

private lemma powMeasure_le_log2_add_two (N : ℕ) :
    powMeasure N ≤ Nat.log2 (N + 2) + 1 := by
  by_cases hN : N = 0
  · subst N
    norm_num [powMeasure]
  · have hval : powMeasure N = Nat.log2 N + 1 := by
      unfold powMeasure
      rw [if_neg hN]
    rw [hval]
    have h := log2_mono (show N ≤ N + 2 by omega)
    omega

private lemma powNext_invariant (e : ℕ) (s : PowState 𝕜)
    (h : s.acc * s.base ^ s.exp = twoPow 𝕜 e) :
    let t := powNext s
    t.acc * t.base ^ t.exp = twoPow 𝕜 e := by
  unfold powNext
  dsimp only
  split_ifs with hpar
  · have hq : s.exp / 2 + s.exp / 2 = s.exp := by omega
    calc s.acc * (s.base * s.base) ^ (s.exp / 2)
        = s.acc * (s.base ^ (s.exp / 2) * s.base ^ (s.exp / 2)) := by rw [mul_pow]
      _ = s.acc * s.base ^ (s.exp / 2 + s.exp / 2) := by rw [← pow_add]
      _ = s.acc * s.base ^ s.exp := by rw [hq]
      _ = twoPow 𝕜 e := h
  · have hmod : s.exp % 2 = 1 := by omega
    have hq : s.exp / 2 + s.exp / 2 + 1 = s.exp := by omega
    calc (s.acc * s.base) * (s.base * s.base) ^ (s.exp / 2)
        = s.acc * ((s.base ^ (s.exp / 2) * s.base ^ (s.exp / 2)) * s.base) := by
          rw [mul_pow]; ring
      _ = s.acc * (s.base ^ (s.exp / 2 + s.exp / 2) * s.base) := by rw [← pow_add]
      _ = s.acc * s.base ^ (s.exp / 2 + s.exp / 2 + 1) := by rw [pow_succ]
      _ = s.acc * s.base ^ s.exp := by rw [hq]
      _ = twoPow 𝕜 e := h

private lemma powLoop_run (e : ℕ) :
    ∀ {s t : PowState 𝕜} {b : ℕ},
    (Kernel.loop powGuard (Kernel.act powNext)).run s t b →
    s.acc * s.base ^ s.exp = twoPow 𝕜 e →
    t.acc * t.base ^ t.exp = twoPow 𝕜 e ∧ t.exp = 0 ∧
      b ≤ 2 * powMeasure s.exp + 1 := by
  intro s t b hr
  induction hr with
  | stop hg =>
    rename_i x
    intro hs
    have hexp0 : x.exp = 0 := by
      unfold powGuard at hg
      omega
    refine ⟨hs, hexp0, ?_⟩
    · simp [powMeasure, hexp0]
  | @step x y z i j hg hb ht ih =>
    intro hs
    obtain ⟨hy, hi⟩ := hb
    subst hy
    subst hi
    have hstep := powNext_invariant e x hs
    have hhalf := powMeasure_half (n := x.exp) hg
    have hyexp : (powNext x).exp = x.exp / 2 := by
      unfold powNext
      split_ifs <;> rfl
    have hrec := ih hstep
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    have hbnd := hrec.2.2
    rw [hyexp] at hbnd
    omega

private lemma powTwo_run_spec (e : ℕ) (y : 𝕜) (k : ℕ)
    (h : (powTwoKernel (𝕜 := 𝕜)).run e y k) :
    y = twoPow 𝕜 e ∧ k ≤ powTwoCost e := by
  unfold powTwoKernel Kernel.map Kernel.prepare Kernel.thenDo at h
  rcases h with ⟨s2, i1, j1, hprep, hout, rfl⟩
  rcases hprep with ⟨s1, a1, b1, hstart, hloop, rfl⟩
  rcases hstart with ⟨rfl, rfl⟩
  rcases hout with ⟨rfl, rfl⟩
  have hloop' := powLoop_run e (s := powStart e) (t := s2) (b := b1) hloop (by
    unfold powStart
    simp [twoPow])
  obtain ⟨hinv, hexp0, hcost⟩ := hloop'
  have hy : s2.acc = twoPow 𝕜 e := by
    rw [hexp0, pow_zero, mul_one] at hinv
    exact hinv
  dsimp [powStart] at hcost
  refine ⟨hy, ?_⟩
  unfold powTwoCost
  have hle := powMeasure_le e
  omega

/-! ## Work bounds in the kernel framework -/

/-- Binary exponentiation computes `2^e` within its work estimate. -/
theorem powTwo_correct :
    Kernel.Solves (powTwoKernel (𝕜 := 𝕜))
      (fun e y => y = twoPow 𝕜 e) powTwoCost := by
  intro e
  have hloop : (Kernel.loop powGuard (Kernel.act powNext)).Meets (powStart e)
      (fun s => s.acc * s.base ^ s.exp = twoPow 𝕜 e ∧ ¬ powGuard s)
      (2 * powMeasure e + 1) := by
    apply Kernel.meets_loop (g := powGuard) (body := Kernel.act powNext)
      (I := fun (s : PowState 𝕜) => s.acc * s.base ^ s.exp = twoPow 𝕜 e)
      (credit := fun (s : PowState 𝕜) => 2 * powMeasure s.exp)
    · intro s hi hg
      refine ⟨powNext s, 1, ⟨rfl, rfl⟩, ?_, ?_⟩
      · exact powNext_invariant e s hi
      · have hhalf := powMeasure_half (n := s.exp) hg
        have hexp : (powNext s).exp = s.exp / 2 := by
          unfold powNext
          split_ifs <;> rfl
        rw [hexp]
        omega
    · unfold powStart
      simp [twoPow]
  have hpre : ((Kernel.loop powGuard (Kernel.act powNext)).prepare powStart).Meets e
      (fun s => s.acc * s.base ^ s.exp = twoPow 𝕜 e ∧ ¬ powGuard s)
      (1 + (2 * powMeasure e + 1)) :=
    Kernel.Meets.prepare powStart hloop
  have hmap := Kernel.Meets.map (p := (Kernel.loop powGuard (Kernel.act powNext)).prepare powStart)
    (Q := fun (s : PowState 𝕜) => s.acc * s.base ^ s.exp = twoPow 𝕜 e ∧ ¬ powGuard s)
    (goal := fun (y : 𝕜) => y = twoPow 𝕜 e)
    hpre (fun (s : PowState 𝕜) => s.acc) (fun (s : PowState 𝕜) hs => by
      obtain ⟨hinv, hguard⟩ := hs
      have hexp0 : s.exp = 0 := by
        unfold powGuard at hguard
        omega
      rw [hexp0, pow_zero, mul_one] at hinv
      exact hinv)
  refine hmap.weaken (fun _ hy => hy) ?_
  have hle := powMeasure_le e
  unfold powTwoCost
  omega

private lemma hSearchKernel_correct :
    Kernel.Solves (hSearchKernel (𝕜 := 𝕜))
      (fun (q : ℕ × 𝕜) (y : ℕ × 𝕜) =>
        y = (hExponent q.1 q.2, q.2))
      (fun q => 20 * (Nat.log2 (q.1 + 2) + 1) ^ 2 + 3) := by
  intro q
  rcases q with ⟨N, x⟩
  let h := hExponent N x
  let L := Nat.log2 (N + 2) + 1
  let I : HSearchState 𝕜 → Prop := fun s =>
    s.lo ≤ h ∧ h ≤ s.hi ∧ s.hi ≤ N ∧ s.x = x
  let credit : HSearchState 𝕜 → ℕ := fun s =>
    (20 * L) * powMeasure (s.hi - s.lo)
  have hspec := hExponent_spec N x
  dsimp only [h] at hspec
  obtain ⟨hleN, hpowle, hpowfalse⟩ := hspec
  have hbody_step : ∀ s, I s → hSearchGuard s →
      ∃ t k, hSearchBody.run s t k ∧ I t ∧
        1 + k + credit t ≤ credit s := by
    intro s hs hg
    obtain ⟨hs_loh, hs_hhi, hs_hiN, hs_x⟩ := hs
    dsimp [hSearchGuard] at hg
    have hmid_gt : s.lo < hMid s := by
      dsimp [hMid]; omega
    have hmid_le : hMid s ≤ s.hi := by
      dsimp [hMid]; omega
    have hmid_le_N : hMid s ≤ N := le_trans hmid_le hs_hiN
    obtain ⟨yp, kp, hpwrun, hpwpost, hpwcost⟩ :=
      powTwo_correct (𝕜 := 𝕜) (hMid s)
    have hmidrun : hMidKernel.run s (hMid s, s) 1 := by
      unfold hMidKernel Kernel.act
      exact ⟨rfl, rfl⟩
    have hpowfirst : hPowKernel.run (hMid s, s) (yp, s) kp := by
      unfold hPowKernel Kernel.first
      exact ⟨hpwrun, rfl⟩
    have hrun : hSearchBody.run s (hUpdate (yp, s)) (kp + 2) := by
      unfold hSearchBody Kernel.thenDo
      refine ⟨(yp, s), 1 + kp, 1, ?_, ?_, by omega⟩
      · refine ⟨(hMid s, s), 1, kp, hmidrun, hpowfirst, rfl⟩
      · unfold Kernel.act
        exact ⟨rfl, rfl⟩
    have hkp_le : kp ≤ 2 * L + 3 := by
      have hpc := hpwcost
      unfold powTwoCost at hpc
      have hlogm := log2_mono (show hMid s + 1 ≤ N + 2 by omega)
      dsimp [L]
      omega
    have hLge : 1 ≤ L := by
      dsimp [L]; omega
    have hkp3 : kp + 3 ≤ 20 * L := by omega
    by_cases hcond : yp ≤ |s.x| + 1
    · have hpow_mid_le : twoPow 𝕜 (hMid s) ≤ |x| + 1 := by
        rw [hpwpost, hs_x] at hcond
        exact hcond
      have hmid_le_h : hMid s ≤ h := by
        by_contra hnot
        have hlt : h < hMid s := Nat.lt_of_not_ge hnot
        exact hpowfalse (hMid s) hlt hmid_le_N hpow_mid_le
      have ht_form : hUpdate (yp, s) =
          { lo := hMid s, hi := s.hi, x := s.x } := by
        unfold hUpdate
        rw [if_pos hcond]
      have hlen : (hUpdate (yp, s)).hi - (hUpdate (yp, s)).lo ≤ (s.hi - s.lo) / 2 := by
        rw [ht_form]
        dsimp [hMid]; omega
      refine ⟨hUpdate (yp, s), kp + 2, hrun, ?_, ?_⟩
      · rw [ht_form]
        dsimp [I]
        exact ⟨hmid_le_h, hs_hhi, hs_hiN, hs_x⟩
      · have hmdec : powMeasure ((hUpdate (yp, s)).hi - (hUpdate (yp, s)).lo) + 1 ≤
            powMeasure (s.hi - s.lo) :=
          powMeasure_half_le (by omega) hlen
        have hcred : credit (hUpdate (yp, s)) + 20 * L ≤ credit s := by
          dsimp [credit]
          have hm := Nat.mul_le_mul_left (20 * L) hmdec
          rw [Nat.mul_add, Nat.mul_one] at hm
          exact hm
        omega
    · have hpow_mid_gt : ¬ twoPow 𝕜 (hMid s) ≤ |x| + 1 := by
        intro hle
        apply hcond
        rwa [hpwpost, hs_x]
      have hmid_gt_h : h < hMid s := by
        by_contra hnot
        have hle : hMid s ≤ h := Nat.le_of_not_gt hnot
        have h1 : twoPow 𝕜 (hMid s) ≤ twoPow 𝕜 h := twoPow_mono hle
        exact hpow_mid_gt (le_trans h1 hpowle)
      have hle_hm1 : h ≤ hMid s - 1 := by omega
      have ht_form : hUpdate (yp, s) =
          { lo := s.lo, hi := hMid s - 1, x := s.x } := by
        unfold hUpdate
        rw [if_neg hcond]
      have hlen : (hUpdate (yp, s)).hi - (hUpdate (yp, s)).lo ≤ (s.hi - s.lo) / 2 := by
        rw [ht_form]
        dsimp [hMid]; omega
      refine ⟨hUpdate (yp, s), kp + 2, hrun, ?_, ?_⟩
      · rw [ht_form]
        dsimp [I]
        exact ⟨hs_loh, hle_hm1, by omega, hs_x⟩
      · have hmdec : powMeasure ((hUpdate (yp, s)).hi - (hUpdate (yp, s)).lo) + 1 ≤
            powMeasure (s.hi - s.lo) :=
          powMeasure_half_le (by omega) hlen
        have hcred : credit (hUpdate (yp, s)) + 20 * L ≤ credit s := by
          dsimp [credit]
          have hm := Nat.mul_le_mul_left (20 * L) hmdec
          rw [Nat.mul_add, Nat.mul_one] at hm
          exact hm
        omega
  have hloop : (Kernel.loop hSearchGuard hSearchBody).Meets (hSearchStart (N, x))
      (fun s => I s ∧ ¬ hSearchGuard s) (credit (hSearchStart (N, x)) + 1) := by
    apply Kernel.meets_loop (g := hSearchGuard) (body := hSearchBody)
      (I := I) (credit := credit)
    · exact hbody_step
    · dsimp [I, hSearchStart, h]
      exact ⟨Nat.zero_le h, hleN, le_rfl, rfl⟩
  have hpre := Kernel.Meets.prepare (p := Kernel.loop hSearchGuard hSearchBody)
    hSearchStart hloop
  have hmap := Kernel.Meets.map
    (p := (Kernel.loop hSearchGuard hSearchBody).prepare hSearchStart)
    (Q := fun s => I s ∧ ¬ hSearchGuard s)
    (goal := fun (y : ℕ × 𝕜) => y = (hExponent N x, x))
    hpre (fun s => (s.lo, s.x)) (fun s hs => by
      obtain ⟨hI, hng⟩ := hs
      obtain ⟨hlo, hhi, _, hx⟩ := hI
      have hle : s.hi ≤ s.lo := Nat.le_of_not_gt hng
      have hlo_eq : s.lo = hExponent N x :=
        le_antisymm hlo (le_trans hhi hle)
      exact Prod.ext hlo_eq hx)
  have hcredit_start : credit (hSearchStart (N, x)) ≤ 20 * L ^ 2 := by
    dsimp [credit, hSearchStart]
    have hpm := powMeasure_le_log2_add_two N
    have hL' : Nat.log2 (N + 2) + 1 = L := rfl
    rw [hL'] at hpm
    have hm := Nat.mul_le_mul_left (20 * L) hpm
    calc (20 * L) * powMeasure N ≤ (20 * L) * L := hm
      _ = 20 * L ^ 2 := by ring
  have hLval : L = Nat.log2 (N + 2) + 1 := rfl
  rw [hLval] at hcredit_start
  unfold hSearchKernel
  refine hmap.weaken (fun _ hy => hy) ?_
  dsimp only at ⊢
  omega

/-- The `H` evaluator computes `H` within its work estimate. -/
theorem evalH_correct :
    Kernel.Solves (evalHKernel (𝕜 := 𝕜))
      (fun (q : ℕ × 𝕜) (y : 𝕜) => y = evalH q.1 q.2)
      (evalHCost (𝕜 := 𝕜)) := by
  have hact : (Kernel.act (fun q : ℕ × 𝕜 => hFormula q.1 q.2)).Solves
      (fun (q : ℕ × 𝕜) (z : 𝕜) => z = hFormula q.1 q.2) (fun _ => 1) :=
    Kernel.solves_act _ (fun _ => rfl)
  have h := Kernel.Solves.thenDo
    (p := hSearchKernel (𝕜 := 𝕜))
    (r := Kernel.act (fun q : ℕ × 𝕜 => hFormula q.1 q.2))
    (P := fun (q : ℕ × 𝕜) (y : ℕ × 𝕜) => y = (hExponent q.1 q.2, q.2))
    (R := fun (y : ℕ × 𝕜) (z : 𝕜) => z = hFormula y.1 y.2)
    (a := fun q : ℕ × 𝕜 => 20 * (Nat.log2 (q.1 + 2) + 1) ^ 2 + 3)
    (rest := fun (_ : ℕ × 𝕜) => 1)
    (total := fun q : ℕ × 𝕜 => evalHCost (𝕜 := 𝕜) q)
    (hSearchKernel_correct (𝕜 := 𝕜)) hact (by
      intro q y hy
      unfold evalHCost
      omega)
  refine h.refine (fun q z hz => ?_)
  obtain ⟨y, hy, hz'⟩ := hz
  rw [hy] at hz'
  rw [hz']
  rfl

private lemma iSearchKernel_correct :
    Kernel.Solves (iSearchKernel (𝕜 := 𝕜))
      (fun (q : ℕ × 𝕜) (y : ℕ × 𝕜) =>
        y = (invExponent q.1 q.2, q.2))
      (fun q => 4 * (Nat.log2 (q.1 + 2) + 1) + 3) := by
  intro q
  rcases q with ⟨B, y0⟩
  let h := invExponent B y0
  let L := Nat.log2 (B + 2) + 1
  let I : ISearchState 𝕜 → Prop := fun s =>
    s.lo ≤ h ∧ h ≤ s.hi ∧ s.hi ≤ B ∧ s.y = y0
  let credit : ISearchState 𝕜 → ℕ := fun s =>
    4 * powMeasure (s.hi - s.lo)
  have hspec := invExponent_spec B y0
  dsimp only [h] at hspec
  obtain ⟨hleB, hlo, hfalse⟩ := hspec
  have hbody_step : ∀ s, I s → iSearchGuard s →
      ∃ t k, iSearchBody.run s t k ∧ I t ∧
        1 + k + credit t ≤ credit s := by
    intro s hs hg
    obtain ⟨hs_loh, hs_hhi, hs_hiB, hs_y⟩ := hs
    dsimp [iSearchGuard] at hg
    have hmid_gt : s.lo < iMid s := by
      dsimp [iMid]; omega
    have hmid_le : iMid s ≤ s.hi := by
      dsimp [iMid]; omega
    have hmid_le_B : iMid s ≤ B := le_trans hmid_le hs_hiB
    have hrun : iSearchBody.run s (iStep s) 1 := by
      unfold iSearchBody Kernel.act
      exact ⟨rfl, rfl⟩
    by_cases hcond : ((iMid s : ℕ) : 𝕜) ≤ |s.y|
    · have hmid_le_h : iMid s ≤ h := by
        by_contra hnot
        have hlt : h < iMid s := Nat.lt_of_not_ge hnot
        have hcond' : ((iMid s : ℕ) : 𝕜) ≤ |y0| := by
          simpa [hs_y] using hcond
        exact hfalse (iMid s) hlt hmid_le_B hcond'
      have ht_form : iStep s = { lo := iMid s, hi := s.hi, y := s.y } := by
        unfold iStep
        dsimp only
        rw [if_pos hcond]
      have hlen : (iStep s).hi - (iStep s).lo ≤ (s.hi - s.lo) / 2 := by
        rw [ht_form]
        dsimp [iMid]; omega
      refine ⟨iStep s, 1, hrun, ?_, ?_⟩
      · rw [ht_form]
        dsimp [I]
        exact ⟨hmid_le_h, hs_hhi, hs_hiB, hs_y⟩
      · have hmdec : powMeasure ((iStep s).hi - (iStep s).lo) + 1 ≤
            powMeasure (s.hi - s.lo) :=
          powMeasure_half_le (by omega) hlen
        have hcred : credit (iStep s) + 4 ≤ credit s := by
          dsimp [credit]
          have hm := Nat.mul_le_mul_left 4 hmdec
          rw [Nat.mul_add, Nat.mul_one] at hm
          exact hm
        omega
    · have hmid_gt_h : h < iMid s := by
        by_contra hnot
        have hle : iMid s ≤ h := Nat.le_of_not_gt hnot
        have hcast : ((iMid s : ℕ) : 𝕜) ≤ (h : 𝕜) := Nat.cast_le.mpr hle
        have hle_y : ((iMid s : ℕ) : 𝕜) ≤ |y0| := le_trans hcast hlo
        have hle_sy : ((iMid s : ℕ) : 𝕜) ≤ |s.y| := by simpa [hs_y] using hle_y
        exact hcond hle_sy
      have hle_hm1 : h ≤ iMid s - 1 := by omega
      have ht_form : iStep s = { lo := s.lo, hi := iMid s - 1, y := s.y } := by
        unfold iStep
        dsimp only
        rw [if_neg hcond]
      have hlen : (iStep s).hi - (iStep s).lo ≤ (s.hi - s.lo) / 2 := by
        rw [ht_form]
        dsimp [iMid]; omega
      refine ⟨iStep s, 1, hrun, ?_, ?_⟩
      · rw [ht_form]
        dsimp [I]
        exact ⟨hs_loh, hle_hm1, by omega, hs_y⟩
      · have hmdec : powMeasure ((iStep s).hi - (iStep s).lo) + 1 ≤
            powMeasure (s.hi - s.lo) :=
          powMeasure_half_le (by omega) hlen
        have hcred : credit (iStep s) + 4 ≤ credit s := by
          dsimp [credit]
          have hm := Nat.mul_le_mul_left 4 hmdec
          rw [Nat.mul_add, Nat.mul_one] at hm
          exact hm
        omega
  have hloop : (Kernel.loop iSearchGuard iSearchBody).Meets (iSearchStart (B, y0))
      (fun s => I s ∧ ¬ iSearchGuard s) (credit (iSearchStart (B, y0)) + 1) := by
    apply Kernel.meets_loop (g := iSearchGuard) (body := iSearchBody)
      (I := I) (credit := credit)
    · exact hbody_step
    · dsimp [I, iSearchStart, h]
      exact ⟨Nat.zero_le h, hleB, le_rfl, rfl⟩
  have hpre := Kernel.Meets.prepare (p := Kernel.loop iSearchGuard iSearchBody)
    iSearchStart hloop
  have hmap := Kernel.Meets.map
    (p := (Kernel.loop iSearchGuard iSearchBody).prepare iSearchStart)
    (Q := fun s => I s ∧ ¬ iSearchGuard s)
    (goal := fun (z : ℕ × 𝕜) => z = (invExponent B y0, y0))
    hpre (fun s => (s.lo, s.y)) (fun s hs => by
      obtain ⟨hI, hng⟩ := hs
      obtain ⟨hlo, hhi, _, hy⟩ := hI
      have hle : s.hi ≤ s.lo := Nat.le_of_not_gt hng
      have hlo_eq : s.lo = invExponent B y0 :=
        le_antisymm hlo (le_trans hhi hle)
      exact Prod.ext hlo_eq hy)
  have hcredit_start : credit (iSearchStart (B, y0)) ≤ 4 * L := by
    dsimp [credit, iSearchStart]
    have hpm := powMeasure_le_log2_add_two B
    have hL' : Nat.log2 (B + 2) + 1 = L := rfl
    rw [hL'] at hpm
    have hm := Nat.mul_le_mul_left 4 hpm
    exact hm
  have hLval : L = Nat.log2 (B + 2) + 1 := rfl
  rw [hLval] at hcredit_start
  unfold iSearchKernel
  refine hmap.weaken (fun _ hz => hz) ?_
  dsimp only at ⊢
  omega

/-- The `H⁻¹` evaluator computes `H⁻¹` within its work estimate. -/
-- Sketch: Mirror the already-proved `evalH_correct`: same loop rule for the binary search (`iSearchKernel`, body is a single `Kernel.act`, so each iteration costs 1 and the loop runs ≤ log2 (B+2)+1 times since the interval halves), then `thenDo` with `iPrepKernel`, `powTwo_correct` for `iPowKernel` (framed with `.first`), and `iFinishKernel`. The postcondition: the search returns `invExponent` (`largestTrue` agreement, as for `hExponent`) and `invFormulaWithPow j (2^j) y = invFormula j y`.
theorem evalHinv_correct :
    Kernel.Solves (evalHinvKernel (𝕜 := 𝕜))
      (fun (q : ℕ × 𝕜) (y : 𝕜) => y = evalHinv q.1 q.2)
      (evalHinvCost (𝕜 := 𝕜)) := by
  have hPrep : iPrepKernel.Solves
      (fun (q : ℕ × 𝕜) (z : ℕ × (ℕ × 𝕜)) => z = (q.1, q)) (fun _ => 1) :=
    Kernel.solves_act _ (fun _ => rfl)
  have hSearchPrep : (iSearchKernel.thenDo iPrepKernel).Solves
      (fun (q : ℕ × 𝕜) (z : ℕ × (ℕ × 𝕜)) =>
        z = (invExponent q.1 q.2, (invExponent q.1 q.2, q.2)))
      (fun q => 4 * (Nat.log2 (q.1 + 2) + 1) + 4) := by
    have h := Kernel.Solves.thenDo (p := iSearchKernel (𝕜 := 𝕜)) (r := iPrepKernel)
      (P := fun (q : ℕ × 𝕜) (a : ℕ × 𝕜) =>
        a = (invExponent q.1 q.2, q.2))
      (R := fun (a : ℕ × 𝕜) (z : ℕ × (ℕ × 𝕜)) => z = (a.1, a))
      (a := fun q : ℕ × 𝕜 => 4 * (Nat.log2 (q.1 + 2) + 1) + 3)
      (rest := fun _ => 1)
      (total := fun q : ℕ × 𝕜 => 4 * (Nat.log2 (q.1 + 2) + 1) + 4)
      (iSearchKernel_correct (𝕜 := 𝕜)) hPrep (by
        intro q a ha
        omega)
    exact h.refine (fun q z hz => by
      obtain ⟨a, ha, hz⟩ := hz
      rw [ha] at hz
      exact hz)
  have hPow : iPowKernel.Solves
      (fun (z : ℕ × (ℕ × 𝕜)) (w : 𝕜 × (ℕ × 𝕜)) =>
        w.1 = twoPow 𝕜 z.1 ∧ w.2 = z.2)
      (fun z : ℕ × (ℕ × 𝕜) => powTwoCost z.1) := by
    simpa [iPowKernel] using
      (Kernel.Solves.first (p := powTwoKernel (𝕜 := 𝕜))
        (P := fun e (v : 𝕜) => v = twoPow 𝕜 e) (a := powTwoCost)
        (powTwo_correct (𝕜 := 𝕜)) (ℕ × 𝕜))
  have hSearchPrepPow : ((iSearchKernel.thenDo iPrepKernel).thenDo iPowKernel).Solves
      (fun (q : ℕ × 𝕜) (w : 𝕜 × (ℕ × 𝕜)) =>
        w.1 = twoPow 𝕜 (invExponent q.1 q.2) ∧
          w.2 = (invExponent q.1 q.2, q.2))
      (fun q : ℕ × 𝕜 =>
        (4 * (Nat.log2 (q.1 + 2) + 1) + 4) + powTwoCost (invExponent q.1 q.2)) := by
    have h := Kernel.Solves.thenDo
      (p := iSearchKernel.thenDo iPrepKernel) (r := iPowKernel (𝕜 := 𝕜))
      (P := fun (q : ℕ × 𝕜) (z : ℕ × (ℕ × 𝕜)) =>
        z = (invExponent q.1 q.2, (invExponent q.1 q.2, q.2)))
      (R := fun (z : ℕ × (ℕ × 𝕜)) (w : 𝕜 × (ℕ × 𝕜)) =>
        w.1 = twoPow 𝕜 z.1 ∧ w.2 = z.2)
      (a := fun q : ℕ × 𝕜 => 4 * (Nat.log2 (q.1 + 2) + 1) + 4)
      (rest := fun z : ℕ × (ℕ × 𝕜) => powTwoCost z.1)
      (total := fun q : ℕ × 𝕜 =>
        (4 * (Nat.log2 (q.1 + 2) + 1) + 4) + powTwoCost (invExponent q.1 q.2))
      hSearchPrep hPow (by
        intro q z hz
        rw [hz])
    exact h.refine (fun q w hw => by
      obtain ⟨z, hz, hw⟩ := hw
      rw [hz] at hw
      exact ⟨hw.1, by rw [hw.2]⟩)
  have hFinish : iFinishKernel.Solves
      (fun (z : 𝕜 × (ℕ × 𝕜)) (w : 𝕜) =>
        w = invFormulaWithPow z.2.1 z.1 z.2.2)
      (fun _ => 1) :=
    Kernel.solves_act _ (fun _ => rfl)
  have hAll := Kernel.Solves.thenDo
    (p := (iSearchKernel.thenDo iPrepKernel).thenDo iPowKernel)
    (r := iFinishKernel (𝕜 := 𝕜))
    (P := fun (q : ℕ × 𝕜) (w : 𝕜 × (ℕ × 𝕜)) =>
      w.1 = twoPow 𝕜 (invExponent q.1 q.2) ∧
        w.2 = (invExponent q.1 q.2, q.2))
    (R := fun (z : 𝕜 × (ℕ × 𝕜)) (w : 𝕜) =>
      w = invFormulaWithPow z.2.1 z.1 z.2.2)
    (a := fun q : ℕ × 𝕜 =>
      (4 * (Nat.log2 (q.1 + 2) + 1) + 4) + powTwoCost (invExponent q.1 q.2))
    (rest := fun _ => 1)
    (total := fun q : ℕ × 𝕜 =>
      ((4 * (Nat.log2 (q.1 + 2) + 1) + 4) +
        powTwoCost (invExponent q.1 q.2)) + 1)
    hSearchPrepPow hFinish (by intro q w hw; omega)
  unfold evalHinvKernel
  refine hAll.refine (fun q z hz => ?_) |>.bound ?_
  · obtain ⟨w, hwP, hwR⟩ := hz
    obtain ⟨hw1, hw2⟩ := hwP
    rw [hwR]
    rw [hw1, hw2]
    unfold evalHinv invFormulaWithPow invFormula invPositive
    split_ifs <;> rfl
  · intro q
    rcases q with ⟨B, y0⟩
    have hspec := invExponent_spec B y0
    obtain ⟨hkB, -, -⟩ := hspec
    have hlog : Nat.log2 (invExponent B y0 + 1) ≤ Nat.log2 (B + 2) :=
      log2_mono (by omega)
    show ((4 * (Nat.log2 (B + 2) + 1) + 4) +
      powTwoCost (invExponent B y0)) + 1 ≤ 20 * (Nat.log2 (B + 2) + 1) + 20
    unfold powTwoCost
    omega

/-- The `H` evaluator runs in `O((log N)^2)` work for cutoff `N`. -/
theorem evalH_work :
    Kernel.RunsIn (evalHKernel (𝕜 := 𝕜))
      (fun (q : ℕ × 𝕜) (y : 𝕜) => y = evalH q.1 q.2)
      (fun (q : ℕ × 𝕜) => (Nat.log2 (q.1 + 2) + 1) ^ 2) := by
  refine ⟨20, evalH_correct.bound ?_⟩
  intro q
  unfold evalHCost
  nlinarith

/-- The `H⁻¹` evaluator runs in `O(log B)` work for cutoff `B`. -/
-- Sketch: From `evalHinv_correct` exactly as `evalH_work` follows from `evalH_correct`: `evalHinvCost q ≤ 40 * (Nat.log2 (q.1+2) + 1)`, so RunsIn with constant 40 (`Kernel.Solves.runsIn`/`RunsIn.bound`, whatever `evalH_work` used).
theorem evalHinv_work :
    Kernel.RunsIn (evalHinvKernel (𝕜 := 𝕜))
      (fun (q : ℕ × 𝕜) (y : 𝕜) => y = evalHinv q.1 q.2)
      (fun (q : ℕ × 𝕜) => Nat.log2 (q.1 + 2) + 1) := by
  refine ⟨20, evalHinv_correct.bound ?_⟩
  intro q
  dsimp only
  unfold evalHinvCost
  omega

/-! ## Work bounds in terms of the paper's scale `R` -/

section ScaleWork

variable {ι : Type*}

private lemma exists_logb_sq_le_mul :
    ∃ B : ℕ, ∀ x : ℝ, 1 ≤ x → (Real.logb 2 x) ^ 2 ≤ (B : ℝ) * x := by
  obtain ⟨B, hB⟩ := exists_nat_ge (4 / (Real.log 2) ^ 2)
  refine ⟨B, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))
    rw [← Real.sqrt_eq_rpow] at h
    have hhalf : Real.sqrt x / (1 / 2 : ℝ) = 2 * Real.sqrt x := by field_simp
    rwa [hhalf] at h
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hlog_sq : (Real.log x) ^ 2 ≤ 4 * x := by
    nlinarith [Real.sq_sqrt hx0, hlogx, hlog_nonneg, hsqrt_nonneg]
  have hden_pos : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2pos
  have hval : Real.logb 2 x = Real.log x / Real.log 2 := rfl
  rw [hval, div_pow]
  calc (Real.log x) ^ 2 / (Real.log 2) ^ 2
      ≤ (4 * x) / (Real.log 2) ^ 2 :=
        div_le_div_of_nonneg_right hlog_sq (le_of_lt hden_pos)
    _ = (4 / (Real.log 2) ^ 2) * x := by ring
    _ ≤ (B : ℝ) * x := mul_le_mul_of_nonneg_right hB hx0

private lemma natLog2_sq_polylog (K c : ℕ) :
    ∃ D : ℕ, ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
      (n : ℝ) ≤ (K : ℝ) * L ^ c →
      (Nat.log2 (n + 2) + 1) ^ 2 ≤ D * Nat.ceil L := by
  obtain ⟨B, hB⟩ := exists_logb_sq_le_mul
  obtain ⟨A, hA⟩ := exists_nat_ge (Real.logb 2 ((K : ℝ) + 2))
  refine ⟨2 * (A + 1) ^ 2 + 2 * c ^ 2 * B, fun n L hL hn => ?_⟩
  let M := Nat.ceil L
  have hM1 : 1 ≤ M := by
    have h := Nat.ceil_mono hL
    simpa [M] using h
  have hLleM : L ≤ (M : ℝ) := Nat.le_ceil L
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (show 0 < M by omega)
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hpowM1 : (1 : ℝ) ≤ (M : ℝ) ^ c := one_le_pow₀ hM1r
  have hLpow : L ^ c ≤ (M : ℝ) ^ c := pow_le_pow_left₀ (le_trans zero_le_one hL) hLleM c
  have hn_le : (n : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ c :=
    le_trans hn (mul_le_mul_of_nonneg_left hLpow (Nat.cast_nonneg K))
  have hn2_le : (n : ℝ) + 2 ≤ ((K : ℝ) + 2) * (M : ℝ) ^ c := by
    have h2 : (2 : ℝ) ≤ 2 * (M : ℝ) ^ c := by linarith
    calc (n : ℝ) + 2 ≤ (K : ℝ) * (M : ℝ) ^ c + 2 * (M : ℝ) ^ c := by linarith
      _ = ((K : ℝ) + 2) * (M : ℝ) ^ c := by ring
  let q := Nat.log2 (n + 2)
  have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hn2_cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have hq_le : (q : ℝ) ≤ Real.logb 2 ((K : ℝ) + 2) +
      (c : ℝ) * Real.logb 2 (M : ℝ) := by
    calc (q : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := Real.log2_le_logb (n + 2)
      _ ≤ Real.logb 2 (((K : ℝ) + 2) * (M : ℝ) ^ c) := by
        apply Real.logb_le_logb_of_le (by norm_num) hnpos
        rw [hn2_cast]
        exact hn2_le
      _ = Real.logb 2 ((K : ℝ) + 2) + Real.logb 2 ((M : ℝ) ^ c) := by
        rw [Real.logb_mul (by positivity) (by positivity)]
      _ = Real.logb 2 ((K : ℝ) + 2) + (c : ℝ) * Real.logb 2 (M : ℝ) := by
        rw [Real.logb_pow]
  have hlogM_nonneg : 0 ≤ Real.logb 2 (M : ℝ) :=
    Real.logb_nonneg (by norm_num) hM1r
  have hA' : Real.logb 2 ((K : ℝ) + 2) ≤ (A : ℝ) := hA
  have hq1 : (q : ℝ) + 1 ≤ ((A : ℝ) + 1) + (c : ℝ) * Real.logb 2 (M : ℝ) := by
    linarith
  have hterm_nonneg : 0 ≤ (c : ℝ) * Real.logb 2 (M : ℝ) :=
    mul_nonneg (Nat.cast_nonneg c) hlogM_nonneg
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1) hq1 2
  have hsq2 : ((q : ℝ) + 1) ^ 2 ≤
      2 * ((A : ℝ) + 1) ^ 2 + 2 * ((c : ℝ) * Real.logb 2 (M : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (((A : ℝ) + 1) - (c : ℝ) * Real.logb 2 (M : ℝ))]
  have hB' := hB (M : ℝ) hM1r
  have hsq3 : ((q : ℝ) + 1) ^ 2 ≤
      2 * ((A : ℝ) + 1) ^ 2 + 2 * (c : ℝ) ^ 2 * ((B : ℝ) * (M : ℝ)) := by
    have hc2 : 0 ≤ 2 * (c : ℝ) ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hB' hc2
    nlinarith [hsq2, h]
  have hconst : 2 * ((A : ℝ) + 1) ^ 2 ≤ 2 * ((A : ℝ) + 1) ^ 2 * (M : ℝ) := by
    have hnn : 0 ≤ 2 * ((A : ℝ) + 1) ^ 2 := by positivity
    nlinarith [hnn, hM1r]
  have hfinal_real : ((q : ℝ) + 1) ^ 2 ≤
      ((2 * (A + 1) ^ 2 + 2 * c ^ 2 * B : ℕ) : ℝ) * (M : ℝ) := by
    push_cast
    nlinarith [hsq3, hconst]
  have hcast : (((Nat.log2 (n + 2) + 1) ^ 2 : ℕ) : ℝ) = ((q : ℝ) + 1) ^ 2 := by
    dsimp [q]
    push_cast
    ring
  have hfinal_cast : (((Nat.log2 (n + 2) + 1) ^ 2 : ℕ) : ℝ) ≤
      (((2 * (A + 1) ^ 2 + 2 * c ^ 2 * B) * M : ℕ) : ℝ) := by
    calc (((Nat.log2 (n + 2) + 1) ^ 2 : ℕ) : ℝ)
        = ((q : ℝ) + 1) ^ 2 := hcast
      _ ≤ ((2 * (A + 1) ^ 2 + 2 * c ^ 2 * B : ℕ) : ℝ) * (M : ℝ) := hfinal_real
      _ = (((2 * (A + 1) ^ 2 + 2 * c ^ 2 * B) * M : ℕ) : ℝ) := by push_cast; ring
  exact_mod_cast hfinal_cast

private lemma natLog2_add_two_le_logb {n : ℕ} {x : ℝ} (hx : 0 < x)
    (hn : (n : ℝ) + 2 ≤ x) :
    (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 x := by
  have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hn2_cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  calc (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        Real.log2_le_logb (n + 2)
    _ ≤ Real.logb 2 x := by
        apply Real.logb_le_logb_of_le (by norm_num) hnpos
        rw [hn2_cast]
        exact hn

private lemma ceil_one_le (L : ℝ) (hL : 1 ≤ L) : 1 ≤ Nat.ceil L := by
  have h := Nat.ceil_mono hL
  simpa using h

/-- For input cutoff `N` bounded by a fixed power of `log₂ R`, the `H`
evaluator uses `O(log R)` work in total (and its binary search performs
`O(log log R) ≤ O(log R)` comparisons). -/
-- Sketch: evalHCost = 20 (log2 (N+2) + 1)^2 + 20. From PolylogIn N: N ≤ C₀ L^c with L = logb 2 base ≥ 1. log2 (N+2) + 1 ≤ N + 2 ≤ (C₀ + 2) L^c, hence (·)^2 ≤ (C₀+2)^2 L^(2c)… that is polylog, not O(L). For the stated `C * ⌈L⌉` bound use instead log2 (N + 2) ≤ log2 (C₀ L^c + 2) ≤ c·log2 L + log2 (C₀+2) + 1 ≤ (c + C₀ + 3) L (since log2 L ≤ L); squared is ≤ (c+C₀+3)^2 L^2 — still not ≤ C L. If the statement is false (it needs (log log)^2 ≤ C log, which IS true: (log2 L + K)^2 ≤ C·L for a suitable C because (log x)^2 = O(x)), prove it via `(Nat.log2 n)^2 ≤ 4 n`-type bounds: (a + b)^2 ≤ 2a^2 + 2b^2 and (log2 L)^2 ≤ 4L for L ≥ 1 (Real.log bounds or Nat lemma on log2). Work in ℕ with `Nat.log2_le`, `Nat.lt_pow_succ_log_self`.
theorem evalH_cost_polylog (R : ι → ℝ) (N : ι → ℕ) (x : ι → 𝕜)
    (hN : PolylogIn R (fun i => (N i : ℝ)))
    (hx : ∀ i, |x i| + 1 ≤ twoPow 𝕜 (N i)) :
    ∃ C : ℕ, ∀ i,
      (evalHCost (𝕜 := 𝕜)) (N i, x i) ≤
        C * Nat.ceil (Real.logb 2 (base R i)) := by
  rcases hN with ⟨C0, c, hC0⟩
  obtain ⟨D, hD⟩ := natLog2_sq_polylog C0 c
  refine ⟨20 * D + 20, fun i => ?_⟩
  have hL : 1 ≤ Real.logb 2 (base R i) := one_le_logb_base R i
  have hM1 : 1 ≤ Nat.ceil (Real.logb 2 (base R i)) := ceil_one_le _ hL
  have hsq := hD (N i) (Real.logb 2 (base R i)) hL (hC0 i)
  unfold evalHCost
  have h1 : 20 * (Nat.log2 (N i + 2) + 1) ^ 2 ≤
      20 * (D * Nat.ceil (Real.logb 2 (base R i))) := Nat.mul_le_mul_left 20 hsq
  have h2 : 20 ≤ 20 * Nat.ceil (Real.logb 2 (base R i)) := by
    simpa using Nat.mul_le_mul_left 20 hM1
  calc 20 * (Nat.log2 (N i + 2) + 1) ^ 2 + 20
      ≤ 20 * (D * Nat.ceil (Real.logb 2 (base R i))) +
          20 * Nat.ceil (Real.logb 2 (base R i)) := Nat.add_le_add h1 h2
    _ = (20 * D + 20) * Nat.ceil (Real.logb 2 (base R i)) := by ring

/-- Real-input form with `|x i| ≤ (base R i)^c`, matching the paper's
polynomial input range `[−R^c, R^c]`. -/
-- Sketch: Instantiate the arithmetic of evalH_cost_polylog with N = ⌈c·L⌉ + 2 (no PolylogIn hypothesis needed: N ≤ (c+3) L directly).
theorem evalH_cost_poly_inputs (R : ι → ℝ) (c : ℕ) (x : ι → ℝ)
    (hx : ∀ i, |x i| ≤ base R i ^ c) :
    ∃ C : ℕ, ∀ i,
      (evalHCost (𝕜 := ℝ))
          (Nat.ceil (c * Real.logb 2 (base R i)) + 2, x i) ≤
        C * Nat.ceil (Real.logb 2 (base R i)) := by
  obtain ⟨D, hD⟩ := natLog2_sq_polylog (c + 3) 1
  refine ⟨20 * D + 20, fun i => ?_⟩
  let L := Real.logb 2 (base R i)
  let N := Nat.ceil (c * L) + 2
  have hL : 1 ≤ L := one_le_logb_base R i
  have hM1 : 1 ≤ Nat.ceil L := ceil_one_le _ hL
  have hceilLt : (Nat.ceil (c * L) : ℝ) < c * L + 1 := by
    apply Nat.ceil_lt_add_one
    positivity
  have hN_le : (N : ℝ) ≤ ((c + 3 : ℕ) : ℝ) * L ^ 1 := by
    have h1 : (N : ℝ) ≤ c * L + 3 := by
      dsimp [N]
      push_cast
      linarith
    have h2 : c * L + 3 ≤ ((c + 3 : ℕ) : ℝ) * L := by
      push_cast
      nlinarith
    simpa using le_trans h1 h2
  have hsq := hD N L hL hN_le
  have hgoal : (evalHCost (𝕜 := ℝ)) (N, x i) ≤
      (20 * D + 20) * Nat.ceil L := by
    unfold evalHCost
    have h1 : 20 * (Nat.log2 (N + 2) + 1) ^ 2 ≤ 20 * (D * Nat.ceil L) :=
      Nat.mul_le_mul_left 20 hsq
    have h2 : 20 ≤ 20 * Nat.ceil L := by
      simpa using Nat.mul_le_mul_left 20 hM1
    calc 20 * (Nat.log2 (N + 2) + 1) ^ 2 + 20
        ≤ 20 * (D * Nat.ceil L) + 20 * Nat.ceil L := Nat.add_le_add h1 h2
      _ = (20 * D + 20) * Nat.ceil L := by ring
  simpa only [L, N] using hgoal

/-- For input cutoff `B` polynomially bounded in `R`, the `H⁻¹`
evaluator uses `O(log R)` work and `O(log R)` comparisons. -/
-- Sketch: evalHinvCost = 20 (log2 (B+2) + 1) + 20 and B ≤ base^c (PolyIn), so log2 (B+2) ≤ c·L + 2 (`Nat.log2` vs `Real.logb`: `Nat.log2 n ≤ logb 2 n` for n ≥ 1, `Real.logb_pow`); C = 20(c+4).
theorem evalHinv_cost_poly (R : ι → ℝ) (B : ι → ℕ) (y : ι → 𝕜)
    (hB : PolyIn R (fun i => (B i : ℝ)))
    (hy : ∀ i, |y i| ≤ (B i : 𝕜)) :
    ∃ C : ℕ, ∀ i,
      (evalHinvCost (𝕜 := 𝕜)) (B i, y i) ≤
        C * Nat.ceil (Real.logb 2 (base R i)) := by
  rcases hB with ⟨c, hc⟩
  refine ⟨20 * (c + 3) + 20, fun i => ?_⟩
  let L := Real.logb 2 (base R i)
  have hL : 1 ≤ L := one_le_logb_base R i
  have hM1 : 1 ≤ Nat.ceil L := ceil_one_le _ hL
  have hbase2 : 2 ≤ base R i := two_le_base R i
  have hbasepos : 0 < base R i := lt_of_lt_of_le (by norm_num) hbase2
  have hpowpos : 0 < base R i ^ c := pow_pos hbasepos c
  have hbase1 : (1 : ℝ) ≤ base R i := by linarith
  have hpow1 : (1 : ℝ) ≤ base R i ^ c := one_le_pow₀ hbase1
  have hB2 : ((B i : ℝ) + 2) ≤ 4 * base R i ^ c := by
    have := hc i
    nlinarith
  have hlog_le : (Nat.log2 (B i + 2) : ℝ) ≤ 2 + (c : ℝ) * L := by
    have h := natLog2_add_two_le_logb (n := B i) (x := 4 * base R i ^ c)
      (by positivity) hB2
    have hcast : Real.logb 2 (4 * base R i ^ c) = 2 + (c : ℝ) * L := by
      rw [Real.logb_mul (by norm_num) (by positivity)]
      rw [Real.logb_pow]
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
        rw [Real.logb_self_eq_one (by norm_num)]
        ring
      rw [h4]
    rwa [hcast] at h
  have hcost : ((evalHinvCost (𝕜 := 𝕜)) (B i, y i) : ℝ) ≤
      ((20 * (c + 3) + 20 : ℕ) : ℝ) * Nat.ceil L := by
    unfold evalHinvCost
    push_cast
    have hLleM : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have hM1r : (1 : ℝ) ≤ (Nat.ceil L : ℝ) := by exact_mod_cast hM1
    have hlin : (Nat.log2 (B i + 2) : ℝ) + 1 ≤ ((c : ℝ) + 3) * Nat.ceil L := by
      have hL0 : 0 ≤ L := le_trans zero_le_one hL
      nlinarith
    nlinarith
  exact_mod_cast hcost

/-- Real-input form with `|y i| ≤ (base R i)^c`, matching the paper's
polynomial input range `[−R^c, R^c]`. -/
-- Sketch: Same as evalHinv_cost_poly with B = ⌈base^c⌉ ≤ base^c + 1 ≤ 2 base^c.
theorem evalHinv_cost_poly_inputs (R : ι → ℝ) (c : ℕ) (y : ι → ℝ)
    (hy : ∀ i, |y i| ≤ base R i ^ c) :
    ∃ C : ℕ, ∀ i,
      (evalHinvCost (𝕜 := ℝ))
          (Nat.ceil (base R i ^ c), y i) ≤
        C * Nat.ceil (Real.logb 2 (base R i)) := by
  have hB : PolyIn R (fun i => (Nat.ceil (base R i ^ c) : ℝ)) := by
    refine ⟨c + 1, fun i => ?_⟩
    have hbase2 : 2 ≤ base R i := two_le_base R i
    have hbasepos : 0 < base R i := lt_of_lt_of_le (by norm_num) hbase2
    have hpowpos : 0 < base R i ^ c := pow_pos hbasepos c
    have hbase1 : (1 : ℝ) ≤ base R i := by linarith
    have hpow1 : (1 : ℝ) ≤ base R i ^ c := one_le_pow₀ hbase1
    have hceil := Nat.ceil_lt_add_one (le_of_lt hpowpos)
    have hpow2 : base R i ^ c * 2 ≤ base R i ^ (c + 1) := by
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left hbase2 (le_of_lt hpowpos)
      nlinarith
    nlinarith
  have hy' : ∀ i, |y i| ≤ (Nat.ceil (base R i ^ c) : ℝ) := by
    intro i
    exact le_trans (hy i) (Nat.le_ceil (base R i ^ c))
  exact evalHinv_cost_poly R (fun i => Nat.ceil (base R i ^ c)) y hB hy'

end ScaleWork

/-! ## Agreement with the real `H` of module G1 (manager-added) -/

-- Sketch: For 0 ≤ x, choose j with 2^j ≤ x + 1 < 2^(j+1) (j ≤ N since x + 1 ≤ 2^N);
-- `evalH_formula` gives `hFormula j x = (x+1)/2^j + j - 1`, and G1's `H x` has the same
-- closed form on that piece (unfold `BlockFlow.H`, `Hpos`; show `level x = j` with
-- `Nat.floor_eq_iff` and `Real.logb` bounds, or reuse G1's piece lemmas if exported).
-- Negative x by `evalH_odd` and `BlockFlow.H_neg`.
private lemma H_eq_affine_real (j : ℕ) {t : ℝ}
    (hlo : (2 : ℝ) ^ j - 1 ≤ t) (hhi : t ≤ (2 : ℝ) ^ (j + 1) - 1) :
    BlockFlow.H t = (t + 1) / (2 : ℝ) ^ j + ((j : ℝ) - 1) := by
  let a := (2 : ℝ) ^ j - 1
  let b := (2 : ℝ) ^ (j + 1) - 1
  have hpowpos : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
  have hab : a < b := by
    dsimp [a, b]
    have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [h2]
    linarith
  have hHa : BlockFlow.H a = (j : ℝ) := by
    dsimp [a]
    exact BlockFlow.H_on_powers j
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt BlockFlow.H (((2 : ℝ) ^ j)⁻¹) x := by
    intro x hx
    dsimp [a, b] at hx
    exact BlockFlow.hasDerivAt_H j hx.1 hx.2
  have hcont : ContinuousOn BlockFlow.H (Set.Icc a b) :=
    BlockFlow.H_continuous.continuousOn
  by_cases hta : t = a
  · rw [hta, hHa]
    dsimp [a]
    have hne : (2 : ℝ) ^ j ≠ 0 := ne_of_gt hpowpos
    field_simp [hne]
    ring
  · have hlo' : a ≤ t := hlo
    have hat : a < t := lt_of_le_of_ne hlo' (Ne.symm hta)
    have hmtv := exists_hasDerivAt_eq_slope BlockFlow.H
      (fun _ : ℝ => (((2 : ℝ) ^ j)⁻¹)) (a := a) (b := t) hat
      (hcont.mono (Set.Icc_subset_Icc le_rfl hhi))
      (by
        intro x hx
        exact hderiv x ⟨hx.1, lt_of_lt_of_le hx.2 hhi⟩)
    obtain ⟨c, hc, hslope⟩ := hmtv
    have ht_ne : t - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hat)
    have hmul : BlockFlow.H t = BlockFlow.H a +
        (t - a) * (((2 : ℝ) ^ j)⁻¹) := by
      have h := hslope
      rw [eq_div_iff ht_ne] at h
      rw [mul_comm] at h
      linarith
    rw [hmul, hHa]
    have hne : (2 : ℝ) ^ j ≠ 0 := ne_of_gt hpowpos
    dsimp [a]
    field_simp [hne]
    ring

/-- Over `ℝ`, with a large enough cutoff, the evaluator computes G1's `H`. -/
-- Sketch: For 0 ≤ x, pick j = Nat.floor (logb 2 (x+1)) (so 2^j ≤ x+1 < 2^(j+1), j ≤ N because x+1 ≤ 2^N); `evalH_formula` gives `hFormula j x = (x+1)/2^j + j − 1` (twoPow ℝ j = 2^j). G1's `BlockFlow.H x` unfolds to `Hpos x` = the same expression (its `level x` equals j: unfold `level`; same floor). For x < 0 use `evalH_odd` and `BlockFlow.H_neg`.
theorem evalH_eq_H (N : ℕ) (x : ℝ) (hx : |x| + 1 ≤ twoPow ℝ N) :
    evalH N x = BlockFlow.H x := by
  have hkey : ∀ t : ℝ, 0 ≤ t → |t| + 1 ≤ twoPow ℝ N →
      evalH N t = BlockFlow.H t := by
    intro t ht0 htcut
    let k := hExponent N t
    have hspec := hExponent_spec N t
    dsimp only [k] at hspec
    obtain ⟨hkN, hklo, hkfalse⟩ := hspec
    have hkhi : |t| + 1 ≤ twoPow ℝ (k + 1) := by
      by_cases hlt : k < N
      · exact le_of_lt (lt_of_not_ge (hkfalse (k + 1) (Nat.lt_succ_self k) (by omega)))
      · have hkN' : k = N := le_antisymm hkN (Nat.le_of_not_gt hlt)
        rw [hkN']
        calc |t| + 1 ≤ twoPow ℝ N := htcut
          _ ≤ twoPow ℝ (N + 1) := twoPow_mono (Nat.le_succ N)
    have heval := evalH_formula N t k hkN hklo hkhi
    have htab : |t| = t := abs_of_nonneg ht0
    have hklo' : twoPow ℝ k ≤ t + 1 := by simpa [htab] using hklo
    have hkhi' : t + 1 ≤ twoPow ℝ (k + 1) := by simpa [htab] using hkhi
    have hlo2 : (2 : ℝ) ^ k - 1 ≤ t := by
      change (2 : ℝ) ^ k ≤ t + 1 at hklo'
      linarith
    have hhi2 : t ≤ (2 : ℝ) ^ (k + 1) - 1 := by
      change t + 1 ≤ (2 : ℝ) ^ (k + 1) at hkhi'
      linarith
    have hHform := H_eq_affine_real k hlo2 hhi2
    calc evalH N t = hFormula k t := heval
      _ = hPositive k t := by unfold hFormula; rw [if_pos ht0]
      _ = (t + 1) / (2 : ℝ) ^ k + ((k : ℝ) - 1) := rfl
      _ = BlockFlow.H t := by rw [hHform]
  by_cases hxnn : 0 ≤ x
  · exact hkey x hxnn hx
  · have hxneg : x < 0 := lt_of_not_ge hxnn
    have hpos : 0 ≤ -x := by linarith
    have hcut : |-x| + 1 ≤ twoPow ℝ N := by rwa [abs_neg]
    have hxpos := hkey (-x) hpos hcut
    have hodd : evalH N x = -evalH N (-x) := by
      have := evalH_odd N (-x)
      simpa using this
    have hHneg := BlockFlow.H_neg x
    rw [hodd, hxpos, hHneg]
    ring

-- Sketch: `evalH_evalHinv` gives `evalH B (evalHinv B y) = y`; by `evalH_eq_H` (cutoff
-- condition: |evalHinv B y| + 1 ≤ 2^B, since |H⁻¹ y| ≤ 2^(|y|+1) − 1 and |y| ≤ B)
-- this is `H (evalHinv B y) = y`, and `BlockFlow.Hinv_H` / injectivity of H
-- (`BlockFlow.H_strictMono.injective`) gives `evalHinv B y = BlockFlow.Hinv y`.
/-- Over `ℝ`, with `|y| ≤ B`, the evaluator computes G1's `H⁻¹`. -/
-- Sketch: `evalH_evalHinv` gives `evalH B (evalHinv B y) = y`. Need the cutoff condition `|evalHinv B y| + 1 ≤ 2^B` to rewrite with `evalH_eq_H` (|H⁻¹ y| ≤ 2^(⌊|y|⌋+1) − 1 ≤ 2^B − 1 when |y| ≤ B... if |y| = B exactly then ⌊|y|⌋ + 1 = B + 1: handle via `evalHinv_formula` closed form: |invFormula j y| + 1 = 2^j(|y| − j + 1) ≤ 2^j · 2... use j ≤ B and |y| − j ≤ 1 ⇒ ≤ 2^(j+1) ≤ 2^(B+1); if the condition fails at the top edge, prove `evalHinv B y = BlockFlow.Hinv y` directly from closed forms instead: both equal 2^j (|y| − j + 1) − 1 with j = ⌊|y|⌋ (or j = ⌊|y|⌋ − 1 at integer points: both formulas agree there since the pieces meet continuously). Then H injective (`BlockFlow.H_strictMono.injective`) or direct closed-form comparison.
theorem evalHinv_eq_Hinv (B : ℕ) (y : ℝ) (hy : |y| ≤ (B : ℝ)) :
    evalHinv B y = BlockFlow.Hinv y := by
  let k := invExponent B y
  have hspec := invExponent_spec B y
  dsimp only [k] at hspec
  obtain ⟨hkB, hklo, hkfalse⟩ := hspec
  change k ≤ B at hkB
  change (k : ℝ) ≤ |y| at hklo
  change ∀ r, k < r → r ≤ B → ¬ ((r : ℝ) ≤ |y|) at hkfalse
  have heval : evalHinv B y = invFormula k y := rfl
  have habs_formula : |invFormula k y| + 1 =
      twoPow ℝ k * (|y| - (k : ℝ) + 1) := by
    unfold invFormula
    by_cases hy0 : 0 ≤ y
    · rw [if_pos hy0]
      have hyabs : |y| = y := abs_of_nonneg hy0
      have hfactor_ge1 : 1 ≤ y - (k : ℝ) + 1 := by linarith [hklo, hyabs]
      have hpow1 : 1 ≤ twoPow ℝ k := twoPow_one_le k
      have hnonneg : 0 ≤ invPositive k y := by
        unfold invPositive
        nlinarith
      rw [abs_of_nonneg hnonneg]
      unfold invPositive
      rw [hyabs]
      ring
    · have hyneg : y < 0 := lt_of_not_ge hy0
      have hnegabs : |y| = -y := abs_of_neg hyneg
      rw [if_neg hy0]
      have hfactor_ge1 : 1 ≤ (-y) - (k : ℝ) + 1 := by linarith [hklo, hnegabs]
      have hpow1 : 1 ≤ twoPow ℝ k := twoPow_one_le k
      have hnonneg : 0 ≤ invPositive k (-y) := by
        unfold invPositive
        nlinarith
      rw [abs_neg, abs_of_nonneg hnonneg]
      unfold invPositive
      rw [hnegabs]
      ring
  have hcut : |evalHinv B y| + 1 ≤ twoPow ℝ B := by
    rw [heval, habs_formula]
    by_cases hkB_eq : k = B
    · have hy_eq : |y| = (k : ℝ) := by
        have hy' : |y| ≤ (k : ℝ) := by rwa [← hkB_eq] at hy
        exact le_antisymm hy' hklo
      rw [hy_eq, hkB_eq]
      ring_nf
      exact le_rfl
    · have hkBlt : k < B := lt_of_le_of_ne hkB hkB_eq
      have hnot := hkfalse (k + 1) (Nat.lt_succ_self k) (by omega)
      have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
      have hy_lt : |y| < (k : ℝ) + 1 := by
        have hnot' : ¬ ((k : ℝ) + 1 ≤ |y|) := by
          intro hle
          apply hnot
          rwa [hcast]
        linarith
      have hfactor_le : |y| - (k : ℝ) + 1 ≤ 2 := by linarith
      have hpowpos : 0 < twoPow ℝ k := twoPow_pos k
      have hprod : twoPow ℝ k * (|y| - (k : ℝ) + 1) ≤ twoPow ℝ k * 2 :=
        mul_le_mul_of_nonneg_left hfactor_le (le_of_lt hpowpos)
      have h2 : twoPow ℝ k * 2 = twoPow ℝ (k + 1) := by
        rw [twoPow_succ_eq]
        ring
      have hmono : twoPow ℝ (k + 1) ≤ twoPow ℝ B := twoPow_mono (by omega)
      linarith
  have hHval : BlockFlow.H (evalHinv B y) = y := by
    rw [← evalH_eq_H B (evalHinv B y) hcut]
    exact evalH_evalHinv B y hy
  have hinj := BlockFlow.H_strictMono.injective
  exact hinj (hHval.trans (BlockFlow.H_Hinv y).symm)

end BregCompute
end Gen
end BlockFlow
