import Engine.FixedGridError
import Engine.GridBracketRobust
import Engine.Library.CappedPower
import Engine.Library.RatioLength

/-! Finite arithmetic for an odd dyadic piecewise-affine function with
breakpoints at `2^j - 1` and values `j`. Its positive branch has slope
`2^(-j)`. The inverse has breakpoints at integers and slope `2^j`.
Power evaluation in both directions has an explicit finite cap. The
inverse cap is a caller-supplied bound on the required power. -/

namespace Engine.FixedGrid.Dyadic
open GridBracket

/-- Exact dyadic level of a nonnegative fixed-grid argument. -/
def level (S n : Nat) : Nat := Library.ratioLength (n + S) S

def forwardMagnitude (S n : Nat) : Nat :=
  let j := level S n
  (n + S) / Library.cappedPower j (n + S) + j * S - S

def inverseLevel (S n : Nat) : Nat := n / S

def inverseMagnitude (S cap n : Nat) : Nat :=
  let j := inverseLevel S n
  Library.cappedPower j cap * (n + S - j * S) - S

/-- A sign-preserving map on signed parts, including noncanonical input. -/
def signed (p : Parts) (n : Nat) : Parts :=
  if p.2 ≤ p.1 then (n,0) else (0,n)

def forward (S : Nat) (p : Parts) : Parts :=
  signed p (forwardMagnitude S (magnitude (normalize p)))

def inverse (S cap : Nat) (p : Parts) : Parts :=
  signed p (inverseMagnitude S cap (magnitude (normalize p)))

theorem signed_canonical (p : Parts) (n : Nat) : canonical (signed p n) := by
  unfold signed
  split <;> simp [canonical]

theorem forward_canonical (S : Nat) (p : Parts) : canonical (forward S p) :=
  signed_canonical _ _

theorem inverse_canonical (S cap : Nat) (p : Parts) : canonical (inverse S cap p) :=
  signed_canonical _ _

theorem point_normalized_magnitude (S : Nat) (p : Parts) :
    point S (magnitude (normalize p)) = |value S p| := by
  unfold point value
  rw [magnitude_eq_abs _ (normalize_canonical p), raw_normalize, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ S by positivity)]

theorem value_signed (S : Nat) (p : Parts) (n : Nat) :
    value S (signed p n) = if p.2 ≤ p.1 then point S n else -point S n := by
  unfold signed
  split <;> simp [point, value, raw, neg_div]

theorem level_bounds {S : Nat} (hS : 0 < S) (n : Nat) :
    S * 2 ^ level S n ≤ n + S ∧ n + S < S * 2 ^ (level S n + 1) := by
  have hq : 0 < (n+S)/S := Nat.div_pos (by omega) hS
  change S * 2 ^ Nat.log2 ((n+S)/S) ≤ n+S ∧
    n+S < S * 2 ^ (Nat.log2 ((n+S)/S)+1)
  constructor
  · exact (Nat.mul_le_mul_left S (Nat.log2_self_le (by omega))).trans (by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)
  · rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hS]
    exact Nat.lt_log2_self

theorem level_point_bounds {S : Nat} (hS : 0 < S) (n : Nat) :
    (2 : ℝ) ^ level S n ≤ point S n + 1 ∧
      point S n + 1 ≤ (2 : ℝ) ^ (level S n + 1) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := level_bounds hS n
  have hlo : (S : ℝ) * 2 ^ level S n ≤ (n : ℝ) + S := by exact_mod_cast h.1
  have hhi : (n : ℝ) + S < (S : ℝ) * 2 ^ (level S n + 1) := by exact_mod_cast h.2
  unfold point
  rw [show (n : ℝ) / S + 1 = (n + S) / S by field_simp]
  exact ⟨(le_div_iff₀ hs).2 (by simpa [mul_comm] using hlo),
    (div_le_iff₀ hs).2 (by simpa [mul_comm] using hhi.le)⟩

theorem forwardMagnitude_error {S : Nat} (hS : 0 < S) (n : Nat) :
    |point S (forwardMagnitude S n) -
      ((point S n + 1) / (2 : ℝ) ^ level S n + (level S n : ℝ) - 1)| < 1 / (S : ℝ) := by
  let j := level S n
  let q := (n+S) / (2^j : Nat)
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hp : 0 < (2 ^ j : Nat) := by positivity
  have hlow : S * 2^j ≤ n+S := (level_bounds hS n).1
  have hcap : 2^j ≤ n+S := by
    have h : 1 ≤ S := hS
    calc 2^j = 1 * 2^j := by simp
      _ ≤ S * 2^j := Nat.mul_le_mul_right _ h
      _ ≤ _ := hlow
  have hqs : S ≤ q := (Nat.le_div_iff_mul_le hp).2 hlow
  have hsum : S ≤ q + j*S := by omega
  have hraw := natDiv_error (n+S) (2^j) hp
  have hraw' := div_lt_div_of_pos_right hraw hs
  have herror : point S (forwardMagnitude S n) -
      ((point S n + 1) / (2 : ℝ) ^ j + (j : ℝ) - 1) =
      ((q : ℝ) - ((n+S : Nat) : ℝ) / ((2^j : Nat) : ℝ)) / S := by
    unfold forwardMagnitude
    change point S ((n+S) / Library.cappedPower j (n+S) + j*S - S) - _ = _
    rw [Library.cappedPower_of_le hcap]
    change ((↑(q + j*S - S) : ℝ) / S) - _ = _
    rw [Nat.cast_sub hsum]
    push_cast
    have hpR : (2 : ℝ) ^ j ≠ 0 := by positivity
    unfold point
    field_simp
    ring
  rw [herror, abs_div, abs_of_pos hs]
  exact hraw'

theorem inverseLevel_point_bounds {S : Nat} (hS : 0 < S) (n : Nat) :
    (inverseLevel S n : ℝ) ≤ point S n ∧
      point S n ≤ (inverseLevel S n : ℝ) + 1 := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo : n / S * S ≤ n := Nat.div_mul_le_self _ _
  have hhi : n < (n / S + 1) * S := (Nat.div_lt_iff_lt_mul hS).1 (Nat.lt_succ_self _)
  unfold inverseLevel point
  exact ⟨(le_div_iff₀ hs).2 (by exact_mod_cast hlo),
    (div_le_iff₀ hs).2 (by exact_mod_cast hhi.le)⟩

/-- The inverse needs no quotient rounding at all: on each branch its
slope is an integer. The public cap must contain the actual power. -/
theorem inverseMagnitude_exact {S cap : Nat} (hS : 0 < S) (n : Nat)
    (hcap : 2 ^ inverseLevel S n ≤ cap) :
    point S (inverseMagnitude S cap n) =
      (2 : ℝ) ^ inverseLevel S n * (point S n + 1 - (inverseLevel S n : ℝ)) - 1 := by
  let j := inverseLevel S n
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hlo : j*S ≤ n := Nat.div_mul_le_self _ _
  have hj : j*S ≤ n+S := by omega
  have hp : 1 ≤ (2^j : Nat) := by exact Nat.one_le_pow j 2 (by decide)
  have hm : S ≤ (2^j : Nat) * (n+S-j*S) := by
    calc S ≤ n+S-j*S := by omega
      _ = 1*(n+S-j*S) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  unfold inverseMagnitude
  change point S (Library.cappedPower j cap * (n+S-j*S) - S) = _
  rw [Library.cappedPower_of_le hcap]
  unfold point
  rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_sub hj]
  push_cast
  field_simp
  ring

end Engine.FixedGrid.Dyadic
