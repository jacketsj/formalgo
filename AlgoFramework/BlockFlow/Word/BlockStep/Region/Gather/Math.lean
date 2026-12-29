import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Region.Kernels
import Engine.RationalReductionWord

/-! Integer formulas for the gathered rates, predicted prices and right sides.

Every rational of `gather` is kept over a fixed denominator: `m = max n 1` for
grid values and predicted prices, `m ^ 2` for the column sums and the rate. -/

namespace BlockFlow.Word.BlockStep.Region.Gather

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open BlockFlow.Ipm.Nonlinear.Words.Runtime

/-- The rational numerator of a pair of signed parts. -/
def rq (p : Parts) : ℚ := (p.1 : ℚ) - p.2

theorem rq_add (p q : Parts) : rq (FixedGrid.add p q) = rq p + rq q := by
  have h := raw_add p q
  unfold raw at h
  unfold rq
  exact_mod_cast h

theorem rq_sub (p q : Parts) : rq (FixedGrid.sub p q) = rq p - rq q := by
  have h := raw_sub p q
  unfold raw at h
  unfold rq
  exact_mod_cast h

theorem rq_rawMul (p q : Parts) : rq (rawMul p q) = rq p * rq q := by
  have h := raw_rawMul p q
  unfold raw at h
  unfold rq
  exact_mod_cast h

theorem rq_scale (s : ℕ) (p : Parts) : rq (scale s p) = (s : ℚ) * rq p := by
  simp only [rq, scale, Nat.cast_mul]
  ring

theorem le_rq (p q : Parts) : p.1 + q.2 ≤ p.2 + q.1 ↔ rq p ≤ rq q := by
  have : p.1 + q.2 ≤ p.2 + q.1 ↔ (p.1 : ℚ) + q.2 ≤ (p.2 : ℚ) + q.1 := by exact_mod_cast Iff.rfl
  rw [this]
  unfold rq
  constructor <;> intro h <;> linarith

/-- The absolute value of the numerator. -/
def absP (p : Parts) : ℕ := (p.1 - p.2) + (p.2 - p.1)

/-- Attach the sign of `v` to a natural number. -/
def sgn (v : Parts) (c : ℕ) : Parts :=
  (if v.2 ≤ v.1 then c else 0, if v.2 ≤ v.1 then 0 else c)

theorem rq_nonneg_iff (v : Parts) : 0 ≤ rq v ↔ v.2 ≤ v.1 := by
  unfold rq
  rw [sub_nonneg, Nat.cast_le]

theorem rq_abs (v : Parts) : |rq v| = (absP v : ℚ) := by
  unfold rq absP
  rcases le_total v.2 v.1 with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast h)), neg_sub]

theorem rq_sgn (v : Parts) (c : ℕ) : rq (sgn v c) = if 0 ≤ rq v then (c : ℚ) else 0 - c := by
  unfold sgn
  simp only [rq_nonneg_iff]
  by_cases h : v.2 ≤ v.1 <;> simp [h, rq]

/-- `Nat.clog 2` through the binary logarithm. -/
def clogW (k : ℕ) : ℕ := if k ≤ 1 then 0 else Nat.log2 (k - 1) + 1

theorem clogW_eq (k : ℕ) : clogW k = Nat.clog 2 k := by
  unfold clogW
  split
  · rename_i h
    rw [Nat.clog_of_right_le_one h]
  · rename_i h
    rw [Nat.log2_eq_log_two]
    have h0 : k - 1 ≠ 0 := by omega
    have h1 := Nat.pow_log_le_self 2 h0
    have h2 := Nat.lt_pow_succ_log_self one_lt_two (k - 1)
    rw [Nat.succ_eq_add_one] at h2
    apply le_antisymm
    · exact (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
    · exact (Nat.clog_le_iff_le_pow one_lt_two).2 (by omega)

theorem natCeil_div (a b : ℕ) (hb : 0 < b) : ⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b := by
  refine eq_of_forall_ge_iff fun n => ?_
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [Nat.ceil_le, div_le_iff₀ hb']
  have : (a : ℚ) ≤ n * b ↔ a ≤ n * b := by exact_mod_cast Iff.rfl
  rw [this, Nat.div_le_iff_le_mul_add_pred hb, Nat.mul_comm]
  omega

theorem floor_int_div (a b : ℕ) : ⌊(a : ℚ) / b⌋ = ((a / b : ℕ) : ℤ) := by
  rw [← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]

theorem floor_neg_div (a b : ℕ) (hb : 0 < b) :
    ⌊(0 : ℚ) - (a : ℚ) / b⌋ = -(((a + b - 1) / b : ℕ) : ℤ) := by
  rw [zero_sub, Int.floor_neg, ← Int.natCast_ceil_eq_ceil (by positivity), natCeil_div a b hb]

/-! ## The regularizer -/

/-- `⌈|x| + 1⌉` for `x = v / m`. -/
def hK (m : ℕ) (v : Parts) : ℕ := (absP v + 2 * m - 1) / m

def hE (m : ℕ) (v : Parts) : ℕ := clogW (hK m v) - 1

/-- The unsigned numerator of `H` over `m * D`. -/
def hNum (f m : ℕ) (v : Parts) (e D : ℕ) : ℕ :=
  if clogW (clogW (hK m v)) ≤ f then absP v + m + e * (m * D) - m * D else 0

/-- `H` at `v / m` as a signed numerator and a denominator. -/
def hq (f m : ℕ) (v : Parts) : Parts × ℕ :=
  (sgn v (hNum f m v (hE m v) (2 ^ hE m v)), m * 2 ^ hE m v)

theorem hPos_eq (f m a : ℕ) (hm : 0 < m) (v : Parts) (ha : absP v = a) :
    hPos f ((a : ℚ) / m) =
      (hNum f m v (hE m v) (2 ^ hE m v) : ℚ) / ((m * 2 ^ hE m v : ℕ) : ℚ) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hceil : ⌈(a : ℚ) / m + 1⌉₊ = hK m v := by
    rw [show (a : ℚ) / m + 1 = ((a + m : ℕ) : ℚ) / m by push_cast; field_simp,
      natCeil_div _ _ hm]
    unfold hK
    rw [ha]
    congr 1
    omega
  unfold hPos hNum
  simp only [hceil, ← clogW_eq]
  rw [show clogW (hK m v) - 1 = hE m v from rfl, ha]
  set e := hE m v with he
  split
  · have hle : m * 2 ^ e ≤ a + m + e * (m * 2 ^ e) := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · simp [h0]
      · have := Nat.le_mul_of_pos_left (m * 2 ^ e) h0
        omega
    rw [Nat.cast_sub hle]
    push_cast
    field_simp
  · simp

theorem qH_eq (f m : ℕ) (hm : 0 < m) (v : Parts) :
    qH f (rq v / m) = rq (hq f m v).1 / ((hq f m v).2 : ℚ) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have habs : |rq v / (m : ℚ)| = (absP v : ℚ) / m := by
    rw [abs_div, rq_abs, abs_of_pos hm']
  have hsgn : (0 ≤ rq v / (m : ℚ)) ↔ 0 ≤ rq v := by
    constructor
    · intro h
      have := mul_nonneg h hm'.le
      rwa [div_mul_cancel₀ _ hm'.ne'] at this
    · intro h
      exact div_nonneg h hm'.le
  rw [qH_closed, hClosed, habs, hPos_eq f m _ hm v rfl]
  simp only [hq, hsgn, rq_sgn]
  split
  · rfl
  · ring

/-! ## The predicted price -/

/-- The unsigned numerator of `Hinv` over `Y`, at `b / Y`. -/
def invNum (f b Y e E : ℕ) : ℕ :=
  if clogW ((b + Y - 1) / Y) ≤ f then E * (b + Y - e * Y) - Y else 0

def invE (b Y : ℕ) : ℕ := (b + Y - 1) / Y - 1

theorem invPos_eq (f b Y : ℕ) (hY : 0 < Y) :
    invPos f ((b : ℚ) / Y) = (invNum f b Y (invE b Y) (2 ^ invE b Y) : ℚ) / Y := by
  have hY' : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  unfold invPos invNum
  simp only [natCeil_div b Y hY, ← clogW_eq]
  set k := (b + Y - 1) / Y with hk
  rw [show k - 1 = invE b Y from rfl]
  set e := invE b Y with he
  have hek : e = k - 1 := rfl
  split
  · have h1 : e * Y ≤ b := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · simp [h0]
      · have hq : k * Y ≤ b + Y - 1 := Nat.div_mul_le_self _ _
        have : k = e + 1 := by omega
        rw [this, Nat.add_mul, one_mul] at hq
        omega
    have h2 : Y ≤ 2 ^ e * (b + Y - e * Y) :=
      (show Y ≤ b + Y - e * Y by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    rw [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub (show e * Y ≤ b + Y by omega)]
    push_cast
    field_simp
  · simp

/-- Minimum of two signed numerators, componentwise for the region compiler. -/
def minP (a b : Parts) : Parts :=
  (if a.1 + b.2 ≤ a.2 + b.1 then a.1 else b.1,
   if a.1 + b.2 ≤ a.2 + b.1 then a.2 else b.2)

/-- Maximum of two signed numerators, componentwise for the region compiler. -/
def maxP (a b : Parts) : Parts :=
  (if a.1 + b.2 ≤ a.2 + b.1 then b.1 else a.1,
   if a.1 + b.2 ≤ a.2 + b.1 then b.2 else a.2)

theorem rq_minP (a b : Parts) : rq (minP a b) = min (rq a) (rq b) := by
  unfold minP
  by_cases h : a.1 + b.2 ≤ a.2 + b.1
  · simp only [h, if_true]
    exact (min_eq_left ((le_rq a b).1 h)).symm
  · simp only [h, if_false]
    have h' : rq b ≤ rq a := le_of_not_ge (fun hle => h ((le_rq a b).2 hle))
    exact (min_eq_right h').symm

theorem rq_maxP (a b : Parts) : rq (maxP a b) = max (rq a) (rq b) := by
  unfold maxP
  by_cases h : a.1 + b.2 ≤ a.2 + b.1
  · simp only [h, if_true]
    exact (max_eq_right ((le_rq a b).1 h)).symm
  · simp only [h, if_false]
    have h' : rq b ≤ rq a := le_of_not_ge (fun hle => h ((le_rq a b).2 hle))
    exact (max_eq_left h').symm

/-- Clamp the signed `y` to `[lo, hi]`. -/
def clampP (lo hi y : Parts) : Parts := maxP lo (minP hi y)

theorem rq_clampP (lo hi y : Parts) :
    rq (clampP lo hi y) = max (rq lo) (min (rq hi) (rq y)) := by
  unfold clampP
  rw [rq_maxP, rq_minP]

/-- The numbers one prediction reads, already zeroed when the grid is `0`. -/
structure PredIn where
  G : Parts
  V : Parts
  Dt : Parts
  W : ℕ

/-- `200 * (1 + |v| + |g| + weight)` over `m ^ 2`, without the factor `200`. -/
def predB (m : ℕ) (p : PredIn) : ℕ := m * m + (absP p.V + absP p.G) * m + p.W

/-- The clamped argument of `Hinv` over `200 * B * mD`. -/
def predY (m B : ℕ) (U G Dt : Parts) (H : Parts) (mD D : ℕ) : Parts :=
  let inner := FixedGrid.add (FixedGrid.add (scale mD G) (scale D Dt)) (rawMul U H)
  let Yn := FixedGrid.sub (scale (200 * B) H) (scale m inner)
  clampP (FixedGrid.sub (scale (200 * B) H) (200 * B * mD, 0))
    (FixedGrid.add (scale (200 * B) H) (200 * B * mD, 0)) Yn

/-- The grid numerator of `⌊n x⌋`, for `x` with the sign of `Y` and `|x| = I / Yd`. -/
def floorP (n I Yd : ℕ) (Y : Parts) : Parts :=
  (if Y.2 ≤ Y.1 then n * I / Yd else 0,
   if Y.2 ≤ Y.1 then 0 else (n * I + Yd - 1) / Yd)

def predY' (f m : ℕ) (U : Parts) (p : PredIn) : Parts :=
  predY m (predB m p) U p.G p.Dt (hq f m p.V).1 (hq f m p.V).2 (2 ^ hE m p.V)

def predYd (f m : ℕ) (p : PredIn) : ℕ := 200 * predB m p * (hq f m p.V).2

/-- The predicted price over `m`. -/
def predP (f n m : ℕ) (U : Parts) (p : PredIn) : Parts :=
  let Y := predY' f m U p
  let Yd := predYd f m p
  let b := absP Y
  floorP n (invNum f b Yd (invE b Yd) (2 ^ invE b Yd)) Yd Y

theorem predB_pos {m : ℕ} (hm : 0 < m) (p : PredIn) : 0 < predB m p := by
  unfold predB
  have := Nat.mul_pos hm hm
  omega

theorem predYd_pos {f m : ℕ} (hm : 0 < m) (p : PredIn) : 0 < predYd f m p := by
  unfold predYd
  have h1 := predB_pos hm p
  have h2 : 0 < (hq f m p.V).2 := Nat.mul_pos hm (Nat.pow_pos (by decide))
  positivity

theorem gridQ_floorP (f n : ℕ) (Y : Parts) (Yd : ℕ) (hY : 0 < Yd) (hn : n = 0 ∨ 0 < n)
    (m : ℕ) (hm : m = max n 1) :
    gridQ n (qHinv f (rq Y / Yd)) =
      rq (floorP n (invNum f (absP Y) Yd (invE (absP Y) Yd) (2 ^ invE (absP Y) Yd)) Yd Y) /
        m := by
  have hY' : (0 : ℚ) < Yd := by exact_mod_cast hY
  have habs : |rq Y / (Yd : ℚ)| = (absP Y : ℚ) / Yd := by
    rw [abs_div, rq_abs, abs_of_pos hY']
  have hsgn : (0 ≤ rq Y / (Yd : ℚ)) ↔ Y.2 ≤ Y.1 := by
    rw [← rq_nonneg_iff]
    constructor
    · intro h
      have := mul_nonneg h hY'.le
      rwa [div_mul_cancel₀ _ hY'.ne'] at this
    · intro h
      exact div_nonneg h hY'.le
  rw [qHinv_closed, invClosed, habs, invPos_eq f _ _ hY]
  simp only [hsgn]
  generalize invNum f (absP Y) Yd (invE (absP Y) Yd) (2 ^ invE (absP Y) Yd) = I
  rcases hn with rfl | hn
  · have h0 : (Yd - 1) / Yd = 0 := Nat.div_eq_of_lt (by omega)
    by_cases hY' : Y.2 ≤ Y.1 <;> simp [gridQ, floorP, rq, h0, hY']
  · have hm' : m = n := by omega
    unfold gridQ floorP
    rw [hm']
    congr 1
    by_cases hle : Y.2 ≤ Y.1
    · simp only [hle, if_true]
      have : (n : ℚ) * ((I : ℚ) / Yd) = ((n * I : ℕ) : ℚ) / Yd := by push_cast; ring
      rw [this, floor_int_div]
      simp only [rq, Nat.cast_zero, sub_zero, Int.cast_natCast]
    · simp only [hle, if_false]
      have : (n : ℚ) * (0 - (I : ℚ) / Yd) = 0 - ((n * I : ℕ) : ℚ) / Yd := by push_cast; ring
      rw [this, floor_neg_div _ _ hY]
      simp only [rq, Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_natCast]

/-! ## Size of the powers -/

theorem le_two_pow_clogW (k : ℕ) : k ≤ 2 ^ clogW k := by
  rw [clogW_eq]
  exact Nat.le_pow_clog one_lt_two k

theorem two_pow_hE (m : ℕ) (v : Parts) : 2 ^ hE m v ≤ hK m v + 1 := by
  unfold hE clogW
  split
  · simp
  · rename_i h
    rw [Nat.add_sub_cancel, Nat.log2_eq_log_two]
    have := Nat.pow_log_le_self 2 (show hK m v - 1 ≠ 0 by omega)
    omega

theorem hK_le (m : ℕ) (v : Parts) : hK m v ≤ 2 * 2 ^ hE m v := by
  refine (le_two_pow_clogW _).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold hE; omega)

theorem absP_le_hK {m : ℕ} (hm : 0 < m) (v : Parts) : absP v + m ≤ hK m v * m := by
  have h := Nat.lt_div_mul_add (a := absP v + 2 * m - 1) hm
  change absP v + 2 * m - 1 < hK m v * m + m at h
  omega

theorem hNum_le {m : ℕ} (hm : 0 < m) (f : ℕ) (v : Parts) :
    hNum f m v (hE m v) (2 ^ hE m v) ≤ (hE m v + 1) * (m * 2 ^ hE m v) := by
  unfold hNum
  split
  · have h1 := absP_le_hK hm v
    have h2 := Nat.mul_le_mul_right m (hK_le m v)
    have h3 : 2 * 2 ^ hE m v * m = 2 * (m * 2 ^ hE m v) := by ring
    rw [Nat.add_mul, one_mul]
    omega
  · exact Nat.zero_le _

theorem absP_clampP (B H mD : ℕ) (h y : Parts) (hh : absP h ≤ H) :
    absP (clampP (FixedGrid.sub (scale B h) (B * mD, 0))
      (FixedGrid.add (scale B h) (B * mD, 0)) y) ≤ B * (H + mD) := by
  have hq : |rq h| ≤ (H : ℚ) := by
    rw [rq_abs]
    exact_mod_cast hh
  have hb : rq (B * mD, 0) = (B : ℚ) * mD := by simp [rq]
  have h0 : (0 : ℚ) ≤ (B : ℚ) * mD := by positivity
  have h1 : (B : ℚ) * rq h ≤ B * H := mul_le_mul_of_nonneg_left (abs_le.1 hq).2 (by positivity)
  have h2 : -((B : ℚ) * H) ≤ B * rq h := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.1 hq).1 (by positivity)
  have key : ∀ lo hi y : ℚ, -((B : ℚ) * (H + mD)) ≤ lo → lo ≤ (B : ℚ) * (H + mD) →
      hi ≤ (B : ℚ) * (H + mD) → |max lo (min hi y)| ≤ (B : ℚ) * (H + mD) := by
    intro lo hi y a b c
    exact abs_le.2 ⟨a.trans (le_max_left _ _), max_le b ((min_le_left _ _).trans c)⟩
  have hfin : |rq (clampP (FixedGrid.sub (scale B h) (B * mD, 0))
      (FixedGrid.add (scale B h) (B * mD, 0)) y)| ≤ (B : ℚ) * (H + mD) := by
    rw [rq_clampP, rq_add, rq_sub, rq_scale, hb]
    refine key _ _ _ ?_ ?_ ?_ <;> rw [mul_add] <;> linarith
  rw [rq_abs] at hfin
  exact_mod_cast hfin

theorem invLoop_le {f m : ℕ} (hm : 0 < m) (U : Parts) (p : PredIn) :
    (absP (predY' f m U p) + predYd f m p - 1) / predYd f m p ≤ hE m p.V + 3 := by
  have hY := predYd_pos (f := f) hm p
  have hc := absP_clampP (200 * predB m p) ((hE m p.V + 1) * (m * 2 ^ hE m p.V))
    (m * 2 ^ hE m p.V) (hq f m p.V).1
    (FixedGrid.sub (scale (200 * predB m p) (hq f m p.V).1) (scale m
      (FixedGrid.add (FixedGrid.add (scale (hq f m p.V).2 p.G)
        (scale (2 ^ hE m p.V) p.Dt)) (rawMul U (hq f m p.V).1))))
    (by
      have : absP (hq f m p.V).1 = hNum f m p.V (hE m p.V) (2 ^ hE m p.V) := by
        unfold hq sgn
        by_cases hle : p.V.2 ≤ p.V.1 <;> simp [hle, absP]
      rw [this]
      exact hNum_le hm f p.V)
  have hb : absP (predY' f m U p) ≤ (hE m p.V + 2) * predYd f m p := by
    refine hc.trans (le_of_eq ?_)
    unfold predYd hq
    ring
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hY).2 ?_)
  have h4 : (hE m p.V + 3).succ * predYd f m p =
      (hE m p.V + 2) * predYd f m p + predYd f m p + predYd f m p := by
    rw [Nat.succ_eq_add_one]
    ring
  omega

theorem two_pow_invE (f m : ℕ) (U : Parts) (p : PredIn) :
    2 ^ invE (absP (predY' f m U p)) (predYd f m p) ≤ 8 * 2 ^ hE m p.V := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · have h1 : predYd f m p = 0 := by simp [predYd, hq, h0]
    have h2 : 0 < 2 ^ hE m p.V := Nat.pow_pos (by decide)
    rw [h1]
    simp only [invE, Nat.div_zero, Nat.zero_sub, pow_zero]
    omega
  have h := invLoop_le (f := f) hm U p
  have : invE (absP (predY' f m U p)) (predYd f m p) ≤ 3 + hE m p.V := by
    unfold invE
    omega
  refine (Nat.pow_le_pow_right (by decide) this).trans (le_of_eq ?_)
  rw [pow_add]
  rfl

/-! ## Grid values -/

/-- Zero the parts when the grid is `0`, so that `p / n = nz n p / max n 1`. -/
def nz (n : ℕ) (p : Parts) : Parts :=
  (if n = 0 then 0 else p.1, if n = 0 then 0 else p.2)

def nzn (n a : ℕ) : ℕ := if n = 0 then 0 else a

theorem gridVal_eq (n : ℕ) (p : Parts) : gridVal n p = rq (nz n p) / (max n 1 : ℕ) := by
  unfold gridVal nz rq
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · simp only [h.ne', if_false, show max n 1 = n by omega]

theorem div_grid (n a : ℕ) : (a : ℚ) / n = (nzn n a : ℚ) / (max n 1 : ℕ) := by
  unfold nzn
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · rw [if_neg h.ne', show max n 1 = n by omega]

theorem div_grid_sq (n : ℕ) (p : Parts) :
    ((p.1 : ℚ) - p.2) / (n : ℚ) ^ 2 = rq (nz n p) / ((max n 1 : ℕ) : ℚ) ^ 2 := by
  unfold nz rq
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · simp only [h.ne', if_false, show max n 1 = n by omega]

theorem nat_div_sq (n a : ℕ) :
    (a : ℚ) / (n : ℚ) ^ 2 = (nzn n a : ℚ) / ((max n 1 : ℕ) : ℚ) ^ 2 := by
  unfold nzn
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · rw [if_neg h.ne', show max n 1 = n by omega]

/-- The words one prediction reads. -/
def predIn (n : ℕ) (pt : PriceTable) (z : Mutable) (j : ℕ) : PredIn :=
  ⟨nz n (Storage.read pt.2.2 j).1, nz n (Storage.read z.1.2.1 j).1,
    nz n (Storage.read z.1.2.1 j).2.1, nzn n (Storage.read z.1.2.1 j).2.2⟩

theorem predictQ_eq (f n : ℕ) (pt : PriceTable) (z : Mutable) (j : ℕ) :
    predictQ f n pt z j =
      rq (predP f n (max n 1) (nz n pt.2.1) (predIn n pt z j)) / (max n 1 : ℕ) := by
  have hm : 0 < max n 1 := by omega
  set m := max n 1 with hmdef
  set p := predIn n pt z j with hp
  set U := nz n pt.2.1 with hU
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hv : gridVal n (Storage.read z.1.2.1 j).1 = rq p.V / m := gridVal_eq _ _
  have hg : gridVal n (Storage.read pt.2.2 j).1 = rq p.G / m := gridVal_eq _ _
  have hu : gridVal n pt.2.1 = rq U / m := gridVal_eq _ _
  have hd : (((Storage.read z.1.2.1 j).2.1.1 : ℚ) - (Storage.read z.1.2.1 j).2.1.2) /
      (n : ℚ) ^ 2 = rq p.Dt / (m : ℚ) ^ 2 := div_grid_sq _ _
  have hw : ((Storage.read z.1.2.1 j).2.2 : ℚ) / (n : ℚ) ^ 2 = (p.W : ℚ) / (m : ℚ) ^ 2 :=
    nat_div_sq _ _
  have hY : 0 < predYd f m p := predYd_pos hm p
  unfold predictQ predP
  simp only [hv, hg, hu, hd, hw, qH_eq f m hm]
  rw [← gridQ_floorP f n _ _ hY (Nat.eq_zero_or_pos n) m hmdef]
  congr 2
  unfold predY' predY predYd
  rw [rq_clampP]
  have hD : (0 : ℚ) < (2 ^ hE m p.V : ℕ) := by positivity
  have hmD : ((hq f m p.V).2 : ℚ) = m * ((2 ^ hE m p.V : ℕ) : ℚ) := by
    simp only [hq, Nat.cast_mul]
  have hB : (0 : ℚ) < (predB m p : ℚ) := by exact_mod_cast predB_pos hm p
  have hBq : (predB m p : ℚ) = m * m + (|rq p.V| + |rq p.G|) * m + p.W := by
    rw [rq_abs, rq_abs]
    unfold predB
    push_cast
    ring
  have hconst : ((hq f m p.V).2, (0 : ℕ)) = ((hq f m p.V).2, 0) := rfl
  have hc : rq (200 * predB m p * (hq f m p.V).2, 0) =
      200 * (predB m p : ℚ) * (hq f m p.V).2 := by simp [rq]
  simp only [rq_add, rq_sub, rq_scale, rq_rawMul, hc]
  push_cast [hmD]
  have hden : 200 * (1 + |rq p.V / (m : ℚ)| + |rq p.G / (m : ℚ)| + (p.W : ℚ) / (m : ℚ) ^ 2) =
      200 * (predB m p : ℚ) / (m : ℚ) ^ 2 := by
    have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
    rw [abs_div, abs_div, abs_of_pos hm0, hBq]
    field_simp
    ring
  rw [hden]
  generalize rq (hq f m p.V).1 = h
  have hD' : ((2 : ℚ) ^ hE m p.V) ≠ 0 := by positivity
  rw [← max_div_div_right (by positivity), ← min_div_div_right (by positivity)]
  push_cast
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · field_simp

/-! ## Member right side and block rate -/

/-- The unreduced right side of one member. -/
def rhsRatio (f m Rn : ℕ) (U x S : Parts) : Ratio :=
  let H := hq f m x
  (FixedGrid.add (scale Rn H.1)
    (scale m (FixedGrid.sub (scale (2 ^ hE m x) S) (rawMul U H.1))), H.2 * Rn)

theorem decode_rhsRatio (f m Rn : ℕ) (hm : 0 < m) (hR : 0 < Rn) (U x S : Parts) :
    decode (rhsRatio f m Rn U x S) =
      qH f (rq x / m) +
        (rq S / (m : ℚ) ^ 2 - rq U / m * qH f (rq x / m)) / ((Rn : ℚ) / (m : ℚ) ^ 2) := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hRq : (Rn : ℚ) ≠ 0 := by exact_mod_cast hR.ne'
  have hD : ((2 : ℚ) ^ hE m x) ≠ 0 := by positivity
  have hmD : ((hq f m x).2 : ℚ) = m * (2 : ℚ) ^ hE m x := by
    simp only [hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hd : ∀ t : Ratio, decode t = rq t.1 / (t.2 : ℚ) := by
    intro t
    rw [Engine.RationalWords.decode_eq]
    simp [MachineKit.Signed.domain_decode, rq]
  rw [hd, qH_eq f m hm]
  unfold rhsRatio
  simp only [rq_add, rq_sub, rq_scale, rq_rawMul, Nat.cast_mul, hmD, Nat.cast_pow,
    Nat.cast_ofNat]
  generalize rq (hq f m x).1 = h
  field_simp

end BlockFlow.Word.BlockStep.Region.Gather
