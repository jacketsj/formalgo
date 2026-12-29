import BlockFlow.Word.BlockStep
import BlockFlow.Word.Refine
import BlockFlow.Word.Params.Primitives
import BlockFlow.Word.Params.Steps
import Engine.NatFraction

/-!
# WP4e: the compiled per-call parameters (interface)

WP4d's setup builder takes as input words the per-call scalars `h`, `alpha`, `R`, `omega`,
`rho`, `mu` and the head scalars (rate cap, stop, fuel, threshold, draws, bits, `2 ^ bits`,
price ceiling). This file computes all of them from the public scale words, the cut count and
the refinement countdown, by exact unreduced arithmetic on pairs of naturals.

* **Everything is rational.** The only roots are `sqrtUpper`, a power of two (or twice the
  inverse of one). The only logarithms are `Nat.clog 2`. `refinementU` is a natural number.
  This needs `d.L` and `d.ε` rational and the quality natural (`Reads`).
* **Scales are input words (D79, Rule 6).** The dyadic scale `B = 2 ^ scaleBits d.R` and the
  response-grid floor scale `floorScale = 2 ^ floor` are supplied as input words so every output
  word is polynomial in the input words. The caller supplies `left` directly and `gammaDen`
  computes `min (max 1 (B ^ 169)) (2 ^ (169 * clog 2 B - left))`.
* **The response grid `n` is an output.** The rate cap, stop and threshold depend on it, and
  it must be at least twice both `floorScale` and the common denominator of the call, which is
  itself one of these parameters.
* **Countdown.** At a call the trimmed budget is `5 * gamma left = 45 m / 2 ^ (169 ell - left)`
  (`Controller.TrimReady`).
* **Quality and overlap** are input words. In the driver they are
  `qualityBound` and `levelCountBound` of `cutSize R`, computed once at startup
  (`Impl/Settings/ParameterPlan.qualityPlan_value`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace BlockFlow.Word.Params

open Engine Engine.FixedGrid Engine.SignedRatio
open Engine.RationalWords (decode)
open Formalgo MachineKit.Control MachineKit.Portable
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Gen
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver
open BlockFlow.Word.Params.Primitives BlockFlow.Word.Params.Steps

/-! ## Words -/

/-- `(B, m, J, K)` with `B = 2 ^ scaleBits R`; `(cuts, left)`; `(quality, overlap, k)`;
the curvature constant `L` and the accuracy `eps` as fractions; the grid floor scale
`floorScale` (representing `2 ^ floor`). -/
abbrev Input := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ

namespace Input
variable (x : Input)

def B : ℕ := x.1.1
def m : ℕ := x.1.2.1
def J : ℕ := x.1.2.2.1
def K : ℕ := x.1.2.2.2
def cuts : ℕ := x.2.1.1
def left : ℕ := x.2.1.2
def quality : ℕ := x.2.2.1.1
def overlap : ℕ := x.2.2.1.2.1
def k : ℕ := x.2.2.1.2.2
def L : ℕ × ℕ := x.2.2.2.1
def eps : ℕ × ℕ := x.2.2.2.2.1
def floorScale : ℕ := x.2.2.2.2.2

/-- The scale bit-length `clog 2 B` (equals `scaleBits d.R` when `B = 2 ^ scaleBits d.R`). -/
def ell : ℕ := Nat.clog 2 x.B

/-- The measure of the input: the bit length of all input words (`O(ell + floor + log rest)`). -/
def size : ℕ :=
  Nat.size (x.B + x.floorScale + x.m + x.J + x.K + x.cuts + x.left + x.quality + x.overlap +
    x.k + x.L.1 + x.L.2 + x.eps.1 + x.eps.2) + 1

end Input

/-- `(rate cap, stop, fuel, threshold, draws, bits, 2 ^ bits, price ceiling)`, as in
`Setup.HeadScalars` of WP4d. -/
abbrev HeadScalars := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The response grid `n`; the head scalars; `(h, alpha)` and `(R, omega, rho)` as the
ratios of `CtxScalars`; `mu`; `h` and `alpha` as the fractions of the readout. -/
abbrev Output := ℕ × HeadScalars × (Ratio × Ratio) × (Ratio × Ratio × Ratio) × (ℕ × ℕ) ×
  ((ℕ × ℕ) × (ℕ × ℕ))

namespace Output
variable (y : Output)

def n : ℕ := y.1
def head : HeadScalars := y.2.1
def h : Ratio := y.2.2.1.1
def alpha : Ratio := y.2.2.1.2
def radius : Ratio := y.2.2.2.1.1
def omega : Ratio := y.2.2.2.1.2.1
def rho : Ratio := y.2.2.2.1.2.2
def mu : ℕ × ℕ := y.2.2.2.2.1
def stepH : ℕ × ℕ := y.2.2.2.2.2.1
def stepAlpha : ℕ × ℕ := y.2.2.2.2.2.2

end Output

/-! ## The computation -/

private abbrev Q := NatFraction.Parts

private abbrev nat (a : ℕ) : Q := NatFraction.ofNat a
private abbrev add (a b : Q) : Q := NatFraction.add a b
private abbrev mul (a b : Q) : Q := NatFraction.mul a b
private abbrev dv (a b : Q) : Q := NatFraction.div a b
private abbrev mn (a b : Q) : Q := NatFraction.min a b

/-- `⌈p⌉`. -/
def ceilF (p : Q) : ℕ := NatFraction.scaleCeil 1 p

/-- `scaleBits p = clog 2 ⌈p⌉`. -/
def clogF (p : Q) : ℕ := Nat.clog 2 (ceilF p)

/-- `Parameters.sqrtUpper`. -/
def sqrtF (p : Q) : Q :=
  if p.2 ≤ p.1 then (2 ^ ((clogF p + 1) / 2), 1)
  else (2, 2 ^ ((clogF (p.2, p.1) + 1) / 2))

/-- A nonnegative fraction as a signed ratio. -/
def ratio (p : Q) : Ratio := ((p.1, 0), p.2)

/-- The denominator `2 ^ (169 * ell - left)` of the trimmed budget `Γ`, capped at `max 1 (B ^ 169)`
so that it stays polynomial in `x.B` on every input. -/
def gammaDen (x : Input) : ℕ :=
  Engine.Library.cappedPower (169 * x.ell - x.left) (max 1 (x.B ^ 169))

/-- The step `h`: the dyadic upper root of `Γ / m = 45 / gammaDen x`. -/
def stepF (x : Input) : Q := sqrtF (45, gammaDen x)

def alphaF (x : Input) : Q :=
  mul (mul (nat (4 + 4 * x.quality)) x.L) (sqrtF (x.eps.2, x.eps.1))

/-- `refineDimension`. -/
def dimension (x : Input) : ℕ := (x.m + (x.m + x.J)) + (x.cuts + x.J)

/-- `refinementLog`. -/
def logScale (x : Input) : ℕ := max 100 (Nat.clog 2 (1 + 1300 * x.m + dimension x))

def muF (x : Input) : Q := dv (1, 10000) (mul (alphaF x) (nat (logScale x ^ 3)))

/-- `roundedTolerance`. -/
def etaF (x : Input) : Q :=
  let m := nat x.m
  let Γ : Q := (45 * x.m, gammaDen x)
  let h := stepF x
  let α := alphaF x
  let M := nat (dimension x + 300 * x.m)
  let mu := muF x
  mn (dv mu (nat 2))
    (mn (dv Γ (mul (mul (mul (nat 20) α) (mul h h)) M))
      (mn (dv mu M)
        (mn (dv (dv (mul m h) (nat 2))
            (mul (mul (mul (nat 8) α) h)
              (add (nat (3 * x.m)) (mul h (nat (1300 * x.m * logScale x))))))
          (dv (1, 1000000) (mul (nat (4 + 4 * x.quality)) x.L)))))

/-- The row mass `2 overlap + 1`. -/
def mass (x : Input) : ℕ := 2 * x.overlap + 1

/-- `initialBound`. -/
def bound (x : Input) : ℕ :=
  dimension x + 1200 * x.m * logScale x + 9 * x.m * mass x + 12 * x.m

/-- `responseBound (initialBound c)`, the response radius `R`. -/
def radiusN (x : Input) : ℕ := 7 * (bound x + 260 * bound x)

/-- `priceBound (initialBound c)`. -/
def priceN (x : Input) : ℕ := 2 * (1 + radiusN x)

/-- `rate U (s k)`. -/
def rateN (x : Input) : ℕ := 200 * (800 + 300 * (mass x * x.k)) * bound x

def baseCostF (x : Input) : Q := dv (nat (200 * x.m)) x.eps

/-- `Local.radius h L B`. -/
def localRadius (x : Input) (B : Q) : Q :=
  dv (nat 1) (mul (mul (mul (nat 24) x.L) (stepF x)) (add B (nat 2)))

/-- `Local.lip I alpha L B G` with `G = baseCost`. -/
def localLip (x : Input) (B : Q) : Q :=
  let G := add B (mul (add (nat 1) (mul (add B (nat 2)) (mul (nat 5) x.L))) (baseCostF x))
  let modulus := add (nat (2 * (x.m + 1))) (mul (mul (nat 576) (mul x.L x.L)) G)
  dv (mul modulus (mul (add B (nat 2)) (add B (nat 2)))) (alphaF x)

/-- `progressBound`. -/
def progressF (x : Input) : Q :=
  mul (mul (alphaF x) (mul (stepF x) (stepF x))) (nat (3 * bound x ^ 2))

/-- `blockProgress`. -/
def blockProgressF (x : Input) : Q :=
  mul (mul (alphaF x) (mul (stepF x) (stepF x)))
    (nat ((2 * rateN x + mass x + 2) * radiusN x ^ 2))

/-- `rho = blockRadius / 2`. -/
def rhoF (x : Input) : Q := dv (localRadius x (blockProgressF x)) (nat 2)

/-- `slack eta (callLip c) s`. -/
def slackF (x : Input) : Q :=
  dv (etaF x) (add (add (nat 2) (localLip x (progressF x))) (nat (mass x)))

/-- The Lyapunov gap `(callPlan c k).gap`. -/
def gapF (x : Input) : Q :=
  let distance := mn (localRadius x (progressF x)) (slackF x)
  mn (nat 1) (dv (mul distance distance) (nat (2 * (1 + priceN x))))

/-- The number of draws `(callPlan c k).K`. -/
def drawsN (x : Input) : ℕ :=
  ceilF (dv (nat (rateN x)) (muF x)) * clogF (dv (nat (bound x)) (dv (gapF x) (nat 32)))

/-- `allowance gap K`. -/
def allowanceF (x : Input) : Q := dv (gapF x) (nat (64 * (drawsN x + 1)))

def pricesN (x : Input) : ℕ := x.cuts + x.J
def blocksN (x : Input) : ℕ := x.m + (x.m + x.K)

/-- `(callPlan c k).bits`. -/
def bitsN (x : Input) : ℕ :=
  clogF (dv (nat (4 * (x.k * mass x + 2) * (pricesN x + blocksN x) * (2048 * bound x) ^ 2))
    (allowanceF x))

/-- `tolerance c k`. -/
def toleranceF (x : Input) : Q :=
  let error := dv (allowanceF x)
    (nat (1 + 4 * priceN x * (1 + (1 + priceN x) * mass x)))
  dv error (nat ((1 + radiusN x) * max 1 x.k))

/-- `distanceCap (blockRadius c k) (blockLip c k) (tolerance c k)`. -/
def distanceF (x : Input) : Q :=
  mn (localRadius x (blockProgressF x))
    (dv (toleranceF x) (add (nat 1) (localLip x (blockProgressF x))))

/-- `omega = storedTolerance c k`. -/
def omegaF (x : Input) : Q := dv (distanceF x) (nat (2 * (1 + radiusN x) * x.k))

/-- `storedBits c k`. -/
def storedBitsN (x : Input) : ℕ := clogF (dv (nat 2) (distanceF x))

/-- `Numbers.magnitude`. -/
def magnitudeN (x : Input) : ℕ := max (260 * bound x) (blocksN x)

/-- `Numbers.priceTolerance`. -/
def priceToleranceF (x : Input) : Q :=
  mn (nat 1) (dv (allowanceF x) (nat (4 * (priceN x + 1))))

/-- `Setup.bits` of the reference trial. -/
def gridBitsN (x : Input) : ℕ :=
  let M := magnitudeN x
  let half := dv (slackF x) (nat 2)
  let sample := clogF (dv
    (nat ((1024 * M ^ 4 + 1) * ((pricesN x + blocksN x) * (2 * (2048 * bound x) ^ 2))))
    (allowanceF x))
  let predict := clogF (dv (nat (8192 * (1 + priceN x) * M ^ 5)) (priceToleranceF x))
  let price := clogF (dv (nat (6 * M)) half)
  let primal := clogF (dv (nat (10 * M)) half)
  max (max sample predict) (max price primal)

/-- `Correction.bits` of the reference trial. -/
def correctionBitsN (x : Input) : ℕ :=
  let Y := priceN x
  let tol := mn (nat 1) (mn (1, 4 * (16 * (2 * Y) ^ 2))
    (dv (priceToleranceF x) (nat ((x.k * mass x + 1) * (256 * Y ^ 3)))))
  clogF (dv (nat (1 + 1024 * magnitudeN x ^ 4 + 2 * Y * (x.m + (x.m + x.J)))) tol)

/-- The exponent of `CallSetup.denominator`. -/
def denominatorBits (x : Input) : ℕ :=
  max (max (storedBitsN x) (gridBitsN x)) (correctionBitsN x)

/-- The response grid. -/
def gridN (x : Input) : ℕ := 2 * max x.floorScale (2 ^ denominatorBits x)

/-- `FinalCheck.threshold`: `⌊n (eta - slack / 2)⌋`. With `v = 2 + lip + s = a / b`,
`eta - eta / (2 v) = eta (2 a - b) / (2 a)`. -/
def thresholdN (x : Input) : ℕ :=
  let v := add (add (nat 2) (localLip x (progressF x))) (nat (mass x))
  NatFraction.scaleFloor (gridN x) (mul (etaF x) (2 * v.1 - v.2, 2 * v.1))

def headF (x : Input) : HeadScalars :=
  let n := gridN x
  let K := drawsN x
  let b := bitsN x
  (n * n * rateN x, n * (260 * bound x), 8 * K / x.k, thresholdN x, K, b, 2 ^ b,
    2 * (1 + priceN x))

/-- All per-call scalars. -/
def params (x : Input) : Output :=
  (gridN x, headF x, (ratio (stepF x), ratio (alphaF x)),
    (ratio (nat (radiusN x)), ratio (omegaF x), ratio (rhoF x)), muF x,
    (stepF x, alphaF x))

/-! ## The call that the words describe -/

variable {I : BlockInstance} {d : Problem I} {quality : ℝ} {overlap : ℕ}

/-- The input words are those of the call `c` at block width `k`, countdown `left`. -/
structure Reads (c : Call d quality overlap) (k : ℕ) (x : Input) : Prop where
  B : x.B = 2 ^ scaleBits d.R
  m : x.m = I.m
  J : x.J = I.J
  K : x.K = I.K
  cuts : x.cuts = c.cuts.length
  budget : c.trimmed.Γ = 5 * d.schedule.gamma x.left
  left : x.left ≤ d.schedule.refinements
  quality : quality = x.quality
  overlap : x.overlap = overlap
  k : x.k = k
  L : 0 < x.L.2 ∧ d.L = (x.L.1 : ℝ) / x.L.2
  eps : 0 < x.eps.2 ∧ d.ε = (x.eps.1 : ℝ) / x.eps.2

/-! ## Exactness of the fraction words -/

/-- The word `p` is a valid fraction of value `r`. -/
private def Is (p : Q) (r : ℝ) : Prop := NatFraction.valid p ∧ NatFraction.model p = r
private theorem is_nat (a : ℕ) : Is (nat a) a := ⟨NatFraction.valid_ofNat a, by simp
    [NatFraction.model, NatFraction.ofNat]⟩
private theorem is_pair (a b : ℕ) (hb : 0 < b) : Is (a, b) ((a : ℝ) / b) := ⟨hb, rfl⟩
private theorem is_add {a b x y} (ha : Is a x) (hb : Is b y) : Is (add a b) (x + y) :=
  ⟨NatFraction.valid_add ha.1 hb.1, by rw [NatFraction.model_add ha.1 hb.1, ha.2, hb.2]⟩
private theorem is_mul {a b x y} (ha : Is a x) (hb : Is b y) : Is (mul a b) (x * y) :=
  ⟨NatFraction.valid_mul ha.1 hb.1, by rw [NatFraction.model_mul, ha.2, hb.2]⟩
private theorem is_dv {a b x y} (ha : Is a x) (hb : Is b y) : Is (dv a b) (x / y) :=
  ⟨NatFraction.valid_div ha.1, by rw [NatFraction.model_div ha.1 hb.1, ha.2, hb.2]⟩
private theorem is_mn {a b x y} (ha : Is a x) (hb : Is b y) : Is (mn a b) (min x y) :=
  ⟨NatFraction.valid_min ha.1 hb.1, by rw [NatFraction.model_min ha.1 hb.1, ha.2, hb.2]⟩
private theorem Is.congr {a x y} (h : Is a x) (e : x = y) : Is a y := e ▸ h
private theorem is_one : Is (nat 1) 1 := Is.congr (is_nat 1) Nat.cast_one
private theorem is_ceil {p r} (h : Is p r) : ceilF p = ⌈r⌉₊ := by
  rw [ceilF, NatFraction.scaleCeil_model, h.2]; simp
private theorem is_clog {p r} (h : Is p r) : clogF p = scaleBits r := by
  rw [clogF, is_ceil h]; rfl
private theorem is_sqrt {p r} (h : Is p r) (hr : 0 < r) : Is (sqrtF p)
    (Ipm.Nonlinear.Parameters.sqrtUpper r) := by
  have hv : 0 < p.2 := h.1
  have hm : (p.1 : ℝ) / p.2 = r := h.2
  have h1 : 0 < p.1 := by
    by_contra hc
    have : p.1 = 0 := by omega
    rw [this] at hm; simp at hm; linarith
  have hiff : p.2 ≤ p.1 ↔ 1 ≤ r := by
    rw [← hm, one_le_div (by exact_mod_cast hv)]; norm_cast
  unfold sqrtF Ipm.Nonlinear.Parameters.sqrtUpper Ipm.Nonlinear.Parameters.sqrtLarge
  by_cases hc : p.2 ≤ p.1
  · rw [if_pos hc, if_pos (hiff.mp hc), is_clog h]
    exact ⟨Nat.one_pos, by simp [NatFraction.model]⟩
  · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
    have hi : Is (p.2, p.1) r⁻¹ := ⟨h1, by rw [← hm, inv_div]; rfl⟩
    rw [is_clog hi]
    exact ⟨by unfold NatFraction.valid; positivity, by simp [NatFraction.model]⟩
private theorem is_ratio {p r} (h : Is p r) : 0 < (ratio p).2 ∧ (decode (ratio p) : ℝ) = r := by
  refine ⟨h.1, ?_⟩
  have : decode (ratio p) = (p.1 : ℚ) / p.2 := by
    unfold ratio Engine.RationalWords.decode
    rw [Rat.mkRat_eq_div]
    simp [MachineKit.Signed.domain]
    try rfl
  rw [this, ← h.2]; simp [NatFraction.model]

private theorem gammaDen_reads {c : Call d quality overlap} {k : ℕ} {x : Input}
    (hx : Reads c k x) : gammaDen x = 2 ^ (169 * scaleBits d.R - x.left) := by
  have hell : x.ell = scaleBits d.R := by
    unfold Input.ell
    rw [hx.B, Nat.clog_pow _ _ (by norm_num)]
  have hBpow : x.B ^ 169 = 2 ^ (169 * scaleBits d.R) := by
    rw [hx.B, ← Nat.pow_mul, Nat.mul_comm]
  have hcap : max 1 (x.B ^ 169) = 2 ^ (169 * scaleBits d.R) := by
    rw [hBpow]
    exact max_eq_right Nat.one_le_two_pow
  unfold gammaDen
  rw [hell, hcap]
  exact Engine.Library.cappedPower_of_le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

set_option maxHeartbeats 1000000 in
-- one congruence chain over all the per-call parameters
/-- **Exactness.** Every output is the mathematical parameter of the call. The head scalars
are those of `Setup.Fine.head` at the response grid `n`, and `n` meets `Setup.Fine.grid`
and `Setup.Fine.grid_fine` when `x.floorScale` is the floor power of two. -/
-- Sketch: evaluate each fraction word against its definition, in dependency order.
theorem params_correct (c : Call d quality overlap) {k : ℕ} (hk : BlockWidth I k)
    (x : Input) (hx : Reads c k x) :
    let y := params x
    let t := CallSetup.reference c hk
    /- the response grid -/
    y.n = 2 * max x.floorScale (CallSetup.denominator c hk) ∧
    /- the head scalars -/
    y.head = (ceilReal (y.n * y.n) (rate t.U (t.s * t.k)), ceilReal y.n (cutoff t.U),
      Cap.limit (callPlan c k).K (2 / t.k), FinalCheck.threshold t y.n, (callPlan c k).K,
      (callPlan c k).bits, (callPlan c k).D, ⌈2 * (1 + priceBound t.U)⌉₊) ∧
    /- the context ratios -/
    (0 < y.h.2 ∧ (decode y.h : ℝ) = c.params.h) ∧
    (0 < y.alpha.2 ∧ (decode y.alpha : ℝ) = c.params.alpha) ∧
    (0 < y.radius.2 ∧ (decode y.radius : ℝ) = R c) ∧
    (0 < y.omega.2 ∧ (decode y.omega : ℝ) = storedTolerance c k) ∧
    (0 < y.rho.2 ∧ (decode y.rho : ℝ) = margin c k) ∧
    /- the fractions -/
    (0 < y.mu.2 ∧ c.saddle.mu = (y.mu.1 : ℝ) / y.mu.2) ∧
    (0 < y.stepH.2 ∧ c.params.h = (y.stepH.1 : ℝ) / y.stepH.2) ∧
    (0 < y.stepAlpha.2 ∧ c.params.alpha = (y.stepAlpha.1 : ℝ) / y.stepAlpha.2) := by
  intro y t
  have hm0 : (0 : ℝ) < I.m := zero_lt_one.trans_le d.edges
  have hL0 : 0 < d.L := zero_lt_one.trans_le d.curvature.1
  have hgd : gammaDen x = 2 ^ (169 * scaleBits d.R - x.left) := gammaDen_reads hx
  have hgd_pos : 0 < gammaDen x := by rw [hgd]; positivity
  have hΓ : c.trimmed.Γ = 45 * I.m / gammaDen x := by
    have e : d.schedule.refinements = 169 * scaleBits d.R := rfl
    rw [hx.budget, Schedule.gamma, e, hgd]; push_cast; ring
  have iL : Is x.L d.L := ⟨hx.L.1, hx.L.2.symm⟩
  have ie : Is x.eps d.ε := ⟨hx.eps.1, hx.eps.2.symm⟩
  have ieinv : Is (x.eps.2, x.eps.1) d.ε⁻¹ := by
    have h1 : 0 < x.eps.1 := by
      by_contra hc
      have : x.eps.1 = 0 := by omega
      have := d.eps_pos; rw [hx.eps.2] at this; simp [*] at this
    exact ⟨h1, by rw [hx.eps.2, inv_div]; rfl⟩
  have ih : Is (stepF x) c.params.h := by
    have i1 : Is (45, gammaDen x) (c.trimmed.Γ / I.m) := by
      refine ⟨hgd_pos, ?_⟩
      rw [hΓ]; unfold NatFraction.model; push_cast; field_simp
    exact is_sqrt i1 (div_pos c.trimmedInv.gamma_pos hm0)
  have ia : Is (alphaF x) c.params.alpha := by
    refine (is_mul (is_mul (is_nat _) iL) (is_sqrt ieinv (inv_pos.mpr d.eps_pos))).congr ?_
    change _ = ((4 + 4 * quality) * d.L) * Ipm.Nonlinear.Parameters.sqrtUpper d.ε⁻¹
    rw [hx.quality]; push_cast; ring
  have hN : (dimension x : ℝ) = refineDimension I c.cuts.length := by
    unfold dimension refineDimension
    simp only [BlockInstance.Coord, Fintype.card_sum, Fintype.card_fin, hx.m, hx.J, hx.cuts]
    push_cast; ring
  have hlg : logScale x = refinementLog I.m (refineDimension I c.cuts.length) := by
    unfold logScale refinementLog scaleBits
    rw [← hN, hx.m]
    congr 2
    have : (1 : ℝ) + 1300 * I.m + dimension x = ((1 + 1300 * I.m + dimension x : ℕ) : ℝ) := by
        push_cast; ring
    rw [this, Nat.ceil_natCast]
  have imu : Is (muF x) c.params.mu := by
    refine (is_dv (is_pair 1 10000 (by norm_num)) (is_mul ia (is_nat _))).congr ?_
    change _ = kappa / (c.params.alpha * c.params.ell ^ 3)
    have : c.params.ell = (logScale x : ℝ) := by rw [hlg]; rfl
    rw [this]; unfold kappa; push_cast; ring
  have hell : c.params.ell = (logScale x : ℝ) := by rw [hlg]; rfl
  have ieta : Is (etaF x) c.params.eta := by
    have iG : Is (45 * x.m, gammaDen x) c.trimmed.Γ := by
      refine ⟨hgd_pos, ?_⟩
      rw [hΓ, ← hx.m]; unfold NatFraction.model; push_cast; ring
    have iM := is_nat (dimension x + 300 * x.m)
    have i := is_mn (is_dv imu (is_nat 2))
      (is_mn (is_dv iG (is_mul (is_mul (is_mul (is_nat 20) ia) (is_mul ih ih)) iM))
        (is_mn (is_dv imu iM)
          (is_mn (is_dv (is_dv (is_mul (is_nat x.m) ih) (is_nat 2))
              (is_mul (is_mul (is_mul (is_nat 8) ia) ih)
                (is_add (is_nat (3 * x.m)) (is_mul ih (is_nat (1300 * x.m * logScale x))))))
            (is_dv (is_pair 1 1000000 (by norm_num)) (is_mul (is_nat (4 + 4 * x.quality)) iL)))))
    refine i.congr ?_
    change _ = Ipm.Nonlinear.Parameters.roundedTolerance I.m c.trimmed.Γ d.L quality
      (refineDimension I c.cuts.length) c.params.h c.params.alpha c.params.ell c.params.mu
    unfold Ipm.Nonlinear.Parameters.roundedTolerance
    rw [← hN, hell, ← hx.m]
    push_cast
    rw [← hx.quality]
    simp only [pow_two, mul_assoc]
  have hs : mass x = 2 * overlap + 1 := by rw [mass, hx.overlap]
  have hU : (bound x : ℝ) = initialBound c := by
    unfold initialBound refinementU
    rw [← hN, hell]; unfold bound; rw [hs, hx.m]; push_cast; ring
  have hR : (radiusN x : ℝ) = R c := by
    unfold radiusN R responseBound cutoff; rw [← hU]; push_cast; ring
  have hY : (priceN x : ℝ) = priceBound (initialBound c) := by
    unfold priceN priceBound; rw [show responseBound (initialBound c) = R c from rfl, ← hR]
    push_cast
    ring
  have hrate : (rateN x : ℝ) = rate (initialBound c) ((2 * overlap + 1) * k) := by
    unfold rateN rate; rw [← hU, hs, hx.k]; push_cast; ring
  have ibase : Is (baseCostF x) (baseCost c) := by
    refine (is_dv (is_nat _) ie).congr ?_
    unfold baseCost; rw [hx.m]; push_cast; ring
  have irad : ∀ (B : Q) (b : ℝ), Is B b → Is (localRadius x B) (Local.radius c.params.h d.L b) := by
    intro B b iB
    refine (is_dv (is_nat 1) (is_mul (is_mul (is_mul (is_nat 24) iL) ih) (is_add iB (is_nat
        2)))).congr ?_
    unfold Local.radius; push_cast; ring
  have ilip : ∀ (B : Q) (b : ℝ), Is B b → Is (localLip x B) (Local.lip I c.params.alpha d.L b
      (baseCost c)) := by
    intro B b iB
    have iG := is_add iB (is_mul (is_add is_one (is_mul (is_add iB (is_nat 2)) (is_mul (is_nat 5)
        iL))) ibase)
    have imod := is_add (is_nat (2 * (x.m + 1))) (is_mul (is_mul (is_nat 576) (is_mul iL iL)) iG)
    refine (is_dv (is_mul imod (is_mul (is_add iB (is_nat 2)) (is_add iB (is_nat 2)))) ia).congr ?_
    unfold Local.lip Local.modulus Local.growth; rw [hx.m]; push_cast; ring
  have iprog : Is (progressF x) (progressBound c) := by
    refine (is_mul (is_mul ia (is_mul ih ih)) (is_nat _)).congr ?_
    unfold progressBound; rw [← hU]; push_cast; ring
  have ibp : Is (blockProgressF x) (blockProgress c k) := by
    refine (is_mul (is_mul ia (is_mul ih ih)) (is_nat _)).congr ?_
    unfold blockProgress localPairBound
    have e1 : responseBound (initialBound c) = (radiusN x : ℝ) := by rw [hR]; rfl
    rw [e1]; push_cast; rw [hrate, hs]; push_cast; ring
  have icr : Is (localRadius x (progressF x)) (callRadius c) := irad _ _ iprog
  have icl : Is (localLip x (progressF x)) (callLip c) := ilip _ _ iprog
  have ibr : Is (localRadius x (blockProgressF x)) (blockRadius c k) := irad _ _ ibp
  have ibl : Is (localLip x (blockProgressF x)) (blockLip c k) := ilip _ _ ibp
  have irho : Is (rhoF x) (margin c k) := by
    refine (is_dv ibr (is_nat 2)).congr ?_
    unfold margin; norm_num
  have islack : Is (slackF x) (c.params.eta / (2 + callLip c + (2 * overlap + 1))) := by
    refine (is_dv ieta (is_add (is_add (is_nat 2) icl) (is_nat _))).congr ?_
    rw [hs]; push_cast; ring
  have igap : Is (gapF x) (callPlan c k).gap := by
    have idist := is_mn icr islack
    have i := is_mn is_one (is_dv (is_mul idist idist) (is_nat (2 * (1 + priceN x))))
    refine i.congr ?_
    change _ = accuracy (priceBound (initialBound c)) (callRadius c) c.params.eta (callLip c)
        (2 * (overlap : ℝ) + 1)
    unfold accuracy distance
    push_cast; rw [← hY, pow_two]
  have hK : drawsN x = (callPlan c k).K := by
    change _ = steps (initialBound c) ((2 * (overlap : ℝ) + 1) * k) c.saddle.mu (callPlan c k).gap
    unfold drawsN steps halvingsFor
    have h1 := is_dv (is_nat (rateN x)) imu
    have h2 := is_dv (is_nat (bound x)) (is_dv igap (is_nat 32))
    rw [is_ceil h1, show ∀ p, clogF p = Nat.clog 2 (ceilF p) from fun _ => rfl, is_ceil h2, hrate,
        ← hU]
    rfl
  have iall : Is (allowanceF x) (allowance (callPlan c k).gap (callPlan c k).K) := by
    refine (is_dv igap (is_nat _)).congr ?_
    unfold allowance; rw [hK]; push_cast; ring
  have hp : c.saddle.p = pricesN x := by
    change Fintype.card (Fin c.cuts.length ⊕ Fin I.J) = _
    simp [pricesN, hx.cuts, hx.J]
  have hq : c.saddle.q = blocksN x := by
    change Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) = _
    simp [blocksN, hx.m, hx.K]
  have hNs : c.saddle.N = x.m + (x.m + x.J) := by
    change Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.J) = _
    simp [hx.m, hx.J]
  have hbits : bitsN x = (callPlan c k).bits := by
    change _ = BlockFlow.Rbcd.Budget.drawBits (initialBound c) (callPlan c k).gap c.saddle.p
        c.saddle.q (k * (2 * overlap + 1)) (callPlan c k).K
    unfold bitsN BlockFlow.Rbcd.Budget.drawBits
    refine is_clog ((is_dv (is_nat _) iall).congr ?_)
    unfold numerator; rw [hp, hq, hs, hx.k, ← hU]; push_cast; ring
  have itol : Is (toleranceF x) (tolerance c k) := by
    have ierr := is_dv iall (is_nat (1 + 4 * priceN x * (1 + (1 + priceN x) * mass x)))
    refine (is_dv ierr (is_nat _)).congr ?_
    change _ = localError (callPlan c k).gap (callPlan c k).K (SaddleSystem.lam (priceBound
        (initialBound c)) (2 * (overlap : ℝ) + 1)) /
      ((1 + responseBound (initialBound c)) * max 1 (k : ℝ))
    unfold localError SaddleSystem.lam
    rw [show responseBound (initialBound c) = R c from rfl, ← hR, ← hY, hs, hx.k]; push_cast; ring
  have idc : Is (distanceF x) (BlockFlow.Rbcd.BlockSolver.GridResponse.distanceCap (blockRadius c
      k) (blockLip c k) (tolerance c k)) :=
    is_mn ibr (is_dv itol (is_add is_one ibl))
  have iom : Is (omegaF x) (storedTolerance c k) := by
    refine (is_dv idc (is_nat _)).congr ?_
    unfold storedTolerance BlockFlow.Rbcd.BlockSolver.GridResponse.solveTolerance
    rw [← hR, hx.k]; push_cast; ring
  have hsb : storedBitsN x = storedBits c k := is_clog (is_dv (is_nat 2) idc)
  have hmag : (magnitudeN x : ℝ) = max (cutoff (initialBound c)) (c.saddle.q : ℝ) := by
    unfold magnitudeN cutoff; rw [hq, ← hU]; push_cast; ring
  have ipt : Is (priceToleranceF x) (min 1 (allowance (callPlan c k).gap (callPlan c k).K /
      (4 * (priceBound (initialBound c) + 1)))) := by
    refine (is_mn is_one (is_dv iall (is_nat _))).congr ?_
    rw [← hY]; push_cast; ring
  have ihalf : Is (dv (slackF x) (nat 2))
      (slack c.params.eta (callLip c) (2 * (overlap : ℝ) + 1) / 2) :=
    (is_dv islack (is_nat 2)).congr (by unfold slack; norm_num)
  have htU : t.U = initialBound c := rfl
  have hts : t.s = 2 * (overlap : ℝ) + 1 := rfl
  have htk : t.k = (k : ℝ) := rfl
  have hmag' : ((magnitudeN x : ℕ) : ℝ) = (RawSetup.Numbers.ofTrial t).magnitude c.saddle := by
    rw [hmag]; rfl
  have s1 : clogF (dv (nat ((1024 * magnitudeN x ^ 4 + 1) * ((pricesN x + blocksN x) * (2 * (2048
      * bound x) ^ 2))))
      (allowanceF x)) = (RawSetup.Numbers.ofTrial t).sampleBits c.saddle := by
    refine is_clog ((is_dv (is_nat _) iall).congr ?_)
    change _ = ((1024 * ((RawSetup.Numbers.ofTrial t).magnitude c.saddle) ^ 4 + 1) *
      ((c.saddle.p + c.saddle.q : ℝ) * (2 * (2048 * initialBound c) ^ 2))) /
      allowance (callPlan c k).gap (callPlan c k).K
    rw [← hmag', hp, hq, ← hU]; push_cast; ring
  have s2 : clogF (dv (nat (8192 * (1 + priceN x) * magnitudeN x ^ 5)) (priceToleranceF x))
      = (RawSetup.Numbers.ofTrial t).predictBits c.saddle := by
    refine is_clog ((is_dv (is_nat _) ipt).congr ?_)
    change _ = 8192 * (1 + priceBound (initialBound c)) *
      ((RawSetup.Numbers.ofTrial t).magnitude c.saddle) ^ 5 /
      min 1 (allowance (callPlan c k).gap (callPlan c k).K /
        (4 * (priceBound (initialBound c) + 1)))
    rw [← hmag', ← hY]; push_cast; ring
  have s3 : clogF (dv (nat (6 * magnitudeN x)) (dv (slackF x) (nat 2)))
      = (RawSetup.Numbers.ofTrial t).priceResidualBits c.saddle := by
    refine is_clog ((is_dv (is_nat _) ihalf).congr ?_)
    change _ = 6 * (RawSetup.Numbers.ofTrial t).magnitude c.saddle /
      (slack c.params.eta (callLip c) (2 * (overlap : ℝ) + 1) / 2)
    rw [← hmag']; push_cast; ring
  have s4 : clogF (dv (nat (10 * magnitudeN x)) (dv (slackF x) (nat 2)))
      = (RawSetup.Numbers.ofTrial t).primalResidualBits c.saddle := by
    refine is_clog ((is_dv (is_nat _) ihalf).congr ?_)
    change _ = 10 * (RawSetup.Numbers.ofTrial t).magnitude c.saddle / (slack c.params.eta (callLip
        c) (2 * (overlap : ℝ) + 1) / 2)
    rw [← hmag']; push_cast; ring
  have hgb : gridBitsN x = Words.Runtime.Setup.bits t := by
    rw [← RawSetup.Numbers.gridBits_eq t]
    change max (max (clogF _) (clogF _)) (max (clogF _) (clogF _)) =
      max (max ((RawSetup.Numbers.ofTrial t).sampleBits c.saddle) ((RawSetup.Numbers.ofTrial
          t).predictBits c.saddle))
        (max ((RawSetup.Numbers.ofTrial t).priceResidualBits c.saddle) ((RawSetup.Numbers.ofTrial
            t).primalResidualBits c.saddle))
    rw [s1, s2, s3, s4]
  have hcb : correctionBitsN x = Correction.bits t := by
    rw [← RawSetup.Numbers.correctionBits_eq t]
    unfold correctionBitsN RawSetup.Numbers.correctionBits
    dsimp only
    have i1 := is_pair 1 (4 * (16 * (2 * priceN x) ^ 2)) (by unfold priceN; positivity)
    have i2 := is_dv ipt (is_nat ((x.k * mass x + 1) * (256 * priceN x ^ 3)))
    have itl := is_mn is_one (is_mn i1 i2)
    refine is_clog ((is_dv (is_nat _) itl).congr ?_)
    have hLc : (k * (2 * overlap + 1) : ℝ) = (RawSetup.Numbers.ofTrial t).Lc := by
      change _ = ((k * (2 * overlap + 1) : ℕ) : ℝ); push_cast; ring
    change _ = (1 + 1024 * ((RawSetup.Numbers.ofTrial t).magnitude c.saddle) ^ 4 + 2 * priceBound
        (initialBound c) * c.saddle.N) /
      min 1 (min ((1 / 4 : ℝ) / (16 * (2 * priceBound (initialBound c)) ^ 2))
        (min 1 (allowance (callPlan c k).gap (callPlan c k).K /
          (4 * (priceBound (initialBound c) + 1))) /
          ((((k * (2 * overlap + 1) : ℕ) : ℝ) + 1) *
            (256 * (priceBound (initialBound c)) ^ 3))))
    rw [← hmag', ← hY, hNs, hs, hx.k]
    push_cast; ring_nf
  have hden : CallSetup.denominator c hk = 2 ^ denominatorBits x := by
    unfold CallSetup.denominator CallSetup.bits denominatorBits
    rw [hsb, hgb, hcb]; rfl
  have hn : y.n = 2 * max x.floorScale (CallSetup.denominator c hk) := by
    change gridN x = _
    rw [hden, gridN]
  have hth : thresholdN x = FinalCheck.threshold t (gridN x) := by
    unfold thresholdN FinalCheck.threshold FinalCheck.tolerance FinalCheck.toleranceHalf
    dsimp only
    rw [NatFraction.scaleFloor_model]
    have iv := is_add (is_add (is_nat 2) icl) (is_nat (mass x))
    congr 2
    have hη : t.η = c.params.eta := rfl
    have hLF : t.LF = callLip c := rfl
    rw [hη, hLF, hts, NatFraction.model_mul, ieta.2]
    have hv := iv
    generalize add (add (nat 2) (localLip x (progressF x))) (nat (mass x)) = v at hv
    have e : (2 + callLip c + (mass x : ℝ)) = 2 + callLip c + (2 * (overlap : ℝ) + 1) := by
        rw [hs]
        push_cast
        ring
    have hv2 : (v.1 : ℝ) / v.2 = 2 + callLip c + (2 * (overlap : ℝ) + 1) := hv.2.trans (by
        rw [← e]
        push_cast
        ring)
    have hpos : (0 : ℝ) < v.2 := by exact_mod_cast hv.1
    have hbig : (2 : ℝ) ≤ (v.1 : ℝ) / v.2 := by
      rw [hv2]; have := callLip_nonneg c; have : (0 : ℝ) ≤ overlap := Nat.cast_nonneg _; linarith
    have h2 : v.2 ≤ 2 * v.1 := by
      have := (le_div_iff₀ hpos).mp hbig
      have : (v.2 : ℝ) ≤ 2 * v.1 := by linarith
      exact_mod_cast this
    have h1 : (0 : ℝ) < v.1 := by
      have := (le_div_iff₀ hpos).mp hbig; linarith
    unfold slack NatFraction.model
    dsimp only
    rw [← hv2, Nat.cast_sub h2]; push_cast; field_simp
  have hhead : y.head = (ceilReal (y.n * y.n) (rate t.U (t.s * t.k)), ceilReal y.n (cutoff t.U),
      Cap.limit (callPlan c k).K (2 / t.k), FinalCheck.threshold t y.n, (callPlan c k).K,
      (callPlan c k).bits, (callPlan c k).D, ⌈2 * (1 + priceBound t.U)⌉₊) := by
    change headF x = _
    have hyn : y.n = gridN x := rfl
    rw [hyn]
    unfold headF
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hth (Prod.ext hK (Prod.ext hbits
        (Prod.ext ?_ ?_))))))
    · dsimp only
      rw [htU, hts, htk, ← hrate]; unfold ceilReal
      rw [← Nat.cast_mul, Nat.ceil_natCast]
    · dsimp only
      rw [htU, ← hU]; unfold ceilReal cutoff
      rw [show (gridN x : ℝ) * (260 * (bound x : ℝ)) = ((gridN x * (260 * bound x) : ℕ) : ℝ) by
          push_cast; ring, Nat.ceil_natCast]
    · dsimp only
      rw [htk, ← hK, ← hx.k]; unfold Cap.limit
      rw [show (4 : ℝ) * (drawsN x : ℝ) * (2 / (x.k : ℝ)) = ((8 * drawsN x : ℕ) : ℝ) / (x.k : ℝ) by
          push_cast; ring,
        Nat.floor_div_eq_div]
    · change 2 ^ bitsN x = 2 ^ (callPlan c k).bits
      rw [hbits]
    · dsimp only
      rw [htU, ← hY]
      rw [show (2 : ℝ) * (1 + (priceN x : ℝ)) = ((2 * (1 + priceN x) : ℕ) : ℝ) by push_cast; ring,
          Nat.ceil_natCast]
  refine ⟨hn, hhead, is_ratio ih, is_ratio ia, is_ratio ((is_nat _).congr hR), is_ratio iom,
    is_ratio irho, ⟨imu.1, imu.2.symm⟩, ⟨ih.1, ih.2.symm⟩, ⟨ia.1, ia.2.symm⟩⟩

/-- **Satisfiability** (rule 7). Every call with rational curvature constant and accuracy,
natural quality and a controller budget `5 * gamma left` has input words. -/
theorem exists_reads (c : Call d quality overlap) (k floorScale left : ℕ)
    (hleft : left ≤ d.schedule.refinements)
    (hΓ : c.trimmed.Γ = 5 * d.schedule.gamma left)
    (hq : ∃ n : ℕ, quality = n) (hL : ∃ b : ℚ, d.L = b) (he : ∃ b : ℚ, d.ε = b) :
    ∃ x : Input, Reads c k x ∧ x.floorScale = floorScale ∧ x.left = left := by
  obtain ⟨n, hn⟩ := hq
  obtain ⟨bL, hbL⟩ := hL
  obtain ⟨be, hbe⟩ := he
  have frac : ∀ b : ℚ, 0 < (b : ℝ) → (b : ℝ) = (b.num.toNat : ℝ) / b.den := by
    intro b hb
    have h : 0 ≤ b.num := Rat.num_nonneg.mpr (by exact_mod_cast hb.le)
    have e : ((b.num.toNat : ℕ) : ℝ) = (b.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [e, Rat.cast_def]
  have hL1 := d.curvature.1
  have he0 := d.eps_pos
  refine ⟨((2 ^ scaleBits d.R, I.m, I.J, I.K), (c.cuts.length, left), (n, overlap, k),
    (bL.num.toNat, bL.den), (be.num.toNat, be.den), floorScale),
    ⟨rfl, rfl, rfl, rfl, rfl, hΓ, hleft, hn, rfl, rfl, ⟨bL.den_pos, ?_⟩, ⟨be.den_pos, ?_⟩⟩,
    rfl, rfl⟩
  · exact hbL.trans (frac bL (by rw [← hbL]; linarith))
  · exact hbe.trans (frac be (by rw [← hbe]; exact he0))

/-- The `Γ` schedule of `scheduleAt d τ` does not depend on `τ`. -/
theorem scheduleAt_gamma (d : Problem I) (τ : ℝ) (left : ℕ) :
    (scheduleAt d τ).gamma left = d.schedule.gamma left := rfl

/-- The refinement count of `scheduleAt d τ` does not depend on `τ`. -/
theorem scheduleAt_refinements (d : Problem I) (τ : ℝ) :
    (scheduleAt d τ).refinements = d.schedule.refinements := rfl

/-- `Reads` for a call on `scheduleAt d τ`: since `scheduleAt`'s `gamma` and `refinements` are
independent of `τ`, the same `Input` satisfies `Reads`. -/
theorem reads_scheduleAt (c : Call d quality overlap) (τ : ℝ) (k floorScale left : ℕ)
    (hleft : left ≤ (scheduleAt d τ).refinements)
    (hΓ : c.trimmed.Γ = 5 * (scheduleAt d τ).gamma left)
    (hq : ∃ n : ℕ, quality = n) (hL : ∃ b : ℚ, d.L = b) (he : ∃ b : ℚ, d.ε = b) :
    ∃ x : Input, Reads c k x ∧ x.floorScale = floorScale ∧ x.left = left :=
  exists_reads c k floorScale left hleft hΓ hq hL he

/-! ## The region -/

private def step1Prep (x : Input) : ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × Input :=
  (((x.B, x.left), (x.eps.2, x.eps.1), 1 + 1300 * x.m + dimension x), x)

private abbrev St2a1 := Input × (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q)
private abbrev St2a2 := Input × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q)
private abbrev St2e := Input × (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q × Q)
private abbrev St2f := Input × (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q × Q)
private abbrev St2g := Input × (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q × Q)
private abbrev St3a := Input × (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q × Q × Q)
private abbrev St4a := Input × (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q × Q × Q)
private abbrev St4 := Input × (Q × Q × Q × Q × Q × Q × Q) × (ℕ × ℕ × ℕ × ℕ × ℕ)

private def step2a1 (z : (ℕ × Q × Q × ℕ) × Input) : St2a1 :=
  let gd := z.1.1
  let h := z.1.2.1
  let sEps := z.1.2.2.1
  let ls := z.1.2.2.2
  let x := z.2
  let alpha := mul (mul (nat (4 + 4 * x.quality)) x.L) sEps
  let ms := mass x
  let U := dimension x + 1200 * x.m * ls + 9 * x.m * ms + 12 * x.m
  let base := qDiv (nat (200 * x.m)) x.eps
  (x, (gd, ls, ls * ls * ls, U), (h, alpha, base))

private def step2a2 (z : St2a1) : St2a2 :=
  let x := z.1
  let gd := z.2.1.1
  let ls := z.2.1.2.1
  let ls3 := z.2.1.2.2.1
  let U := z.2.1.2.2.2
  let h := z.2.2.1
  let alpha := z.2.2.2.1
  let base := z.2.2.2.2
  let mu := qDiv (1, 10000) (mul alpha (nat ls3))
  let R := 7 * (U + 260 * U)
  let rt := 200 * (800 + 300 * (mass x * x.k)) * U
  let ah2 := mul alpha (mul h h)
  (x, (gd, ls, U, R, rt, U * U), (h, alpha, mu, base, ah2))

private def step2a3 (z : St2a2) : EtaIn × St2e :=
  let x := z.1
  let gd := z.2.1.1
  let ls := z.2.1.2.1
  let U := z.2.1.2.2.1
  let R := z.2.1.2.2.2.1
  let rt := z.2.1.2.2.2.2.1
  let u2 := z.2.1.2.2.2.2.2
  let h := z.2.2.1
  let alpha := z.2.2.2.1
  let mu := z.2.2.2.2.1
  let base := z.2.2.2.2.2.1
  let ah2 := z.2.2.2.2.2.2
  let Y := 2 * (1 + R)
  let prog := mul ah2 (nat (3 * u2))
  let bp := mul ah2 (nat ((2 * rt + mass x + 2) * (R * R)))
  (((x.m, x.quality, dimension x, ls, gd), (x.L, h, alpha, mu)),
   (x, (U, R, Y, rt), (h, alpha, mu, base, prog, bp)))

private def step2b (z : Q × St2e) : RadLipIn × St2f :=
  let eta := z.1
  let x := z.2.1
  let h := z.2.2.2.1
  let alpha := z.2.2.2.2.1
  let mu := z.2.2.2.2.2.1
  let base := z.2.2.2.2.2.2.1
  let prog := z.2.2.2.2.2.2.2.1
  let bp := z.2.2.2.2.2.2.2.2
  ((x.m, (x.L, h, alpha, base, prog)),
   (x, z.2.2.1, (h, alpha, mu, eta, base, bp)))

private def step2c (z : (Q × Q) × St2f) : RadLipIn × St2g :=
  let cRad := z.1.1
  let cLip := z.1.2
  let x := z.2.1
  let h := z.2.2.2.1
  let alpha := z.2.2.2.2.1
  let mu := z.2.2.2.2.2.1
  let eta := z.2.2.2.2.2.2.1
  let base := z.2.2.2.2.2.2.2.1
  let bp := z.2.2.2.2.2.2.2.2
  ((x.m, (x.L, h, alpha, base, bp)),
   (x, z.2.2.1, (h, alpha, mu, eta, cRad, cLip)))

private def step3a (z : (Q × Q) × St2g) : GapIn × St3a :=
  let bRad := z.1.1
  let bLip := z.1.2
  let x := z.2.1
  let U := z.2.2.1.1
  let Y := z.2.2.1.2.2.1
  let h := z.2.2.2.1
  let alpha := z.2.2.2.2.1
  let mu := z.2.2.2.2.2.1
  let eta := z.2.2.2.2.2.2.1
  let cRad := z.2.2.2.2.2.2.2.1
  let cLip := z.2.2.2.2.2.2.2.2
  (((U, Y, mass x), (eta, cRad, cLip, bRad)),
   (x, z.2.2.1, (h, alpha, mu, eta, cLip, bRad, bLip)))

private def step3b (z : (Q × (Q × Q × Q)) × St3a) : Q × ((Q × Q × Q) × St3a) :=
  (z.1.1, (z.1.2, z.2))

private def step4a (z : ℕ × ((Q × Q × Q) × St3a)) : TolIn × St4a :=
  let cDraws := z.1
  let rho := z.2.1.1
  let slack := z.2.1.2.1
  let gap := z.2.1.2.2
  let x := z.2.2.1
  let R := z.2.2.2.1.2.1
  let Y := z.2.2.2.1.2.2.1
  let rt := z.2.2.2.1.2.2.2
  let h := z.2.2.2.2.1
  let alpha := z.2.2.2.2.2.1
  let mu := z.2.2.2.2.2.2.1
  let eta := z.2.2.2.2.2.2.2.1
  let cLip := z.2.2.2.2.2.2.2.2.1
  let bRad := z.2.2.2.2.2.2.2.2.2.1
  let bLip := z.2.2.2.2.2.2.2.2.2.2
  (((cDraws, rt, R, Y, mass x, x.k), (mu, gap, bRad, bLip)),
   (x, z.2.2.2.1, (h, alpha, mu, eta, cLip, rho, slack)))

private def step4b (z : (ℕ × (Q × Q × Q × Q)) × St4a) : SevenIn × St4 :=
  let K := z.1.1
  let all := z.1.2.1
  let dist := z.1.2.2.1
  let om := z.1.2.2.2.1
  let pt := z.1.2.2.2.2
  let x := z.2.1
  let U := z.2.2.1.1
  let R := z.2.2.1.2.1
  let Y := z.2.2.1.2.2.1
  let rt := z.2.2.1.2.2.2
  let h := z.2.2.2.1
  let alpha := z.2.2.2.2.1
  let mu := z.2.2.2.2.2.1
  let eta := z.2.2.2.2.2.2.1
  let cLip := z.2.2.2.2.2.2.2.1
  let rho := z.2.2.2.2.2.2.2.2.1
  let slack := z.2.2.2.2.2.2.2.2.2
  (((x.m, x.J, x.k, mass x, pricesN x + blocksN x, U, Y, blocksN x), (slack, all, dist, pt)),
   (x, (h, alpha, mu, eta, cLip, om, rho), (U, R, Y, rt, K)))

private def step5a (z : ((ℕ × ℕ) × ℕ) × St4) : ((ℕ × ℕ × ℕ) × Q) × St4 :=
  let b := z.1.1.1
  let powB := z.1.1.2
  let denPow := z.1.2
  let x := z.2.1
  let cLip := z.2.2.1.2.2.2.2.1
  let n := 2 * max x.floorScale denPow
  let v := add (add (nat 2) cLip) (nat (mass x))
  (((b, powB, n), v), z.2)

private def step5b (z : ((ℕ × ℕ × ℕ) × Q) × St4) : Input × Output :=
  let b := z.1.1.1
  let powB := z.1.1.2.1
  let n := z.1.1.2.2
  let v := z.1.2
  let x := z.2.1
  let h := z.2.2.1.1
  let alpha := z.2.2.1.2.1
  let mu := z.2.2.1.2.2.1
  let eta := z.2.2.1.2.2.2.1
  let om := z.2.2.1.2.2.2.2.2.1
  let rho := z.2.2.1.2.2.2.2.2.2
  let U := z.2.2.2.1
  let R := z.2.2.2.2.1
  let Y := z.2.2.2.2.2.1
  let rt := z.2.2.2.2.2.2.1
  let K := z.2.2.2.2.2.2.2
  let th := NatFraction.scaleFloor n (mul eta (2 * v.1 - v.2, 2 * v.1))
  let head : HeadScalars := (n * n * rt, n * (260 * U), 8 * K / x.k, th, K, b, powB, 2 * (1 + Y))
  (x, (n, head, (ratio h, ratio alpha), (ratio (nat R), ratio om, ratio rho), mu, (h, alpha)))

private def drawClogArg (x : Input) : Q :=
  dv (nat (bound x)) (dv (gapF x) (nat 32))

private def sevenArgsOf (x : Input) : SevenArgs :=
  sevenArgsFn
    ((x.m, x.J, x.k, mass x, pricesN x + blocksN x, bound x, priceN x, blocksN x),
     (slackF x, allowanceF x, distanceF x, priceToleranceF x))

private theorem sevenClogs_eq (x : Input) :
    sevenClogsFn (sevenArgsOf x) = ((bitsN x, 2 ^ bitsN x), 2 ^ denominatorBits x) := by
  unfold sevenClogsFn sevenArgsOf sevenArgsFn quadPowClogFn pairPowClogFn denominatorBits gridBitsN
    bitsN storedBitsN correctionBitsN magnitudeN
  dsimp only
  simp only [two_pow_max]
  rfl

private theorem p_front (x : Input) :
    (frontFn (step1Prep x).1, (step1Prep x).2) =
      ((gammaDen x, stepF x, sqrtF (x.eps.2, x.eps.1), logScale x), x) := rfl

private theorem p_2a1 (x : Input) :
    step2a1 (frontFn (step1Prep x).1, (step1Prep x).2) =
      (x, (gammaDen x, logScale x, logScale x ^ 3, bound x),
       (stepF x, alphaF x, baseCostF x)) := by
  rw [p_front]
  unfold step2a1 alphaF bound baseCostF
  dsimp only
  rw [qDiv_eq, show logScale x * logScale x * logScale x = logScale x ^ 3 by ring]

private theorem p_2a2 (x : Input) :
    step2a2 (step2a1 (frontFn (step1Prep x).1, (step1Prep x).2)) =
      (x, (gammaDen x, logScale x, bound x, radiusN x, rateN x, bound x ^ 2),
       (stepF x, alphaF x, muF x, baseCostF x, mul (alphaF x) (mul (stepF x) (stepF x)))) := by
  rw [p_2a1]
  unfold step2a2 muF radiusN rateN
  dsimp only
  rw [qDiv_eq, show bound x * bound x = bound x ^ 2 by ring]

private theorem p_2a3 (x : Input) :
    step2a3 (step2a2 (step2a1 (frontFn (step1Prep x).1, (step1Prep x).2))) =
      (((x.m, x.quality, dimension x, logScale x, gammaDen x),
        (x.L, stepF x, alphaF x, muF x)),
       (x, (bound x, radiusN x, priceN x, rateN x),
        (stepF x, alphaF x, muF x, baseCostF x, progressF x, blockProgressF x))) := by
  rw [p_2a2]
  unfold step2a3 priceN progressF blockProgressF
  dsimp only
  rw [show radiusN x * radiusN x = radiusN x ^ 2 by ring]

private theorem p_eta (x : Input) :
    etaFn ((x.m, x.quality, dimension x, logScale x, gammaDen x),
      (x.L, stepF x, alphaF x, muF x)) = etaF x := by
  unfold etaFn etaF
  rfl

private theorem p_radLip (x : Input) (B : Q) :
    localRadLipFn (x.m, (x.L, stepF x, alphaF x, baseCostF x, B)) =
      (localRadius x B, localLip x B) := by
  unfold localRadLipFn localRadFn localLipFn localRadius localLip
  rfl

private theorem p_gap (x : Input) :
    gapStepFn ((bound x, priceN x, mass x),
      (etaF x, localRadius x (progressF x), localLip x (progressF x),
       localRadius x (blockProgressF x))) =
      (drawClogArg x, (rhoF x, slackF x, gapF x)) := by
  unfold gapStepFn
  dsimp only
  have hrho : NatFraction.div (localRadius x (blockProgressF x)) (NatFraction.ofNat 2) =
      rhoF x := rfl
  have hslack : NatFraction.div (etaF x)
      (NatFraction.add (NatFraction.add (NatFraction.ofNat 2) (localLip x (progressF x)))
        (NatFraction.ofNat (mass x))) = slackF x := rfl
  rw [hrho, hslack]
  have hgap : NatFraction.min (NatFraction.ofNat 1)
      (NatFraction.div
        (NatFraction.mul (NatFraction.min (localRadius x (progressF x)) (slackF x))
          (NatFraction.min (localRadius x (progressF x)) (slackF x)))
        (NatFraction.ofNat (2 * (1 + priceN x)))) = gapF x := rfl
  rw [hgap]
  rfl

private theorem p_tol (x : Input) :
    tolDistOmFn ((natClog (drawClogArg x), rateN x, radiusN x, priceN x, mass x, x.k),
      (muF x, gapF x, localRadius x (blockProgressF x), localLip x (blockProgressF x))) =
      (drawsN x, (allowanceF x, distanceF x, omegaF x, priceToleranceF x)) := by
  unfold tolDistOmFn
  dsimp only
  have hK : natCeil (NatFraction.div (NatFraction.ofNat (rateN x)) (muF x)) *
      natClog (drawClogArg x) = drawsN x := rfl
  rw [hK]
  have hall : NatFraction.div (gapF x) (NatFraction.ofNat (64 * (drawsN x + 1))) =
      allowanceF x := rfl
  rw [hall]
  have htol : NatFraction.div
      (NatFraction.div (allowanceF x)
        (NatFraction.ofNat (1 + 4 * priceN x * (1 + (1 + priceN x) * mass x))))
      (NatFraction.ofNat ((1 + radiusN x) * max 1 x.k)) = toleranceF x := rfl
  rw [htol]
  have hdist : NatFraction.min (localRadius x (blockProgressF x))
      (NatFraction.div (toleranceF x)
        (NatFraction.add (NatFraction.ofNat 1) (localLip x (blockProgressF x)))) =
      distanceF x := rfl
  rw [hdist]
  rfl

private theorem pipeline_mid (x : Input) :
    let z1 := (frontFn (step1Prep x).1, (step1Prep x).2)
    let z2 := step2a3 (step2a2 (step2a1 z1))
    let z3 := step2b (etaFn z2.1, z2.2)
    let z4 := step2c (localRadLipFn z3.1, z3.2)
    let z5 := step3a (localRadLipFn z4.1, z4.2)
    step3b (gapStepFn z5.1, z5.2) =
      (drawClogArg x,
       ((rhoF x, slackF x, gapF x),
        (x, (bound x, radiusN x, priceN x, rateN x),
         (stepF x, alphaF x, muF x, etaF x, localLip x (progressF x),
          localRadius x (blockProgressF x), localLip x (blockProgressF x))))) := by
  intro z1 z2 z3 z4 z5
  have hz2 : z2 = _ := p_2a3 x
  have hz3 : z3 =
      ((x.m, (x.L, stepF x, alphaF x, baseCostF x, progressF x)),
       (x, (bound x, radiusN x, priceN x, rateN x),
        (stepF x, alphaF x, muF x, etaF x, baseCostF x, blockProgressF x))) := by
    dsimp only [z3]
    rw [hz2]
    dsimp only
    rw [p_eta]
    unfold step2b
    dsimp only
  have hz4 : z4 =
      ((x.m, (x.L, stepF x, alphaF x, baseCostF x, blockProgressF x)),
       (x, (bound x, radiusN x, priceN x, rateN x),
        (stepF x, alphaF x, muF x, etaF x, localRadius x (progressF x),
         localLip x (progressF x)))) := by
    dsimp only [z4]
    rw [hz3]
    dsimp only
    rw [p_radLip]
    unfold step2c
    dsimp only
  have hz5 : z5 =
      (((bound x, priceN x, mass x),
        (etaF x, localRadius x (progressF x), localLip x (progressF x),
         localRadius x (blockProgressF x))),
       (x, (bound x, radiusN x, priceN x, rateN x),
        (stepF x, alphaF x, muF x, etaF x, localLip x (progressF x),
         localRadius x (blockProgressF x), localLip x (blockProgressF x)))) := by
    dsimp only [z5]
    rw [hz4]
    dsimp only
    rw [p_radLip]
    unfold step3a
    dsimp only
  rw [hz5]
  dsimp only
  rw [p_gap]
  unfold step3b
  dsimp only

private theorem pipeline_seven (x : Input) :
    let z1 := (frontFn (step1Prep x).1, (step1Prep x).2)
    let z2 := step2a3 (step2a2 (step2a1 z1))
    let z3 := step2b (etaFn z2.1, z2.2)
    let z4 := step2c (localRadLipFn z3.1, z3.2)
    let z5 := step3a (localRadLipFn z4.1, z4.2)
    let z6 := step3b (gapStepFn z5.1, z5.2)
    let z7 := step4a (natClog z6.1, z6.2)
    let z8 := step4b (tolDistOmFn z7.1, z7.2)
    (sevenArgsFn z8.1, z8.2) =
      (sevenArgsOf x,
       (x, (stepF x, alphaF x, muF x, etaF x, localLip x (progressF x), omegaF x, rhoF x),
        (bound x, radiusN x, priceN x, rateN x, drawsN x))) := by
  intro z1 z2 z3 z4 z5 z6 z7 z8
  have hz6 : z6 = _ := pipeline_mid x
  have hz7 : z7 =
      (((natClog (drawClogArg x), rateN x, radiusN x, priceN x, mass x, x.k),
        (muF x, gapF x, localRadius x (blockProgressF x), localLip x (blockProgressF x))),
       (x, (bound x, radiusN x, priceN x, rateN x),
        (stepF x, alphaF x, muF x, etaF x, localLip x (progressF x), rhoF x, slackF x))) := by
    dsimp only [z7]
    rw [hz6]
    dsimp only
    unfold step4a
    dsimp only
  have hz8 : z8 =
      (((x.m, x.J, x.k, mass x, pricesN x + blocksN x, bound x, priceN x, blocksN x),
        (slackF x, allowanceF x, distanceF x, priceToleranceF x)),
       (x, (stepF x, alphaF x, muF x, etaF x, localLip x (progressF x), omegaF x, rhoF x),
        (bound x, radiusN x, priceN x, rateN x, drawsN x))) := by
    dsimp only [z8]
    rw [hz7]
    dsimp only
    rw [p_tol]
    unfold step4b
    dsimp only
  rw [hz8]
  dsimp only
  unfold sevenArgsOf
  rfl

private theorem pipeline_eq (x : Input) :
    let z1 := (frontFn (step1Prep x).1, (step1Prep x).2)
    let z2 := step2a3 (step2a2 (step2a1 z1))
    let z3 := step2b (etaFn z2.1, z2.2)
    let z4 := step2c (localRadLipFn z3.1, z3.2)
    let z5 := step3a (localRadLipFn z4.1, z4.2)
    let z6 := step3b (gapStepFn z5.1, z5.2)
    let z7 := step4a (natClog z6.1, z6.2)
    let z8 := step4b (tolDistOmFn z7.1, z7.2)
    let z9 := (sevenArgsFn z8.1, z8.2)
    step5b (step5a (sevenClogsFn z9.1, z9.2)) = (x, params x) := by
  intro z1 z2 z3 z4 z5 z6 z7 z8 z9
  have hz9 : z9 = _ := pipeline_seven x
  rw [hz9, sevenClogs_eq]
  unfold step5a step5b params headF gridN thresholdN
  rfl

private noncomputable def r1Prep : VerifiedRegion step1Prep := verified_action(step1Prep)
private noncomputable def r2a1 : VerifiedRegion step2a1 := verified_action(step2a1)
private noncomputable def r2a2 : VerifiedRegion step2a2 := verified_action(step2a2)
private noncomputable def r2a3 : VerifiedRegion step2a3 := verified_action(step2a3)
private noncomputable def r2b : VerifiedRegion step2b := verified_action(step2b)
private noncomputable def r2c : VerifiedRegion step2c := verified_action(step2c)
private noncomputable def r3a : VerifiedRegion step3a := verified_action(step3a)
private noncomputable def r3b : VerifiedRegion step3b := verified_action(step3b)
private noncomputable def r4a : VerifiedRegion step4a := verified_action(step4a)
private noncomputable def r4b : VerifiedRegion step4b := verified_action(step4b)
private noncomputable def r5a : VerifiedRegion step5a := verified_action(step5a)
private noncomputable def r5b : VerifiedRegion step5b := verified_action(step5b)

private noncomputable def paramsRegion : VerifiedRegion (fun x : Input => (x, params x)) :=
  let c1 := (r1Prep.thenDo (frontRegion.first Input)).thenDo r2a1
  let c2 := ((c1.thenDo r2a2).thenDo r2a3).thenDo (etaRegion.first St2e)
  let c3 := (c2.thenDo r2b).thenDo (localRadLipRegion.first St2f)
  let c4 := (c3.thenDo r2c).thenDo (localRadLipRegion.first St2g)
  let c5 := ((c4.thenDo r3a).thenDo (gapStepRegion.first St3a)).thenDo r3b
  let c6 := (c5.thenDo (clogRegion.first ((Q × Q × Q) × St3a))).thenDo r4a
  let c7 := (c6.thenDo (tolDistOmRegion.first St4a)).thenDo r4b
  let c8 := (c7.thenDo (sevenArgsRegion.first St4)).thenDo (sevenClogsRegion.first St4)
  ((c8.thenDo r5a).thenDo r5b).congr pipeline_eq

private theorem paramsRegion_cost (x : Input) :
    paramsRegion.plan.cost x =
      40 + frontRegion.plan.cost ((x.B, x.left), (x.eps.2, x.eps.1),
            1 + 1300 * x.m + dimension x) +
        clogRegion.plan.cost (drawClogArg x) +
        sevenClogsRegion.plan.cost (sevenArgsOf x) := by
  have h7 := congrArg Prod.fst (pipeline_seven x)
  have hm := congrArg Prod.fst (pipeline_mid x)
  simp only [paramsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, r1Prep, r2a1, r2a2, r2a3, r2b, r2c, r3a, r3b, r4a, r4b, r5a, r5b,
    VerifiedRegion.action_cost, etaRegion_cost, localRadLipRegion_cost, gapStepRegion_cost,
    tolDistOmRegion_cost, sevenArgsRegion_cost]
  dsimp only at h7 hm
  rw [h7, hm]
  dsimp only [step1Prep]
  omega

/-! ### Factored bit-length bounds -/

private theorem bnd_inputs (x : Input) :
    let s := x.size
    1 ≤ s ∧ Bnd s 1 x.B ∧ Bnd s 1 x.floorScale ∧ Bnd s 1 x.m ∧ Bnd s 1 x.J ∧ Bnd s 1 x.K ∧
      Bnd s 1 x.cuts ∧ Bnd s 1 x.quality ∧ Bnd s 1 x.overlap ∧ Bnd s 1 x.k ∧
      QBnd s 1 x.L ∧ QBnd s 1 x.eps := by
  refine ⟨by unfold Input.size; omega,
    Bnd.of_le_size (by omega), Bnd.of_le_size (by omega), Bnd.of_le_size (by omega),
    Bnd.of_le_size (by omega), Bnd.of_le_size (by omega), Bnd.of_le_size (by omega),
    Bnd.of_le_size (by omega), Bnd.of_le_size (by omega), Bnd.of_le_size (by omega),
    ⟨Bnd.of_le_size (by omega), Bnd.of_le_size (by omega)⟩,
    ⟨Bnd.of_le_size (by omega), Bnd.of_le_size (by omega)⟩⟩

private theorem bnd_front (x : Input) :
    let s := x.size
    Bnd s 169 (gammaDen x) ∧ QBnd s 172 (stepF x) ∧ QBnd s 9 (alphaF x) ∧
      Bnd s 4 (dimension x) ∧ Bnd s 14 (1 + 1300 * x.m + dimension x) ∧
      Bnd s 14 (logScale x) ∧ QBnd s 65 (muF x) ∧ QBnd s 600 (etaF x) := by
  intro s
  obtain ⟨hs, hB, -, hm, hJ, -, hcuts, hq, -, -, hL, heps⟩ := bnd_inputs x
  have hepsInv : QBnd s 1 (x.eps.2, x.eps.1) := ⟨heps.2, heps.1⟩
  have hgd : Bnd s 169 (gammaDen x) := by
    unfold gammaDen Input.ell
    have h := Bnd.gammaDen (l := x.left) hB
    simpa only [Nat.mul_one, natGammaDen] using h
  have h45 : QBnd s 169 (45, gammaDen x) :=
    (QBnd.pair (Bnd.const hs (by norm_num : 45 ≤ 2 ^ 6)) hgd).mono (by omega)
  have hh : QBnd s 172 (stepF x) := by
    unfold stepF
    exact h45.sqrt hs
  have hseps : QBnd s 4 (sqrtF (x.eps.2, x.eps.1)) := hepsInv.sqrt hs
  have h4q : Bnd s 4 (4 + 4 * x.quality) :=
    (Bnd.add hs (Bnd.const hs (by norm_num : 4 ≤ 2 ^ 2))
      (Bnd.mul_const hs (by norm_num : 4 ≤ 2 ^ 2) hq)).mono (by omega)
  have halpha : QBnd s 9 (alphaF x) := by
    unfold alphaF
    exact (((QBnd.ofNat h4q).mul hL).mul hseps).mono (by omega)
  have hdim : Bnd s 4 (dimension x) := by
    unfold dimension
    exact (Bnd.add hs (Bnd.add hs hm (Bnd.add hs hm hJ)) (Bnd.add hs hcuts hJ)).mono (by omega)
  have hlgArg : Bnd s 14 (1 + 1300 * x.m + dimension x) :=
    (Bnd.add hs (Bnd.add hs (Bnd.one s 1) (Bnd.mul_const hs (by norm_num : 1300 ≤ 2 ^ 11) hm))
      hdim).mono (by omega)
  have hls : Bnd s 14 (logScale x) := by
    unfold logScale
    exact (Bnd.max_ (Bnd.const hs (by norm_num : 100 ≤ 2 ^ 7)) hlgArg.clog).mono (by omega)
  have hmu : QBnd s 65 (muF x) := by
    unfold muF
    have h1 : QBnd s 14 (1, 10000) :=
      QBnd.pair (Bnd.one s 1) (Bnd.const hs (by norm_num : 10000 ≤ 2 ^ 14)) |>.mono (by omega)
    exact (h1.div (halpha.mul (QBnd.ofNat (hls.pow 3)))).mono (by omega)
  have hM0 : Bnd s 11 (dimension x + 300 * x.m) :=
    (Bnd.add hs hdim (Bnd.mul_const hs (by norm_num : 300 ≤ 2 ^ 9) hm)).mono (by omega)
  have heta : QBnd s 600 (etaF x) := by
    unfold etaF
    dsimp only
    have ht1 : QBnd s 66 (dv (muF x) (nat 2)) :=
      (hmu.div (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
    have hG : QBnd s 169 (45 * x.m, gammaDen x) :=
      (QBnd.pair (Bnd.mul_const hs (by norm_num : 45 ≤ 2 ^ 6) hm) hgd).mono (by omega)
    have ht2 : QBnd s 540
        (dv (45 * x.m, gammaDen x)
          (mul (mul (mul (nat 20) (alphaF x)) (mul (stepF x) (stepF x)))
            (nat (dimension x + 300 * x.m)))) :=
      (hG.div ((((QBnd.ofNat (Bnd.const hs (by norm_num : 20 ≤ 2 ^ 5))).mul halpha).mul
        (hh.mul hh)).mul (QBnd.ofNat hM0))).mono (by omega)
    have ht3 : QBnd s 76 (dv (muF x) (nat (dimension x + 300 * x.m))) :=
      (hmu.div (QBnd.ofNat hM0)).mono (by omega)
    have ht4 : QBnd s 570
        (dv (dv (mul (nat x.m) (stepF x)) (nat 2))
          (mul (mul (mul (nat 8) (alphaF x)) (stepF x))
            (add (nat (3 * x.m)) (mul (stepF x) (nat (1300 * x.m * logScale x)))))) := by
      have hnum : QBnd s 174 (dv (mul (nat x.m) (stepF x)) (nat 2)) :=
        (((QBnd.ofNat hm).mul hh).div
          (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
      have h13 : Bnd s 26 (1300 * x.m * logScale x) :=
        ((Bnd.mul_const hs (by norm_num : 1300 ≤ 2 ^ 11) hm).mul hls).mono (by omega)
      have hsum : QBnd s 202
          (add (nat (3 * x.m)) (mul (stepF x) (nat (1300 * x.m * logScale x)))) :=
        (QBnd.add hs (QBnd.ofNat (Bnd.mul_const hs (by norm_num : 3 ≤ 2 ^ 2) hm))
          (hh.mul (QBnd.ofNat h13))).mono (by omega)
      have hden : QBnd s 390
          (mul (mul (mul (nat 8) (alphaF x)) (stepF x))
            (add (nat (3 * x.m)) (mul (stepF x) (nat (1300 * x.m * logScale x))))) :=
        ((((QBnd.ofNat (Bnd.const hs (by norm_num : 8 ≤ 2 ^ 3))).mul halpha).mul hh).mul
          hsum).mono (by omega)
      exact (hnum.div hden).mono (by omega)
    have ht5 : QBnd s 25
        (dv (1, 1000000) (mul (nat (4 + 4 * x.quality)) x.L)) :=
      ((QBnd.pair (Bnd.one s 1) (Bnd.const hs (by norm_num : 1000000 ≤ 2 ^ 20))).div
        ((QBnd.ofNat h4q).mul hL)).mono (by omega)
    exact (ht1.min (ht2.min (ht3.min (ht4.min ht5)))).mono (by omega)
  exact ⟨hgd, hh, halpha, hdim, hlgArg, hls, hmu, heta⟩

private theorem bnd_mid (x : Input) :
    let s := x.size
    Bnd s 3 (mass x) ∧ Bnd s 29 (bound x) ∧ Bnd s 42 (radiusN x) ∧ Bnd s 44 (priceN x) ∧
      Bnd s 53 (rateN x) ∧ QBnd s 1710 (localLip x (progressF x)) ∧
      QBnd s 680 (localRadius x (blockProgressF x)) ∧
      QBnd s 2030 (localLip x (blockProgressF x)) ∧
      QBnd s 681 (rhoF x) ∧ QBnd s 2316 (slackF x) ∧ QBnd s 4680 (gapF x) ∧
      QBnd s 4720 (drawClogArg x) ∧ Bnd s 4845 (drawsN x) := by
  intro s
  obtain ⟨hs, -, -, hm, -, -, -, -, hov, hk, hL, heps⟩ := bnd_inputs x
  obtain ⟨-, hh, halpha, hdim, -, hls, hmu, heta⟩ := bnd_front x
  have hmass : Bnd s 3 (mass x) :=
    (Bnd.add hs (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hov) (Bnd.one s 1)).mono (by omega)
  have hU : Bnd s 29 (bound x) := by
    unfold bound
    have h1200 : Bnd s 26 (1200 * x.m * logScale x) :=
      ((Bnd.mul_const hs (by norm_num : 1200 ≤ 2 ^ 11) hm).mul hls).mono (by omega)
    have h9 : Bnd s 8 (9 * x.m * mass x) :=
      ((Bnd.mul_const hs (by norm_num : 9 ≤ 2 ^ 4) hm).mul hmass).mono (by omega)
    have h12 : Bnd s 5 (12 * x.m) :=
      (Bnd.mul_const hs (by norm_num : 12 ≤ 2 ^ 4) hm).mono (by omega)
    exact (Bnd.add hs (Bnd.add hs (Bnd.add hs hdim h1200) h9) h12).mono (by omega)
  have hR : Bnd s 42 (radiusN x) := by
    unfold radiusN
    have h260 : Bnd s 38 (260 * bound x) :=
      (Bnd.mul_const hs (by norm_num : 260 ≤ 2 ^ 9) hU).mono (by omega)
    exact (Bnd.mul_const hs (by norm_num : 7 ≤ 2 ^ 3) (Bnd.add hs hU h260)).mono (by omega)
  have hY : Bnd s 44 (priceN x) :=
    (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) (Bnd.add hs (Bnd.one s 1) hR)).mono (by omega)
  have hrt : Bnd s 53 (rateN x) := by
    unfold rateN
    have h300 : Bnd s 13 (300 * (mass x * x.k)) :=
      (Bnd.mul_const hs (by norm_num : 300 ≤ 2 ^ 9) (hmass.mul hk)).mono (by omega)
    have h800 : Bnd s 14 (800 + 300 * (mass x * x.k)) :=
      (Bnd.add hs (Bnd.const hs (by norm_num : 800 ≤ 2 ^ 10)) h300).mono (by omega)
    exact ((Bnd.mul_const hs (by norm_num : 200 ≤ 2 ^ 8) h800).mul hU).mono (by omega)
  have hbase : QBnd s 10 (baseCostF x) :=
    ((QBnd.ofNat (Bnd.mul_const hs (by norm_num : 200 ≤ 2 ^ 8) hm)).div heps).mono (by omega)
  have hrad : ∀ {c : ℕ} {B : Q}, QBnd s c B → QBnd s (c + 181) (localRadius x B) := by
    intro c B hB0
    unfold localRadius
    have h2 : QBnd s (c + 2) (add B (nat 2)) :=
      (QBnd.add hs hB0 (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
    have hd : QBnd s (c + 180) (mul (mul (mul (nat 24) x.L) (stepF x)) (add B (nat 2))) :=
      ((((QBnd.ofNat (Bnd.const hs (by norm_num : 24 ≤ 2 ^ 5))).mul hL).mul hh).mul h2).mono
        (by omega)
    exact ((QBnd.ofNat (Bnd.one s 1)).div hd).mono (by omega)
  have hlip : ∀ {c : ℕ} {B : Q}, QBnd s c B → QBnd s (4 * c + 50) (localLip x B) := by
    intro c B hB0
    unfold localLip
    dsimp only
    have hB2 : QBnd s (c + 2) (add B (nat 2)) :=
      (QBnd.add hs hB0 (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
    have h5L : QBnd s 4 (mul (nat 5) x.L) :=
      ((QBnd.ofNat (Bnd.const hs (by norm_num : 5 ≤ 2 ^ 3))).mul hL).mono (by omega)
    have hG : QBnd s (2 * c + 19)
        (add B (mul (add (nat 1) (mul (add B (nat 2)) (mul (nat 5) x.L))) (baseCostF x))) :=
      (QBnd.add hs hB0
        (((QBnd.add hs (QBnd.ofNat (Bnd.one s 1)) (hB2.mul h5L)).mul hbase))).mono (by omega)
    have hmod : QBnd s (2 * c + 35)
        (add (nat (2 * (x.m + 1)))
          (mul (mul (nat 576) (mul x.L x.L))
            (add B (mul (add (nat 1) (mul (add B (nat 2)) (mul (nat 5) x.L))) (baseCostF x))))) :=
      (QBnd.add hs
        (QBnd.ofNat (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) (Bnd.add hs hm (Bnd.one s 1))))
        (((QBnd.ofNat (Bnd.const hs (by norm_num : 576 ≤ 2 ^ 10))).mul (hL.mul hL)).mul hG)).mono
        (by omega)
    exact ((hmod.mul (hB2.mul hB2)).div halpha).mono (by omega)
  have hprog : QBnd s 415 (progressF x) := by
    unfold progressF
    exact ((halpha.mul (hh.mul hh)).mul
      (QBnd.ofNat (Bnd.mul_const hs (by norm_num : 3 ≤ 2 ^ 2) (hU.pow 2)))).mono (by omega)
  have hbp : QBnd s 495 (blockProgressF x) := by
    unfold blockProgressF
    have hcoef : Bnd s 56 (2 * rateN x + mass x + 2) :=
      (Bnd.add hs (Bnd.add hs (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hrt) hmass)
        (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1))).mono (by omega)
    exact ((halpha.mul (hh.mul hh)).mul
      (QBnd.ofNat (hcoef.mul (hR.pow 2)))).mono (by omega)
  have hcRad : QBnd s 600 (localRadius x (progressF x)) := (hrad hprog).mono (by omega)
  have hcLip : QBnd s 1710 (localLip x (progressF x)) := (hlip hprog).mono (by omega)
  have hbRad : QBnd s 680 (localRadius x (blockProgressF x)) := (hrad hbp).mono (by omega)
  have hbLip : QBnd s 2030 (localLip x (blockProgressF x)) := (hlip hbp).mono (by omega)
  have hrho : QBnd s 681 (rhoF x) :=
    (hbRad.div (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
  have hv : QBnd s 1716 (add (add (nat 2) (localLip x (progressF x))) (nat (mass x))) :=
    (QBnd.add hs (QBnd.add hs (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1))) hcLip)
      (QBnd.ofNat hmass)).mono (by omega)
  have hslack : QBnd s 2316 (slackF x) := (heta.div hv).mono (by omega)
  have hgap : QBnd s 4680 (gapF x) := by
    unfold gapF
    dsimp only
    have hd : QBnd s 2316 (mn (localRadius x (progressF x)) (slackF x)) :=
      (hcRad.min hslack).mono (by omega)
    have h2Y : Bnd s 46 (2 * (1 + priceN x)) :=
      (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) (Bnd.add hs (Bnd.one s 1) hY)).mono (by omega)
    exact ((QBnd.ofNat (Bnd.one s 1)).min ((hd.mul hd).div (QBnd.ofNat h2Y))).mono (by omega)
  have hdrawArg : QBnd s 4720 (drawClogArg x) := by
    unfold drawClogArg
    have h32 : QBnd s 4685 (dv (gapF x) (nat 32)) :=
      (hgap.div (QBnd.ofNat (Bnd.const hs (by norm_num : 32 ≤ 2 ^ 5)))).mono (by omega)
    exact ((QBnd.ofNat hU).div h32).mono (by omega)
  have hK : Bnd s 4845 (drawsN x) := by
    unfold drawsN
    have hc1 : Bnd s 119 (ceilF (dv (nat (rateN x)) (muF x))) :=
      (((QBnd.ofNat hrt).div hmu).ceil hs).mono (by omega)
    have hc2 : Bnd s 4721 (clogF (drawClogArg x)) := (hdrawArg.clog hs).mono (by omega)
    exact (hc1.mul hc2).mono (by omega)
  exact ⟨hmass, hU, hR, hY, hrt, hcLip, hbRad, hbLip, hrho, hslack, hgap, hdrawArg, hK⟩

private theorem bnd_back (x : Input) :
    let s := x.size
    let q := sevenArgsOf x
    QBnd s 11765 (omegaF x) ∧
      QBnd s 11725 q.1 ∧ QBnd s 11725 q.2.1 ∧
      QBnd s 11725 q.2.2.1.1.1 ∧ QBnd s 11725 q.2.2.1.1.2 ∧
      QBnd s 11725 q.2.2.1.2.1 ∧ QBnd s 11725 q.2.2.1.2.2 ∧
      QBnd s 11725 q.2.2.2 := by
  intro s q
  obtain ⟨hs, -, -, hm, hJ, hK0, hcuts, -, -, hk, -, -⟩ := bnd_inputs x
  obtain ⟨hmass, hU, hR, hY, -, -, hbRad, hbLip, -, hslack, hgap, -, hK⟩ := bnd_mid x
  have hall : QBnd s 9535 (allowanceF x) := by
    unfold allowanceF
    have h64 : Bnd s 4852 (64 * (drawsN x + 1)) :=
      (Bnd.mul_const hs (by norm_num : 64 ≤ 2 ^ 6) (Bnd.add hs hK (Bnd.one s 1))).mono (by omega)
    exact (hgap.div (QBnd.ofNat h64)).mono (by omega)
  have hprices : Bnd s 2 (pricesN x) := (Bnd.add hs hcuts hJ).mono (by omega)
  have hblocks : Bnd s 3 (blocksN x) := (Bnd.add hs hm (Bnd.add hs hm hK0)).mono (by omega)
  have hpb : Bnd s 4 (pricesN x + blocksN x) := (Bnd.add hs hprices hblocks).mono (by omega)
  have hu2 : Bnd s 80 ((2048 * bound x) ^ 2) :=
    ((Bnd.mul_const hs (by norm_num : 2048 ≤ 2 ^ 11) hU).pow 2).mono (by omega)
  have htol : QBnd s 9685 (toleranceF x) := by
    unfold toleranceF
    dsimp only
    have h1 : Bnd s 96 (1 + 4 * priceN x * (1 + (1 + priceN x) * mass x)) :=
      (Bnd.add hs (Bnd.one s 1)
        ((Bnd.mul_const hs (by norm_num : 4 ≤ 2 ^ 2) hY).mul
          (Bnd.add hs (Bnd.one s 1) ((Bnd.add hs (Bnd.one s 1) hY).mul hmass)))).mono (by omega)
    have h2 : Bnd s 44 ((1 + radiusN x) * max 1 x.k) :=
      ((Bnd.add hs (Bnd.one s 1) hR).mul (Bnd.max_ (Bnd.one s 1) hk)).mono (by omega)
    exact ((hall.div (QBnd.ofNat h1)).div (QBnd.ofNat h2)).mono (by omega)
  have hdist : QBnd s 11720 (distanceF x) := by
    unfold distanceF
    have h1b : QBnd s 2032 (add (nat 1) (localLip x (blockProgressF x))) :=
      (QBnd.add hs (QBnd.ofNat (Bnd.one s 1)) hbLip).mono (by omega)
    exact (hbRad.min (htol.div h1b)).mono (by omega)
  have hom : QBnd s 11765 (omegaF x) := by
    unfold omegaF
    have h2Rk : Bnd s 45 (2 * (1 + radiusN x) * x.k) :=
      ((Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) (Bnd.add hs (Bnd.one s 1) hR)).mul hk).mono
        (by omega)
    exact (hdist.div (QBnd.ofNat h2Rk)).mono (by omega)
  have hM : Bnd s 38 (max (260 * bound x) (blocksN x)) :=
    (Bnd.max_ (Bnd.mul_const hs (by norm_num : 260 ≤ 2 ^ 9) hU) hblocks).mono (by omega)
  have hpt : QBnd s 9585 (priceToleranceF x) := by
    unfold priceToleranceF
    have h4Y : Bnd s 47 (4 * (priceN x + 1)) :=
      (Bnd.mul_const hs (by norm_num : 4 ≤ 2 ^ 2) (Bnd.add hs hY (Bnd.one s 1))).mono (by omega)
    exact ((QBnd.ofNat (Bnd.one s 1)).min (hall.div (QBnd.ofNat h4Y))).mono (by omega)
  have hhalf : QBnd s 2320 (dv (slackF x) (nat 2)) :=
    (hslack.div (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
  have h0 : QBnd s 11725 q.1 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    have h4km : Bnd s 7 (4 * (x.k * mass x + 2)) :=
      (Bnd.mul_const hs (by norm_num : 4 ≤ 2 ^ 2)
        (Bnd.add hs (hk.mul hmass) (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)))).mono (by omega)
    exact ((QBnd.ofNat ((h4km.mul hpb).mul hu2)).div hall).mono (by omega)
  have h1 : QBnd s 11725 q.2.1 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    exact ((QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1))).div hdist).mono (by omega)
  have h2 : QBnd s 11725 q.2.2.1.1.1 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    have hm4 : Bnd s 163 (1024 * max (260 * bound x) (blocksN x) ^ 4 + 1) :=
      (Bnd.add hs (Bnd.mul_const hs (by norm_num : 1024 ≤ 2 ^ 10) (hM.pow 4)) (Bnd.one s 1)).mono
        (by omega)
    have h2u : Bnd s 85 ((pricesN x + blocksN x) * (2 * (2048 * bound x) ^ 2)) :=
      (hpb.mul (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hu2)).mono (by omega)
    exact ((QBnd.ofNat (hm4.mul h2u)).div hall).mono (by omega)
  have h3 : QBnd s 11725 q.2.2.1.1.2 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    have hnum : Bnd s 250 (8192 * (1 + priceN x) * max (260 * bound x) (blocksN x) ^ 5) :=
      (((Bnd.mul_const hs (by norm_num : 8192 ≤ 2 ^ 13)
        (Bnd.add hs (Bnd.one s 1) hY)).mul (hM.pow 5))).mono (by omega)
    exact ((QBnd.ofNat hnum).div hpt).mono (by omega)
  have h4 : QBnd s 11725 q.2.2.1.2.1 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    exact ((QBnd.ofNat (Bnd.mul_const hs (by norm_num : 6 ≤ 2 ^ 3) hM)).div hhalf).mono (by omega)
  have h5 : QBnd s 11725 q.2.2.1.2.2 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    exact ((QBnd.ofNat (Bnd.mul_const hs (by norm_num : 10 ≤ 2 ^ 4) hM)).div hhalf).mono (by omega)
  have h6 : QBnd s 11725 q.2.2.2 := by
    dsimp only [q, sevenArgsOf, sevenArgsFn]
    have hnum : Bnd s 165
        (1 + 1024 * max (260 * bound x) (blocksN x) ^ 4 + 2 * priceN x * (x.m + (x.m + x.J))) :=
      (Bnd.add hs
        (Bnd.add hs (Bnd.one s 1) (Bnd.mul_const hs (by norm_num : 1024 ≤ 2 ^ 10) (hM.pow 4)))
        ((Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hY).mul
          (Bnd.add hs hm (Bnd.add hs hm hJ)))).mono (by omega)
    have hden1 : QBnd s 100 (1, 4 * (16 * (2 * priceN x) ^ 2)) :=
      (QBnd.pair (Bnd.one s 1)
        (Bnd.mul_const hs (by norm_num : 4 ≤ 2 ^ 2)
          (Bnd.mul_const hs (by norm_num : 16 ≤ 2 ^ 4)
            ((Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hY).pow 2)))).mono (by omega)
    have hden2 : QBnd s 9735
        (dv (priceToleranceF x) (nat ((x.k * mass x + 1) * (256 * priceN x ^ 3)))) :=
      (hpt.div (QBnd.ofNat ((Bnd.add hs (hk.mul hmass) (Bnd.one s 1)).mul
        (Bnd.mul_const hs (by norm_num : 256 ≤ 2 ^ 8) (hY.pow 3))))).mono (by omega)
    have hctol : QBnd s 9735 _ := ((QBnd.ofNat (Bnd.one s 1)).min (hden1.min hden2)).mono (by omega)
    exact ((QBnd.ofNat hnum).div hctol).mono (by omega)
  exact ⟨hom, h0, h1, h2, h3, h4, h5, h6⟩

/-- **The compiled parameters.** One region and fixed constants. Its cost is a power of the
input measure, which is linear in `log R` and `floor` and logarithmic in everything else.
Every output word has a number of bits linear in that measure, so it fits a constant number
of `log R`-bit words. -/
theorem params_region :
    ∃ (region : VerifiedRegion (fun x : Input => (x, params x))) (A e : ℕ),
      ∀ x : Input,
        region.plan.cost x ≤ A * x.size ^ e ∧
        let y := params x
        let z := y.head
        ∀ a ∈ [y.n, z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
          z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2,
          y.h.1.1, y.h.2, y.alpha.1.1, y.alpha.2, y.radius.1.1, y.radius.2,
          y.omega.1.1, y.omega.2, y.rho.1.1, y.rho.2, y.mu.1, y.mu.2,
          y.stepH.1, y.stepH.2, y.stepAlpha.1, y.stepAlpha.2], a ≤ 2 ^ (A * x.size) := by
  refine ⟨paramsRegion, 350000, 1, fun x => ?_⟩
  set s := x.size
  obtain ⟨hs, hB, hfl, -, -, -, -, -, -, -, -, heps⟩ := bnd_inputs x
  obtain ⟨-, hh, halpha, -, hlgArg, -, hmu, heta⟩ := bnd_front x
  obtain ⟨hmass, hU, hR, hY, hrt, hcLip, -, -, hrho, -, -, hdrawArg, hK⟩ := bnd_mid x
  obtain ⟨hom, h7_0, h7_1, h7_2, h7_3, h7_4, h7_5, h7_6⟩ := bnd_back x
  have hepsInv : QBnd s 1 (x.eps.2, x.eps.1) := ⟨heps.2, heps.1⟩
  constructor
  · rw [paramsRegion_cost, pow_one]
    have hc1 := frontRegion_cost_le
      (z := ((x.B, x.left), (x.eps.2, x.eps.1), 1 + 1300 * x.m + dimension x))
      hs hB hepsInv hlgArg
    have hc2 := clogRegion_cost_le hs hdrawArg
    have hc3 := sevenClogsRegion_cost_le hs h7_0 h7_1 h7_2 h7_3 h7_4 h7_5 h7_6
    nlinarith
  · have hbits_eq : bitsN x = natClog (sevenArgsOf x).1 :=
      (congrArg (fun z => z.1.1) (sevenClogs_eq x)).symm
    have hpowB_eq : 2 ^ bitsN x = 2 ^ natClog (sevenArgsOf x).1 :=
      congrArg (2 ^ ·) hbits_eq
    have hbits : Bnd s 11726 (bitsN x) := by
      rw [hbits_eq]
      exact (h7_0.clog hs).mono (by omega)
    have hpowB : Bnd s 11728 (2 ^ bitsN x) := by
      rw [hpowB_eq]
      exact (h7_0.pow_clog hs).mono (by omega)
    have hdenPow : Bnd s 11728 (2 ^ denominatorBits x) := by
      have heq : 2 ^ denominatorBits x =
          max (max (2 ^ natClog (sevenArgsOf x).2.1) (quadPowClogFn (sevenArgsOf x).2.2.1))
            (2 ^ natClog (sevenArgsOf x).2.2.2) :=
        (congrArg Prod.snd (sevenClogs_eq x)).symm
      rw [heq]
      unfold quadPowClogFn pairPowClogFn
      exact (Bnd.max_
        (Bnd.max_ (h7_1.pow_clog hs)
          (Bnd.max_ (Bnd.max_ (h7_2.pow_clog hs) (h7_3.pow_clog hs))
            (Bnd.max_ (h7_4.pow_clog hs) (h7_5.pow_clog hs))))
        (h7_6.pow_clog hs)).mono (by omega)
    have hgrid : Bnd s 11729 (gridN x) := by
      unfold gridN
      exact (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) (Bnd.max_ hfl hdenPow)).mono (by omega)
    have hv : QBnd s 1716 (add (add (nat 2) (localLip x (progressF x))) (nat (mass x))) :=
      (QBnd.add hs (QBnd.add hs (QBnd.ofNat (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1))) hcLip)
        (QBnd.ofNat hmass)).mono (by omega)
    have hth : Bnd s 14050 (thresholdN x) := by
      unfold thresholdN
      dsimp only
      have hv2 : QBnd s 1717
          (2 * (add (add (nat 2) (localLip x (progressF x))) (nat (mass x))).1 -
              (add (add (nat 2) (localLip x (progressF x))) (nat (mass x))).2,
           2 * (add (add (nat 2) (localLip x (progressF x))) (nat (mass x))).1) :=
        (QBnd.pair (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hv.1).sub
          (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hv.1)).mono (by omega)
      exact (QBnd.scaleFloor hgrid (heta.mul hv2)).mono (by omega)
    have hz1 : Bnd s 23520 (gridN x * gridN x * rateN x) :=
      ((hgrid.mul hgrid).mul hrt).mono (by omega)
    have hz2 : Bnd s 11770 (gridN x * (260 * bound x)) :=
      (hgrid.mul (Bnd.mul_const hs (by norm_num : 260 ≤ 2 ^ 9) hU)).mono (by omega)
    have hz3 : Bnd s 4850 (8 * drawsN x / x.k) :=
      (Bnd.mul_const hs (by norm_num : 8 ≤ 2 ^ 3) hK).div.mono (by omega)
    have hz8 : Bnd s 46 (2 * (1 + priceN x)) :=
      (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) (Bnd.add hs (Bnd.one s 1) hY)).mono (by omega)
    dsimp only
    intro a ha
    simp only [params, headF, Output.n, Output.head, Output.h, Output.alpha, Output.radius,
      Output.omega, Output.rho, Output.mu, Output.stepH, Output.stepAlpha, ratio,
      NatFraction.ofNat, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hgrid.mono (by omega)
    · exact hz1.mono (by omega)
    · exact hz2.mono (by omega)
    · exact hz3.mono (by omega)
    · exact hth.mono (by omega)
    · exact hK.mono (by omega)
    · exact hbits.mono (by omega)
    · exact hpowB.mono (by omega)
    · exact hz8.mono (by omega)
    · exact hh.1.mono (by omega)
    · exact hh.2.mono (by omega)
    · exact halpha.1.mono (by omega)
    · exact halpha.2.mono (by omega)
    · exact hR.mono (by omega)
    · exact Bnd.one s 350000
    · exact hom.1.mono (by omega)
    · exact hom.2.mono (by omega)
    · exact hrho.1.mono (by omega)
    · exact hrho.2.mono (by omega)
    · exact hmu.1.mono (by omega)
    · exact hmu.2.mono (by omega)
    · exact hh.1.mono (by omega)
    · exact hh.2.mono (by omega)
    · exact halpha.1.mono (by omega)
    · exact halpha.2.mono (by omega)

end BlockFlow.Word.Params
