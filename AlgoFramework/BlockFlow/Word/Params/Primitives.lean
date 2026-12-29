import Engine.NatFraction
import Engine.Library.PublicPowerRegion
import MachineKit.VerifiedRegionWork
import Mathlib.Tactic

/-!
# WP4e primitives: reusable compiled arithmetic regions and bit-length bounds

Provides:
* Pre-compiled `VerifiedRegion`s for `clog`, `(clog, 2 ^ clog)`, `2 ^ clog`, `sqrtF`,
  and the capped `gammaDen` power, built from `Engine.Library.ceilLogRegion`,
  `Engine.Library.cappedDyadicRegion` and `verified_action`.
* Exact cost equations for each primitive region.
* A lightweight bit-length algebra (`Bnd`, `QBnd`) proving `v ≤ 2 ^ (c * s)` and
  `v.log2 ≤ c * s` uniformly across `Nat`, `NatFraction.Parts`, `clog`, `sqrt`, and `cappedPower`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace BlockFlow.Word.Params.Primitives

open Engine Engine.Library MachineKit.Control

/-! ## Pure arithmetic helpers -/

/-- `b ^ 169` by repeated squaring (`169 = 128 + 32 + 8 + 1`), for one-step `verified_action`. -/
def pow169 (b : ℕ) : ℕ :=
  let b2 := b * b
  let b4 := b2 * b2
  let b8 := b4 * b4
  let b16 := b8 * b8
  let b32 := b16 * b16
  let b64 := b32 * b32
  let b128 := b64 * b64
  b128 * b32 * b8 * b

theorem pow169_eq (b : ℕ) : pow169 b = b ^ 169 := by
  unfold pow169
  ring

/-- Ceiling of an unreduced natural fraction. -/
def natCeil (p : ℕ × ℕ) : ℕ := NatFraction.scaleCeil 1 p

/-- Ceiling binary logarithm of an unreduced natural fraction. -/
def natClog (p : ℕ × ℕ) : ℕ := Nat.clog 2 (natCeil p)

/-- Dyadic upper square root of an unreduced natural fraction. -/
def natSqrt (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 ≤ p.1 then (2 ^ ((natClog p + 1) / 2), 1)
  else (2, 2 ^ ((natClog (p.2, p.1) + 1) / 2))

/-- Capped power `min (max 1 (B ^ 169)) (2 ^ (169 * clog 2 B - left))`. -/
def natGammaDen (p : ℕ × ℕ) : ℕ :=
  cappedPower (169 * Nat.clog 2 p.1 - p.2) (max 1 (p.1 ^ 169))

theorem half_clog_pow_le (n : ℕ) : 2 ^ ((Nat.clog 2 n + 1) / 2) ≤ 2 * n + 1 := by
  have hcap : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := treeDimensions_capacity n
  by_cases h0 : Nat.clog 2 n = 0
  · simp [h0]
  · have hle : (Nat.clog 2 n + 1) / 2 ≤ Nat.clog 2 n := by omega
    exact (Nat.pow_le_pow_right (by norm_num) hle).trans hcap

/-! ## Reusable compiled regions -/

noncomputable def clogRegion : VerifiedRegion natClog :=
  ((verified_action(natCeil)).thenDo ceilLogRegion).congr (fun _ => rfl)

theorem clogRegion_cost (p : ℕ × ℕ) :
    clogRegion.plan.cost p = 2 * (natCeil p).log2 + 7 := by
  simp only [clogRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, ceilLogRegion, VerifiedRegion.ofBound_cost, ceilLogWork]
  omega

noncomputable def clogPowRegion : VerifiedRegion (fun p : ℕ × ℕ => (natClog p, 2 ^ natClog p)) := by
  let s1 : VerifiedRegion (fun p : ℕ × ℕ => (natCeil p, natCeil p)) :=
    verified_action(fun p : ℕ × ℕ => let n := natCeil p; (n, n))
  let s2 := ceilLogRegion.first ℕ
  let s3 : VerifiedRegion (fun z : ℕ × ℕ => ((z.1, 2 * z.2 + 1), z.1)) :=
    verified_action(fun z : ℕ × ℕ => ((z.1, 2 * z.2 + 1), z.1))
  let s4 := cappedDyadicRegion.first ℕ
  let s5 : VerifiedRegion (fun z : ℕ × ℕ => (z.2, z.1)) :=
    verified_action(fun z : ℕ × ℕ => (z.2, z.1))
  refine ((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).congr ?_
  intro p
  dsimp only [natClog]
  rw [cappedPower_of_le (treeDimensions_capacity (natCeil p))]

theorem clogPowRegion_cost (p : ℕ × ℕ) :
    clogPowRegion.plan.cost p =
      2 * (natCeil p).log2 + 2 * (2 * natCeil p + 1).log2 + 14 := by
  simp only [clogPowRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion, cappedDyadicRegion,
    VerifiedRegion.ofBound_cost, ceilLogWork, cappedDyadicWork]
  omega

noncomputable def powClogRegion : VerifiedRegion (fun p : ℕ × ℕ => 2 ^ natClog p) :=
  (clogPowRegion.thenDo (verified_action(fun z : ℕ × ℕ => z.2))).congr (fun _ => rfl)

theorem powClogRegion_cost (p : ℕ × ℕ) :
    powClogRegion.plan.cost p =
      2 * (natCeil p).log2 + 2 * (2 * natCeil p + 1).log2 + 15 := by
  simp only [powClogRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost, clogPowRegion_cost]

/-- Auxiliary operand for `natSqrt`: the `≥ 1` orientation of `p`. -/
def sqrtArg (p : ℕ × ℕ) : ℕ × ℕ := if p.2 ≤ p.1 then p else (p.2, p.1)

noncomputable def sqrtRegion : VerifiedRegion natSqrt := by
  let s1 : VerifiedRegion (fun p : ℕ × ℕ =>
      (natCeil (sqrtArg p), (natCeil (sqrtArg p), if p.2 ≤ p.1 then 1 else 0))) :=
    verified_action(fun p : ℕ × ℕ =>
      let q := if p.2 ≤ p.1 then p else (p.2, p.1)
      let n := natCeil q
      (n, (n, if p.2 ≤ p.1 then 1 else 0)))
  let s2 := ceilLogRegion.first (ℕ × ℕ)
  let s3 : VerifiedRegion (fun z : ℕ × (ℕ × ℕ) => (((z.1 + 1) / 2, 2 * z.2.1 + 1), z.2.2)) :=
    verified_action(fun z : ℕ × (ℕ × ℕ) => (((z.1 + 1) / 2, 2 * z.2.1 + 1), z.2.2))
  let s4 := cappedDyadicRegion.first ℕ
  let s5 : VerifiedRegion (fun z : ℕ × ℕ => if z.2 = 1 then (z.1, 1) else (2, z.1)) :=
    verified_action(fun z : ℕ × ℕ => if z.2 = 1 then (z.1, 1) else (2, z.1))
  refine ((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).congr ?_
  intro p
  dsimp only [natSqrt, natClog, sqrtArg]
  by_cases h : p.2 ≤ p.1
  · simp only [if_pos h, ↓reduceIte]
    rw [cappedPower_of_le (half_clog_pow_le (natCeil p))]
  · simp only [if_neg h, zero_ne_one, ↓reduceIte]
    rw [cappedPower_of_le (half_clog_pow_le (natCeil (p.2, p.1)))]

theorem sqrtRegion_cost (p : ℕ × ℕ) :
    sqrtRegion.plan.cost p =
      2 * (natCeil (sqrtArg p)).log2 + 2 * (2 * natCeil (sqrtArg p) + 1).log2 + 14 := by
  simp only [sqrtRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion, cappedDyadicRegion,
    VerifiedRegion.ofBound_cost, ceilLogWork, cappedDyadicWork]
  omega

noncomputable def gammaDenRegion : VerifiedRegion natGammaDen := by
  let s1 : VerifiedRegion (fun p : ℕ × ℕ => (p.1, (p.1, p.2))) :=
    verified_action(fun p : ℕ × ℕ => (p.1, (p.1, p.2)))
  let s2 := ceilLogRegion.first (ℕ × ℕ)
  let s3 : VerifiedRegion (fun z : ℕ × (ℕ × ℕ) =>
      (169 * z.1 - z.2.2, max 1 (pow169 z.2.1))) :=
    verified_action(fun z : ℕ × (ℕ × ℕ) =>
      (169 * z.1 - z.2.2, max 1 (pow169 z.2.1)))
  let s4 := cappedDyadicRegion
  refine (((s1.thenDo s2).thenDo s3).thenDo s4).congr ?_
  intro p
  dsimp only [natGammaDen]
  rw [pow169_eq]

theorem gammaDenRegion_cost (p : ℕ × ℕ) :
    gammaDenRegion.plan.cost p =
      2 * p.1.log2 + 2 * (max 1 (p.1 ^ 169)).log2 + 13 := by
  simp only [gammaDenRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion, cappedDyadicRegion,
    VerifiedRegion.ofBound_cost, ceilLogWork, cappedDyadicWork, pow169_eq]
  omega

/-! ## Bit-length bound algebra -/

/-- `a ≤ 2 ^ (c * s)`. -/
def Bnd (s c a : ℕ) : Prop := a ≤ 2 ^ (c * s)

/-- Both components of a fraction pair satisfy `≤ 2 ^ (c * s)`. -/
def QBnd (s c : ℕ) (p : ℕ × ℕ) : Prop := Bnd s c p.1 ∧ Bnd s c p.2

namespace Bnd

theorem mono {s c₁ c₂ a : ℕ} (hle : c₁ ≤ c₂) (ha : Bnd s c₁ a) : Bnd s c₂ a :=
  ha.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s hle))

theorem const {s : ℕ} (hs : 1 ≤ s) {n c : ℕ} (h : n ≤ 2 ^ c) : Bnd s c n :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right c hs))

theorem zero (s c : ℕ) : Bnd s c 0 := Nat.zero_le _

theorem one (s c : ℕ) : Bnd s c 1 := Nat.one_le_two_pow

theorem of_le_size {S a : ℕ} (ha : a ≤ S) : Bnd (Nat.size S + 1) 1 a := by
  unfold Bnd
  rw [one_mul]
  have hlt : S < 2 ^ Nat.size S := Nat.lt_size_self S
  have hpow : 2 ^ Nat.size S ≤ 2 ^ (Nat.size S + 1) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  omega

theorem add {s c₁ c₂ a b : ℕ} (hs : 1 ≤ s) (ha : Bnd s c₁ a) (hb : Bnd s c₂ b) :
    Bnd s (max c₁ c₂ + 1) (a + b) := by
  unfold Bnd at *
  have ha' : a ≤ 2 ^ (max c₁ c₂ * s) :=
    ha.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s (le_max_left _ _)))
  have hb' : b ≤ 2 ^ (max c₁ c₂ * s) :=
    hb.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s (le_max_right _ _)))
  calc a + b ≤ 2 ^ (max c₁ c₂ * s) + 2 ^ (max c₁ c₂ * s) := Nat.add_le_add ha' hb'
    _ = 2 ^ (max c₁ c₂ * s + 1) := by rw [Nat.pow_succ, Nat.mul_two]
    _ ≤ 2 ^ ((max c₁ c₂ + 1) * s) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem mul {s c₁ c₂ a b : ℕ} (ha : Bnd s c₁ a) (hb : Bnd s c₂ b) :
    Bnd s (c₁ + c₂) (a * b) := by
  unfold Bnd at *
  calc a * b ≤ 2 ^ (c₁ * s) * 2 ^ (c₂ * s) := Nat.mul_le_mul ha hb
    _ = 2 ^ ((c₁ + c₂) * s) := by rw [← Nat.pow_add, Nat.add_mul]

theorem mul_const {s c k n a : ℕ} (hs : 1 ≤ s) (hk : n ≤ 2 ^ k) (ha : Bnd s c a) :
    Bnd s (k + c) (n * a) :=
  mul (const hs hk) ha

theorem div {s c a b : ℕ} (ha : Bnd s c a) : Bnd s c (a / b) :=
  (Nat.div_le_self a b).trans ha

theorem sub {s c a b : ℕ} (ha : Bnd s c a) : Bnd s c (a - b) :=
  (Nat.sub_le a b).trans ha

theorem max_ {s c₁ c₂ a b : ℕ} (ha : Bnd s c₁ a) (hb : Bnd s c₂ b) :
    Bnd s (max c₁ c₂) (max a b) :=
  max_le (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))

theorem min_left {s c a b : ℕ} (ha : Bnd s c a) : Bnd s c (min a b) :=
  (min_le_left _ _).trans ha

theorem pow {s c a : ℕ} (d : ℕ) (ha : Bnd s c a) : Bnd s (d * c) (a ^ d) := by
  unfold Bnd at *
  calc a ^ d ≤ (2 ^ (c * s)) ^ d := Nat.pow_le_pow_left ha d
    _ = 2 ^ (d * c * s) := by rw [← Nat.pow_mul]; congr 1; ring

theorem log2_le {s c a : ℕ} (ha : Bnd s c a) : a.log2 ≤ c * s := by
  by_cases h0 : a = 0
  · simp [h0]
  · rw [Nat.log2_eq_log_two]
    by_contra! hlt
    have h1 : 2 ^ (Nat.log 2 a) ≤ a := Nat.pow_log_le_self 2 h0
    have h2 : 2 ^ (c * s) < 2 ^ (Nat.log 2 a) :=
      Nat.pow_lt_pow_right (by norm_num) hlt
    unfold Bnd at ha
    omega

theorem clog_le {s c a : ℕ} (ha : Bnd s c a) : Nat.clog 2 a ≤ c * s :=
  Nat.clog_le_of_le_pow ha

theorem clog {s c a : ℕ} (ha : Bnd s c a) : Bnd s c (Nat.clog 2 a) :=
  (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := a)).le).trans ha

theorem pow_clog {s c a : ℕ} (hs : 1 ≤ s) (ha : Bnd s c a) :
    Bnd s (c + 2) (2 ^ Nat.clog 2 a) := by
  have h1 : 2 ^ Nat.clog 2 a ≤ 2 * a + 1 := treeDimensions_capacity a
  have h2 : Bnd s (c + 1) (2 * a) := mul (const hs (by norm_num : 2 ≤ 2 ^ 1)) ha |>.mono (by omega)
  have h3 : Bnd s (c + 2) (2 * a + 1) := (add hs h2 (one s (c + 1))).mono (by omega)
  exact h1.trans h3

theorem gammaDen {s c b l : ℕ} (hb : Bnd s c b) :
    Bnd s (169 * c) (natGammaDen (b, l)) := by
  unfold natGammaDen cappedPower
  have h1 : Bnd s (169 * c) (max 1 (b ^ 169)) :=
    max_ (one s (169 * c)) (hb.pow 169) |>.mono (by simp)
  exact min_left h1

end Bnd

namespace QBnd

theorem mono {s c₁ c₂ : ℕ} {p : ℕ × ℕ} (hle : c₁ ≤ c₂) (hp : QBnd s c₁ p) : QBnd s c₂ p :=
  ⟨hp.1.mono hle, hp.2.mono hle⟩

theorem pair {s c₁ c₂ a b : ℕ} (ha : Bnd s c₁ a) (hb : Bnd s c₂ b) :
    QBnd s (max c₁ c₂) (a, b) :=
  ⟨ha.mono (le_max_left _ _), hb.mono (le_max_right _ _)⟩

theorem ofNat {s c a : ℕ} (ha : Bnd s c a) : QBnd s c (NatFraction.ofNat a) :=
  ⟨ha, Bnd.one s c⟩

theorem add {s c₁ c₂ : ℕ} {p q : ℕ × ℕ} (hs : 1 ≤ s)
    (hp : QBnd s c₁ p) (hq : QBnd s c₂ q) :
    QBnd s (c₁ + c₂ + 1) (NatFraction.add p q) := by
  refine ⟨?_, ?_⟩
  · exact (Bnd.add hs (hp.1.mul hq.2) (hq.1.mul hp.2)).mono (by omega)
  · exact (hp.2.mul hq.2).mono (by omega)

theorem mul {s c₁ c₂ : ℕ} {p q : ℕ × ℕ}
    (hp : QBnd s c₁ p) (hq : QBnd s c₂ q) :
    QBnd s (c₁ + c₂) (NatFraction.mul p q) :=
  ⟨hp.1.mul hq.1, hp.2.mul hq.2⟩

theorem div {s c₁ c₂ : ℕ} {p q : ℕ × ℕ}
    (hp : QBnd s c₁ p) (hq : QBnd s c₂ q) :
    QBnd s (c₁ + c₂) (NatFraction.div p q) := by
  unfold NatFraction.div
  split_ifs
  · exact ⟨Bnd.zero _ _, Bnd.one _ _⟩
  · exact ⟨hp.1.mul hq.2, hp.2.mul hq.1⟩

theorem min {s c₁ c₂ : ℕ} {p q : ℕ × ℕ}
    (hp : QBnd s c₁ p) (hq : QBnd s c₂ q) :
    QBnd s (max c₁ c₂) (NatFraction.min p q) := by
  unfold NatFraction.min
  split_ifs
  · exact hp.mono (le_max_left _ _)
  · exact hq.mono (le_max_right _ _)

theorem ceil {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    Bnd s (c + 1) (natCeil p) := by
  unfold natCeil NatFraction.scaleCeil
  rw [Nat.one_mul]
  exact ((Bnd.add hs hp.1 hp.2).mono (by omega)).sub.div

theorem clog {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    Bnd s (c + 1) (natClog p) :=
  (hp.ceil hs).clog

theorem pow_clog {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    Bnd s (c + 3) (2 ^ natClog p) :=
  (hp.ceil hs).pow_clog hs

theorem scaleFloor {s c₁ c₂ S : ℕ} {p : ℕ × ℕ} (hS : Bnd s c₁ S) (hp : QBnd s c₂ p) :
    Bnd s (c₁ + c₂) (NatFraction.scaleFloor S p) :=
  (hS.mul hp.1).div

theorem sqrtArg {s c : ℕ} {p : ℕ × ℕ} (hp : QBnd s c p) : QBnd s c (Primitives.sqrtArg p) := by
  unfold Primitives.sqrtArg
  split_ifs
  · exact hp
  · exact ⟨hp.2, hp.1⟩

theorem sqrt {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    QBnd s (c + 3) (natSqrt p) := by
  have h1 : ∀ q : ℕ × ℕ, QBnd s c q → Bnd s (c + 3) (2 ^ ((natClog q + 1) / 2)) := by
    intro q hq
    have hle : 2 ^ ((natClog q + 1) / 2) ≤ 2 * natCeil q + 1 := half_clog_pow_le (natCeil q)
    have hc : Bnd s (c + 1) (natCeil q) := hq.ceil hs
    have h2 : Bnd s (c + 2) (2 * natCeil q) :=
      (Bnd.mul (Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1)) hc).mono (by omega)
    have h3 : Bnd s (c + 3) (2 * natCeil q + 1) :=
      (Bnd.add hs h2 (Bnd.one s (c + 2))).mono (by omega)
    exact hle.trans h3
  unfold natSqrt
  split_ifs
  · exact ⟨h1 p hp, Bnd.one s (c + 3)⟩
  · exact ⟨Bnd.const hs (by norm_num : 2 ≤ 2 ^ 1) |>.mono (by omega), h1 (p.2, p.1) ⟨hp.2, hp.1⟩⟩

end QBnd

/-! ## Cost bounds from `Bnd` / `QBnd` -/

theorem ceilLogRegion_cost_le {s c a : ℕ} (hs : 1 ≤ s) (ha : Bnd s c a) :
    ceilLogRegion.plan.cost a ≤ (2 * c + 6) * s := by
  have h1 : a.log2 ≤ c * s := ha.log2_le
  change 2 * a.log2 + 6 ≤ (2 * c + 6) * s
  nlinarith

theorem clogRegion_cost_le {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    clogRegion.plan.cost p ≤ (2 * c + 9) * s := by
  rw [clogRegion_cost]
  have h1 : (natCeil p).log2 ≤ (c + 1) * s := (hp.ceil hs).log2_le
  nlinarith

theorem clogPowRegion_cost_le {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    clogPowRegion.plan.cost p ≤ (4 * c + 22) * s := by
  rw [clogPowRegion_cost]
  have hc : Bnd s (c + 1) (natCeil p) := hp.ceil hs
  have h1 : (natCeil p).log2 ≤ (c + 1) * s := hc.log2_le
  have h2 : Bnd s (c + 3) (2 * natCeil p + 1) :=
    (Bnd.add hs (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hc) (Bnd.one s (c + 2))).mono (by omega)
  have h3 : (2 * natCeil p + 1).log2 ≤ (c + 3) * s := h2.log2_le
  nlinarith

theorem powClogRegion_cost_le {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    powClogRegion.plan.cost p ≤ (4 * c + 23) * s := by
  rw [powClogRegion_cost]
  have hc : Bnd s (c + 1) (natCeil p) := hp.ceil hs
  have h1 : (natCeil p).log2 ≤ (c + 1) * s := hc.log2_le
  have h2 : Bnd s (c + 3) (2 * natCeil p + 1) :=
    (Bnd.add hs (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hc) (Bnd.one s (c + 2))).mono (by omega)
  have h3 : (2 * natCeil p + 1).log2 ≤ (c + 3) * s := h2.log2_le
  nlinarith

theorem sqrtRegion_cost_le {s c : ℕ} {p : ℕ × ℕ} (hs : 1 ≤ s) (hp : QBnd s c p) :
    sqrtRegion.plan.cost p ≤ (4 * c + 22) * s := by
  rw [sqrtRegion_cost]
  have hc : Bnd s (c + 1) (natCeil (sqrtArg p)) := hp.sqrtArg.ceil hs
  have h1 : (natCeil (sqrtArg p)).log2 ≤ (c + 1) * s := hc.log2_le
  have h2 : Bnd s (c + 3) (2 * natCeil (sqrtArg p) + 1) :=
    (Bnd.add hs (Bnd.mul_const hs (by norm_num : 2 ≤ 2 ^ 1) hc) (Bnd.one s (c + 2))).mono (by omega)
  have h3 : (2 * natCeil (sqrtArg p) + 1).log2 ≤ (c + 3) * s := h2.log2_le
  nlinarith

theorem gammaDenRegion_cost_le {s c : ℕ} {b l : ℕ} (hs : 1 ≤ s) (hb : Bnd s c b) :
    gammaDenRegion.plan.cost (b, l) ≤ (340 * c + 13) * s := by
  rw [gammaDenRegion_cost]
  have h1 : b.log2 ≤ c * s := hb.log2_le
  have h2 : Bnd s (169 * c) (max 1 (b ^ 169)) :=
    (Bnd.max_ (Bnd.one s (169 * c)) (hb.pow 169)).mono (by simp)
  have h3 : (max 1 (b ^ 169)).log2 ≤ 169 * c * s := h2.log2_le
  nlinarith

/-! ## Bundled multi-call regions for clean pipeline assembly -/

/-- Front-stage non-primitive bundle: from `((B, left), (e2, e1), lgArg)` compute
`(gammaDen, sqrt (45, gammaDen), sqrt (e2, e1), max 100 (clog 2 lgArg))`. -/
def frontFn (z : (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℕ × (ℕ × ℕ) × (ℕ × ℕ) × ℕ :=
  let gd := natGammaDen z.1
  (gd, natSqrt (45, gd), natSqrt z.2.1, max 100 (Nat.clog 2 z.2.2))

noncomputable def frontRegion : VerifiedRegion frontFn := by
  let s1 := gammaDenRegion.first ((ℕ × ℕ) × ℕ)
  let s2 : VerifiedRegion (fun z : ℕ × ((ℕ × ℕ) × ℕ) => ((45, z.1), z)) :=
    verified_action(fun z : ℕ × ((ℕ × ℕ) × ℕ) => ((45, z.1), z))
  let s3 := sqrtRegion.first (ℕ × ((ℕ × ℕ) × ℕ))
  let s4 : VerifiedRegion (fun z : (ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × ℕ)) =>
      (z.2.2.1, (z.2.1, (z.1, z.2.2.2)))) :=
    verified_action(fun z : (ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × ℕ)) =>
      (z.2.2.1, (z.2.1, (z.1, z.2.2.2))))
  let s5 := sqrtRegion.first (ℕ × ((ℕ × ℕ) × ℕ))
  let s6 : VerifiedRegion (fun z : (ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × ℕ)) =>
      (z.2.2.2, (z.2.1, (z.2.2.1, z.1)))) :=
    verified_action(fun z : (ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × ℕ)) =>
      (z.2.2.2, (z.2.1, (z.2.2.1, z.1))))
  let s7 := ceilLogRegion.first (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
  let s8 : VerifiedRegion (fun z : ℕ × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) =>
      (z.2.1, z.2.2.1, z.2.2.2, max 100 z.1)) :=
    verified_action(fun z : ℕ × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) =>
      (z.2.1, z.2.2.1, z.2.2.2, max 100 z.1))
  exact (((((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).thenDo s6).thenDo s7).thenDo s8).congr
    (fun _ => rfl)

theorem frontRegion_cost_le {s cB cE cL : ℕ} {z : (ℕ × ℕ) × (ℕ × ℕ) × ℕ}
    (hs : 1 ≤ s) (hB : Bnd s cB z.1.1) (hE : QBnd s cE z.2.1) (hL : Bnd s cL z.2.2) :
    frontRegion.plan.cost z ≤ (1016 * cB + 4 * cE + 2 * cL + 95) * s := by
  have hc1 : gammaDenRegion.plan.cost z.1 ≤ (340 * cB + 13) * s :=
    gammaDenRegion_cost_le hs hB
  have hgd : Bnd s (169 * cB) (natGammaDen z.1) := Bnd.gammaDen hB
  have h45 : QBnd s (max 6 (169 * cB)) (45, natGammaDen z.1) :=
    QBnd.pair (Bnd.const hs (by norm_num : 45 ≤ 2 ^ 6)) hgd
  have h45' : QBnd s (169 * cB + 6) (45, natGammaDen z.1) := h45.mono (by omega)
  have hc2 : sqrtRegion.plan.cost (45, natGammaDen z.1) ≤ (4 * (169 * cB + 6) + 22) * s :=
    sqrtRegion_cost_le hs h45'
  have hc3 : sqrtRegion.plan.cost z.2.1 ≤ (4 * cE + 22) * s :=
    sqrtRegion_cost_le hs hE
  have hc4 : ceilLogRegion.plan.cost z.2.2 ≤ (2 * cL + 6) * s :=
    ceilLogRegion_cost_le hs hL
  simp only [frontRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  nlinarith

/-- Pair of `2 ^ natClog` values combined with `max`. -/
def pairPowClogFn (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  max (2 ^ natClog p.1) (2 ^ natClog p.2)

noncomputable def pairPowClogRegion : VerifiedRegion pairPowClogFn := by
  let s1 := powClogRegion.first (ℕ × ℕ)
  let s2 : VerifiedRegion (fun z : ℕ × (ℕ × ℕ) => (z.2, z.1)) :=
    verified_action(fun z : ℕ × (ℕ × ℕ) => (z.2, z.1))
  let s3 := powClogRegion.first ℕ
  let s4 : VerifiedRegion (fun z : ℕ × ℕ => max z.2 z.1) :=
    verified_action(fun z : ℕ × ℕ => max z.2 z.1)
  exact (((s1.thenDo s2).thenDo s3).thenDo s4).congr (fun _ => rfl)

theorem pairPowClogRegion_cost_le {s c : ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (hs : 1 ≤ s) (h1 : QBnd s c p.1) (h2 : QBnd s c p.2) :
    pairPowClogRegion.plan.cost p ≤ (8 * c + 48) * s := by
  have hc1 := powClogRegion_cost_le hs h1
  have hc2 := powClogRegion_cost_le hs h2
  simp only [pairPowClogRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  nlinarith

/-- Four `2 ^ natClog` values combined with nested `max` (matching `gridBitsN`). -/
def quadPowClogFn (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ :=
  max (pairPowClogFn p.1) (pairPowClogFn p.2)

noncomputable def quadPowClogRegion : VerifiedRegion quadPowClogFn := by
  let s1 := pairPowClogRegion.first ((ℕ × ℕ) × (ℕ × ℕ))
  let s2 : VerifiedRegion (fun z : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => (z.2, z.1)) :=
    verified_action(fun z : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => (z.2, z.1))
  let s3 := pairPowClogRegion.first ℕ
  let s4 : VerifiedRegion (fun z : ℕ × ℕ => max z.2 z.1) :=
    verified_action(fun z : ℕ × ℕ => max z.2 z.1)
  exact (((s1.thenDo s2).thenDo s3).thenDo s4).congr (fun _ => rfl)

theorem quadPowClogRegion_cost_le {s c : ℕ}
    {p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))}
    (hs : 1 ≤ s) (h1 : QBnd s c p.1.1) (h2 : QBnd s c p.1.2)
    (h3 : QBnd s c p.2.1) (h4 : QBnd s c p.2.2) :
    quadPowClogRegion.plan.cost p ≤ (16 * c + 98) * s := by
  have hc1 := pairPowClogRegion_cost_le hs h1 h2
  have hc2 := pairPowClogRegion_cost_le hs h3 h4
  simp only [quadPowClogRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  nlinarith

/-- Back-stage non-primitive bundle: from `(bitsArg, storedArg, ((s1, s2), (s3, s4)), corrArg)`,
compute `((natClog bitsArg, 2 ^ natClog bitsArg), 2 ^ denominatorBits)`. -/
abbrev SevenArgs :=
  (ℕ × ℕ) × (ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)

def sevenClogsFn (q : SevenArgs) : (ℕ × ℕ) × ℕ :=
  ((natClog q.1, 2 ^ natClog q.1),
   max (max (2 ^ natClog q.2.1) (quadPowClogFn q.2.2.1)) (2 ^ natClog q.2.2.2))

noncomputable def sevenClogsRegion : VerifiedRegion sevenClogsFn := by
  let s1 := clogPowRegion.first
    ((ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))
  let s2 : VerifiedRegion (fun z : (ℕ × ℕ) ×
      ((ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) =>
      (z.2.1, (z.1, (z.2.2.1, z.2.2.2)))) :=
    verified_action(fun z : (ℕ × ℕ) ×
      ((ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) =>
      (z.2.1, (z.1, (z.2.2.1, z.2.2.2))))
  let s3 := powClogRegion.first
    ((ℕ × ℕ) × ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
  let s4 : VerifiedRegion (fun z : ℕ ×
      ((ℕ × ℕ) × ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))) =>
      (z.2.2.1, (z.2.1, (z.1, z.2.2.2)))) :=
    verified_action(fun z : ℕ ×
      ((ℕ × ℕ) × ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))) =>
      (z.2.2.1, (z.2.1, (z.1, z.2.2.2))))
  let s5 := quadPowClogRegion.first ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))
  let s6 : VerifiedRegion (fun z : ℕ × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) =>
      (z.2.2.2, (z.2.1, max z.2.2.1 z.1))) :=
    verified_action(fun z : ℕ × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) =>
      (z.2.2.2, (z.2.1, max z.2.2.1 z.1)))
  let s7 := powClogRegion.first ((ℕ × ℕ) × ℕ)
  let s8 : VerifiedRegion (fun z : ℕ × ((ℕ × ℕ) × ℕ) => (z.2.1, max z.2.2 z.1)) :=
    verified_action(fun z : ℕ × ((ℕ × ℕ) × ℕ) => (z.2.1, max z.2.2 z.1))
  exact (((((((s1.thenDo s2).thenDo s3).thenDo s4).thenDo s5).thenDo s6).thenDo s7).thenDo s8).congr
    (fun _ => rfl)

theorem sevenClogsRegion_cost_le {s c : ℕ} {q : SevenArgs} (hs : 1 ≤ s)
    (h0 : QBnd s c q.1) (h1 : QBnd s c q.2.1)
    (h2 : QBnd s c q.2.2.1.1.1) (h3 : QBnd s c q.2.2.1.1.2)
    (h4 : QBnd s c q.2.2.1.2.1) (h5 : QBnd s c q.2.2.1.2.2)
    (h6 : QBnd s c q.2.2.2) :
    sevenClogsRegion.plan.cost q ≤ (28 * c + 170) * s := by
  have hc0 := clogPowRegion_cost_le hs h0
  have hc1 := powClogRegion_cost_le hs h1
  have hcq := quadPowClogRegion_cost_le hs h2 h3 h4 h5
  have hc6 := powClogRegion_cost_le hs h6
  simp only [sevenClogsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  nlinarith

theorem two_pow_max (a b : ℕ) : 2 ^ max a b = max (2 ^ a) (2 ^ b) :=
  (pow_right_mono₀ (by norm_num : 1 ≤ 2)).map_max

end BlockFlow.Word.Params.Primitives
