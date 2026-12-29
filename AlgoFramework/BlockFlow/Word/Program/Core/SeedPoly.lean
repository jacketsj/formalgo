import BlockFlow.Word.Program.Startup
import BlockFlow.MaxFlow.Public.WriteConstants
import Engine.Library.PublicPowerRegion
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork

/-!
# WP6 Core helper: small-word DAG seed compiler for `WideSeeds`

Computes all 10 small scalar fields and all 6 power-of-2 exponents of `WideSeeds`
from `ell = Nat.clog 2 Rpub` on the small-word machine in `O(ell + 1)` time (Protocol Rule 6:
no `2^b` is ever materialized as a natural on the small-word machine!).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.CoreSeedPoly

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR
open BlockFlow.Approx.Level BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.MaxFlow.Public.Write
open BlockFlow.Word.Program

/-! ## 1. Small-word combinators (`regionSecondNN`, `powNatRegion`) -/

private noncomputable def regionSecondNN {f : ℕ → ℕ} (R : VerifiedRegion f) :
    VerifiedRegion (fun p : ℕ × ℕ => (p.1, f p.2)) :=
  (((verified_moving_action (fun p : ℕ × ℕ => (p.2, p.1))).thenDo (R.first ℕ)).thenDo
    (verified_moving_action (fun q : ℕ × ℕ => (q.2, q.1)))).congr (fun _ => rfl)

private theorem regionSecondNN_cost {f : ℕ → ℕ} (R : VerifiedRegion f) (p : ℕ × ℕ) :
    (regionSecondNN R).plan.cost p = 1 + R.plan.cost p.2 + 1 := by
  simp only [regionSecondNN, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost]
  rfl

/-- Compile `x ↦ x ^ d` for a fixed compile-time exponent `d : ℕ` in `O(d)` steps. -/
noncomputable def powNatRegion : (d : ℕ) → VerifiedRegion (fun x : ℕ => x ^ d)
  | 0 => (scalarRegion 1).congr (fun _ => rfl)
  | 1 => (verified_moving_action (fun x : ℕ => x)).congr (fun x => (pow_one x).symm)
  | d + 2 =>
    let rp := powNatRegion (d + 1)
    (((verified_moving_action (fun x : ℕ => (x, x))).thenDo (rp.first ℕ)).thenDo
      (verified_moving_action (fun z : ℕ × ℕ => z.1 * z.2))).congr
      (fun x => (pow_succ x (d + 1)).symm)

theorem powNatRegion_cost_le (d x : ℕ) : (powNatRegion d).plan.cost x ≤ 2 * d + 2 := by
  induction d with
  | zero => simp [powNatRegion, scalar_cost]
  | succ d ih =>
    cases d with
    | zero =>
      simp only [powNatRegion, VerifiedRegion.congr_cost]
      change 1 ≤ 4; omega
    | succ d =>
      simp only [powNatRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
        VerifiedRegion.first_cost]
      change 1 + (powNatRegion (d + 1)).plan.cost x + 1 ≤ _
      omega

/-! ## 2. Exact small-word DAG formulas for all hierarchy envelopes (for `1 ≤ ell`) -/

private theorem logCount_two_pow {k : ℕ} (_ : 1 ≤ k) : logCount (2 ^ k) = k + 2 := by
  unfold logCount
  have hlt : 2 ^ k < 2 ^ k + 1 := Nat.lt_succ_self _
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hclog : Nat.clog 2 (2 ^ k + 1) = k + 1 :=
    le_antisymm (Nat.clog_le_of_le_pow hle)
      (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).mpr hlt))
  omega

private theorem graphInputBits_eq (ell : ℕ) :
    graphInputBits (inputDenom ell) ell = 60 * ell + 1 := by
  unfold graphInputBits inputDenom
  rw [Nat.clog_pow _ _ (by decide : 1 < 2)]
  omega

def hL (ell : ℕ) : ℕ := 35 * ell + 2
def hLvl (ell : ℕ) : ℕ := 1 + 3 * hL ell
def hRnd (ell r : ℕ) : ℕ := 829440 * (r + 8) * (hL ell * hL ell)
def hDep (ell r : ℕ) : ℕ := 36 * hRnd ell r * hL ell
def hInvPhi (ell r : ℕ) : ℕ := 208 * (hDep ell r + 1) * hRnd ell r
def hK (ell r : ℕ) : ℕ := 4 * hRnd ell r + 1
def hInvEps (ell r : ℕ) : ℕ := 18 * (hRnd ell r * hRnd ell r)
def hInvGam (ell r : ℕ) : ℕ := 2 * hInvEps ell r * hInvPhi ell r
def hRatioTail (ell r : ℕ) : ℕ := 48 * hInvEps ell r * hInvGam ell r

def hQuality (ell r : ℕ) : ℕ :=
  16 * (hLvl ell * hLvl ell) *
    max 1 (hDep ell r * (6 * hRnd ell r * hInvPhi ell r)) *
    max 1 (2 * hDep ell r * hK ell r)

def hAuxQual (ell r : ℕ) : ℕ :=
  1 + (3 + 2 * (2 * hRnd ell r + 2 * hDep ell r * hK ell r + 2)) *
    (hQuality ell r + 1) * hInvGam ell r

def hRespCoeff1 (r : ℕ) : ℕ := 729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2 * (r + 8) ^ 31
def hRespCoeff2 (r : ℕ) : ℕ := 16 * 72 ^ 2 * auxQualityCoeff ^ 2 * (r + 8) ^ 24

def hHierBudget (ell r : ℕ) : ℕ :=
  let L := hL ell
  let rnd := hRnd ell r
  let dep := hDep ell r
  let resp := hRespCoeff1 r * L ^ 74 + hRespCoeff2 r * L ^ 64
  let pair := 64 * (729 * (r + 8) * L + 2 * L + 1) +
    (729 * (r + 8) * L + 2 * L + resp) * (64 * L)
  let node := 32 + rnd + 4 * pair + rnd * (48 + 16 * rnd + 40 * L + 4 * pair)
  let lvlP := 2 * node * (3 * dep + 2)
  3 * L * (4 + lvlP)

def hResMWU (ell r fc : ℕ) : ℕ :=
  let t := 36 * (24 * fc * hAuxQual ell r * hInvEps ell r)
  8 * hL ell * (t * t)

def hCorrMWU (ell r : ℕ) : ℕ :=
  let t := 72 * hAuxQual ell r
  8 * hL ell * (t * t)

def hBeforeFair (ell r fc : ℕ) : ℕ :=
  let L := hL ell
  let rnd := hRnd ell r
  let dep := hDep ell r
  let pub := 10000000 * (rnd + dep + hLvl ell + 13)
  let grid := 6 + 3 * (rnd + 1) + (r + 5) * L
  (60 * ell + 1) + pub + grid + rnd + hResMWU ell r fc + hCorrMWU ell r + L + 4

def hFairInput (ell r fc : ℕ) : ℕ := 20 * hBeforeFair ell r fc
def hFairMass (ell r fc : ℕ) : ℕ :=
  let b := hFairInput ell r fc
  128 * ((b + 1) * (b + 1)) * (fc + 1)

def hRouteBits (b w ov K : ℕ) : ℕ :=
  let pb := ((b + 1) + (w + (b + 1)) + 4) + (b + 6)
  let err := w + (b + 1) + 1
  let gr := b + (w + err) + 1 + 2 * pb + 2
  let k := 1 + K * gr
  pb + ((ov + 1) * (k + k + 1 + pb + 1) + b + (w + err) + 1)

def hHierWidth (ell r fc : ℕ) : ℕ :=
  let b := hFairInput ell r fc
  let fm := hFairMass ell r fc
  let ov := hLvl ell + 2
  let fb := 4 * fm + 6 +
    hRouteBits fm b ov (hResMWU ell r fc) +
    hRouteBits fm b ov (hCorrMWU ell r)
  let fo := b + (1 + b) * fc + (b + 5) + (1 + b) * b + (4 * b + 26)
  let nb := b + fb + fo + fm
  4000000 * nb * (hRnd ell r + 1) + 60 * ell + 1

/-! ### Exact agreement lemmas for `1 ≤ ell` -/

section Agreement
variable {ell r a fc : ℕ}

private theorem hL_eq (h : 1 ≤ ell) : hL ell = logCount (2 ^ (35 * ell)) := by
  have h35 : 1 ≤ 35 * ell := by omega
  rw [logCount_two_pow h35]; rfl

theorem hLvl_eq (h : 1 ≤ ell) : hLvl ell = levelCountBound (2 ^ (35 * ell)) := by
  simp only [hLvl, levelCountBound, hL_eq h]

private theorem hRnd_eq (h : 1 ≤ ell) : hRnd ell r = roundBound (2 ^ (35 * ell)) r := by
  simp only [hRnd, roundBound, hL_eq h, sq]

private theorem hDep_eq (h : 1 ≤ ell) : hDep ell r = depthBound (2 ^ (35 * ell)) r := by
  simp only [hDep, depthBound, hRnd_eq h, hL_eq h]

private theorem hInvPhi_eq (h : 1 ≤ ell) : hInvPhi ell r = invPhiBound (2 ^ (35 * ell)) r := by
  simp only [hInvPhi, invPhiBound, hDep_eq h, hRnd_eq h]

private theorem hK_eq (h : 1 ≤ ell) : hK ell r = KBound (2 ^ (35 * ell)) r := by
  simp only [hK, KBound, hRnd_eq h]

private theorem hInvEps_eq (h : 1 ≤ ell) : hInvEps ell r = invEpsBound (2 ^ (35 * ell)) r := by
  simp only [hInvEps, invEpsBound, hRnd_eq h, sq]

private theorem hInvGam_eq (h : 1 ≤ ell) : hInvGam ell r = invGammaBound (2 ^ (35 * ell)) r := by
  simp only [hInvGam, invGammaBound, hInvEps_eq h, hInvPhi_eq h]

theorem hRatioTail_eq (h : 1 ≤ ell) :
    hRatioTail ell r = 48 * invEpsBound (2 ^ (35 * ell)) r * invGammaBound (2 ^ (35 * ell)) r := by
  simp only [hRatioTail, hInvEps_eq h, hInvGam_eq h]

theorem hQuality_eq (h : 1 ≤ ell) : hQuality ell r = qualityBound (2 ^ (35 * ell)) r := by
  simp only [hQuality, qualityBound, alphaBound, betaBound, mixCostBound,
    hLvl_eq h, hDep_eq h, hRnd_eq h, hInvPhi_eq h, hK_eq h, sq]

private theorem hAuxQual_eq (h : 1 ≤ ell) :
    hAuxQual ell r = auxQualityBound (2 ^ (35 * ell)) r := by
  simp only [hAuxQual, auxQualityBound, auxβBound, hDep_eq h, hRnd_eq h, hK_eq h,
    hQuality_eq h, hInvGam_eq h]

theorem hHierBudget_eq (h : 1 ≤ ell) :
    hHierBudget ell (gameExponent (a + 1)) = hierarchyPolynomial (2 ^ (35 * ell)) (a + 1) := by
  simp only [hHierBudget, hRespCoeff1, hRespCoeff2,
    hierarchyPolynomial, levelPolynomial, nodePolynomial, pairPolynomial, responsePolynomial,
    hRnd_eq h, hDep_eq h, hL_eq h]

attribute [local irreducible] hRespCoeff1 hRespCoeff2

private theorem hRouteBits_eq (b w ov K : ℕ) :
    hRouteBits b w ov K = Trace.routeBits b w b b ov K := by
  simp only [hRouteBits, Trace.routeBits, Trace.paramBits, Trace.inverseBits,
    Trace.weightBits, Trace.responseBits, Trace.growth, Trace.errBits]

theorem hHierWidth_eq (h : 1 ≤ ell)
    (hfc : fc = fairCallsBound (2 ^ (35 * ell)) (gameExponent (a + 1))) :
    hHierWidth ell (gameExponent (a + 1)) fc =
      BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width ell (a + 1) := by
  have hB : BlockFlow.Impl.Online.bound ell = 2 ^ (35 * ell) := rfl
  unfold BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width
  rw [hB, graphInputBits_eq]
  set r := gameExponent (a + 1)
  have hrm : hResMWU ell r fc = residualMWUBound (2 ^ (35 * ell)) r := by
    simp only [hResMWU, residualMWUBound, invFairAccuracyBound, hAuxQual_eq h, hInvEps_eq h,
      hL_eq h, hfc, sq]
  have hcm : hCorrMWU ell r = correctionMWUBound (2 ^ (35 * ell)) r := by
    simp only [hCorrMWU, correctionMWUBound, hAuxQual_eq h, hL_eq h, sq]
  have hbf : hBeforeFair ell r fc = beforeFairBits (2 ^ (35 * ell)) r (60 * ell + 1) := by
    simp only [hBeforeFair, beforeFairBits, publicConstantBits, gridWidthPolynomial,
      hL_eq h, hRnd_eq h, hDep_eq h, hLvl_eq h, hrm, hcm]
  have hfi : hFairInput ell r fc = fairInputBits (2 ^ (35 * ell)) r (60 * ell + 1) := by
    simp only [hFairInput, fairInputBits, hbf]
  have hfm : hFairMass ell r fc =
      Trace.fairMassBits (fairInputBits (2 ^ (35 * ell)) r (60 * ell + 1))
        (publicCounts (2 ^ (35 * ell)) r) := by
    unfold hFairMass Trace.fairMassBits publicCounts
    rw [hfi, hfc, sq]
  have hov : hLvl ell + 2 = fairOverlap (2 ^ (35 * ell)) := by
    simp only [fairOverlap, hLvl_eq h]
  unfold hHierWidth hierarchyWidthPolynomial publicNodeBits publicFairBits publicFairOutputBits
  simp only [Trace.fairBits]
  rw [hfi, hfm, hov, hrm, hcm, hfc, hRnd_eq h, hRouteBits_eq, hRouteBits_eq]
  rfl

end Agreement

/-! ## 3. Exact small-word `fairCallsBound` via `Nat.clog 2` + tiny threshold table -/

def fairThreshold (r : ℕ) : ℕ := 16 + (r + 8)

private theorem not_pow_two_of_dvd_three {K : ℕ} (h3 : 3 ∣ K) : ∀ c, K ≠ 2 ^ c := by
  intro c hEq
  rw [hEq] at h3
  have hcop : Nat.Coprime 3 (2 ^ c) := Nat.Coprime.pow_right c (by decide)
  have h1 : 3 ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl 3) h3
    rwa [hcop.gcd_eq_one] at this
  omega

private theorem clog_shift_exact {m K : ℕ} (h3 : 3 ∣ K) (hK : 1 < K)
    (hbig : 14 * K ≤ 2 ^ m) :
    Nat.clog 2 ((2 ^ m + 1) ^ 3 * K) = 3 * m + Nat.clog 2 K := by
  set c := Nat.clog 2 K
  have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) hK
  have hK_le : K ≤ 2 ^ c := Nat.le_pow_clog (by decide) K
  have hK_ne : K ≠ 2 ^ c := not_pow_two_of_dvd_three h3 c
  have hK_lt : K < 2 ^ c := lt_of_le_of_ne hK_le hK_ne
  have hK_gt : 2 ^ (c - 1) < K := Nat.pow_pred_clog_lt_self (by decide) hK
  have h2c_le : 2 ^ c ≤ 2 * K := by
    have : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc_pos]
    omega
  have h7 : 7 * 2 ^ c ≤ 2 ^ m := by omega
  have hM1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlow : 2 ^ (3 * m + c - 1) < (2 ^ m + 1) ^ 3 * K := by
    have hpow : 2 ^ (3 * m + c - 1) = (2 ^ m) ^ 3 * 2 ^ (c - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow]
    calc
      (2 ^ m) ^ 3 * 2 ^ (c - 1) < (2 ^ m) ^ 3 * K :=
        Nat.mul_lt_mul_of_pos_left hK_gt (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ ≤ (2 ^ m + 1) ^ 3 * K :=
        Nat.mul_le_mul_right K (Nat.pow_le_pow_left (Nat.le_succ _) 3)
  have hhigh : (2 ^ m + 1) ^ 3 * K ≤ 2 ^ (3 * m + c) := by
    set M := 2 ^ m
    have hpow : 2 ^ (3 * m + c) = M ^ 3 * 2 ^ c := by
      dsimp only [M]; rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]
    have hK1 : K + 1 ≤ 2 ^ c := hK_lt
    have hexp : (M + 1) ^ 3 ≤ M ^ 3 + 7 * M ^ 2 := by
      have : (M + 1) ^ 3 = M ^ 3 + 3 * M ^ 2 + 3 * M + 1 := by ring
      have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      have h1M2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
      omega
    have h7M : 7 * M ^ 2 * K ≤ M ^ 3 := by
      calc
        7 * M ^ 2 * K ≤ 7 * M ^ 2 * 2 ^ c := Nat.mul_le_mul_left _ hK_le
        _ = M ^ 2 * (7 * 2 ^ c) := by ring
        _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ h7
        _ = M ^ 3 := by ring
    calc
      (M + 1) ^ 3 * K ≤ (M ^ 3 + 7 * M ^ 2) * K := Nat.mul_le_mul_right K hexp
      _ = M ^ 3 * K + 7 * M ^ 2 * K := by ring
      _ ≤ M ^ 3 * K + M ^ 3 := Nat.add_le_add_left h7M _
      _ = M ^ 3 * (K + 1) := by ring
      _ ≤ M ^ 3 * 2 ^ c := Nat.mul_le_mul_left _ hK1
  refine le_antisymm (Nat.clog_le_of_le_pow hhigh) ?_
  have hge := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlow
  omega

private theorem ratioTail_le_pow (r ell : ℕ) (hell : fairThreshold r ≤ ell) :
    14 * hRatioTail ell r ≤ 2 ^ (35 * ell) := by
  have h1 : 1 ≤ ell := by unfold fairThreshold at hell; omega
  have hr_le : r + 8 ≤ ell := by unfold fairThreshold at hell; omega
  have hell16 : 16 ≤ ell := by unfold fairThreshold at hell; omega
  set L := hL ell
  have hL_ge : 1 ≤ L := by dsimp only [L, hL]; omega
  have hL_le : L ≤ 2 ^ 6 * ell := by dsimp only [L, hL]; omega
  have hR_le : hRnd ell r ≤ 2 ^ 20 * (r + 8) * L ^ 2 := by
    unfold hRnd; rw [← sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 829440 ≤ 2 ^ 20))
  have hIE_le : hInvEps ell r ≤ 2 ^ 45 * (r + 8) ^ 2 * L ^ 4 := by
    unfold hInvEps; rw [← sq]
    calc
      18 * (hRnd ell r) ^ 2 ≤ 2 ^ 5 * (2 ^ 20 * (r + 8) * L ^ 2) ^ 2 :=
        Nat.mul_le_mul (by decide : 18 ≤ 2 ^ 5) (Nat.pow_le_pow_left hR_le 2)
      _ = 2 ^ 45 * (r + 8) ^ 2 * L ^ 4 := by ring
  have hD_le : hDep ell r ≤ 2 ^ 26 * (r + 8) * L ^ 3 := by
    unfold hDep
    calc
      36 * hRnd ell r * L ≤ 2 ^ 6 * (2 ^ 20 * (r + 8) * L ^ 2) * L :=
        Nat.mul_le_mul_right L (Nat.mul_le_mul (by decide : 36 ≤ 2 ^ 6) hR_le)
      _ = 2 ^ 26 * (r + 8) * L ^ 3 := by ring
  have hD1_le : hDep ell r + 1 ≤ 2 ^ 27 * (r + 8) * L ^ 3 := by
    have hpos : 1 ≤ 2 ^ 26 * (r + 8) * L ^ 3 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.one_le_pow 3 L hL_ge)
    have : 2 ^ 27 * (r + 8) * L ^ 3 = 2 ^ 26 * (r + 8) * L ^ 3 + 2 ^ 26 * (r + 8) * L ^ 3 := by ring
    omega
  have hIP_le : hInvPhi ell r ≤ 2 ^ 55 * (r + 8) ^ 2 * L ^ 5 := by
    unfold hInvPhi
    calc
      208 * (hDep ell r + 1) * hRnd ell r
          ≤ 2 ^ 8 * (2 ^ 27 * (r + 8) * L ^ 3) * (2 ^ 20 * (r + 8) * L ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide : 208 ≤ 2 ^ 8) hD1_le) hR_le
      _ = 2 ^ 55 * (r + 8) ^ 2 * L ^ 5 := by ring
  have hIG_le : hInvGam ell r ≤ 2 ^ 101 * (r + 8) ^ 4 * L ^ 9 := by
    unfold hInvGam
    calc
      2 * hInvEps ell r * hInvPhi ell r
          ≤ 2 * (2 ^ 45 * (r + 8) ^ 2 * L ^ 4) * (2 ^ 55 * (r + 8) ^ 2 * L ^ 5) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hIE_le) hIP_le
      _ = 2 ^ 101 * (r + 8) ^ 4 * L ^ 9 := by ring
  have htot : 14 * hRatioTail ell r ≤ 2 ^ 234 * ell ^ 19 := by
    unfold hRatioTail
    calc
      14 * (48 * hInvEps ell r * hInvGam ell r)
          = (14 * 48) * hInvEps ell r * hInvGam ell r := by ring
      _ ≤ 2 ^ 10 * (2 ^ 45 * (r + 8) ^ 2 * L ^ 4) * (2 ^ 101 * (r + 8) ^ 4 * L ^ 9) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide : 14 * 48 ≤ 2 ^ 10) hIE_le) hIG_le
      _ = 2 ^ 156 * (r + 8) ^ 6 * L ^ 13 := by ring
      _ ≤ 2 ^ 156 * ell ^ 6 * (2 ^ 6 * ell) ^ 13 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_le 6))
          (Nat.pow_le_pow_left hL_le 13)
      _ = 2 ^ 234 * ell ^ 19 := by ring
  have hfin : 2 ^ (16 * ell) * (2 ^ ell) ^ 19 = 2 ^ (35 * ell) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  calc
    14 * hRatioTail ell r ≤ 2 ^ 234 * ell ^ 19 := htot
    _ ≤ 2 ^ (16 * ell) * (2 ^ ell) ^ 19 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 19)
    _ = 2 ^ (35 * ell) := hfin

theorem hRatioTail_poly (r : ℕ) :
    ∃ C : ℕ, ∀ ell, hRatioTail ell r ≤ C * (ell + 1) ^ 13 := by
  refine ⟨2 ^ 234 * (r + 8) ^ 6, fun ell => ?_⟩
  set L := hL ell
  have hL_ge : 1 ≤ L := by dsimp only [L, hL]; omega
  have hL_le : L ≤ 2 ^ 6 * (ell + 1) := by dsimp only [L, hL]; omega
  have hR_le : hRnd ell r ≤ 2 ^ 20 * (r + 8) * L ^ 2 := by
    unfold hRnd; rw [← sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 829440 ≤ 2 ^ 20))
  have hIE_le : hInvEps ell r ≤ 2 ^ 45 * (r + 8) ^ 2 * L ^ 4 := by
    unfold hInvEps; rw [← sq]
    calc
      18 * (hRnd ell r) ^ 2 ≤ 2 ^ 5 * (2 ^ 20 * (r + 8) * L ^ 2) ^ 2 :=
        Nat.mul_le_mul (by decide : 18 ≤ 2 ^ 5) (Nat.pow_le_pow_left hR_le 2)
      _ = 2 ^ 45 * (r + 8) ^ 2 * L ^ 4 := by ring
  have hD_le : hDep ell r ≤ 2 ^ 26 * (r + 8) * L ^ 3 := by
    unfold hDep
    calc
      36 * hRnd ell r * L ≤ 2 ^ 6 * (2 ^ 20 * (r + 8) * L ^ 2) * L :=
        Nat.mul_le_mul_right L (Nat.mul_le_mul (by decide : 36 ≤ 2 ^ 6) hR_le)
      _ = 2 ^ 26 * (r + 8) * L ^ 3 := by ring
  have hD1_le : hDep ell r + 1 ≤ 2 ^ 27 * (r + 8) * L ^ 3 := by
    have hpos : 1 ≤ 2 ^ 26 * (r + 8) * L ^ 3 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.one_le_pow 3 L hL_ge)
    have : 2 ^ 27 * (r + 8) * L ^ 3 = 2 ^ 26 * (r + 8) * L ^ 3 + 2 ^ 26 * (r + 8) * L ^ 3 := by ring
    omega
  have hIP_le : hInvPhi ell r ≤ 2 ^ 55 * (r + 8) ^ 2 * L ^ 5 := by
    unfold hInvPhi
    calc
      208 * (hDep ell r + 1) * hRnd ell r
          ≤ 2 ^ 8 * (2 ^ 27 * (r + 8) * L ^ 3) * (2 ^ 20 * (r + 8) * L ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide : 208 ≤ 2 ^ 8) hD1_le) hR_le
      _ = 2 ^ 55 * (r + 8) ^ 2 * L ^ 5 := by ring
  have hIG_le : hInvGam ell r ≤ 2 ^ 101 * (r + 8) ^ 4 * L ^ 9 := by
    unfold hInvGam
    calc
      2 * hInvEps ell r * hInvPhi ell r
          ≤ 2 * (2 ^ 45 * (r + 8) ^ 2 * L ^ 4) * (2 ^ 55 * (r + 8) ^ 2 * L ^ 5) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hIE_le) hIP_le
      _ = 2 ^ 101 * (r + 8) ^ 4 * L ^ 9 := by ring
  unfold hRatioTail
  calc
    48 * hInvEps ell r * hInvGam ell r
        ≤ 2 ^ 10 * (2 ^ 45 * (r + 8) ^ 2 * L ^ 4) * (2 ^ 101 * (r + 8) ^ 4 * L ^ 9) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide : 48 ≤ 2 ^ 10) hIE_le) hIG_le
    _ = 2 ^ 156 * (r + 8) ^ 6 * L ^ 13 := by ring
    _ ≤ 2 ^ 156 * (r + 8) ^ 6 * (2 ^ 6 * (ell + 1)) ^ 13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 13)
    _ = 2 ^ 234 * (r + 8) ^ 6 * (ell + 1) ^ 13 := by ring

def fairCallsSmall (r ell : ℕ) : ℕ :=
  if ell < fairThreshold r then
    Coordinates.read (List.ofFn fun i : Fin (fairThreshold r) => fairCallsBound (2 ^ (35 * i.val)) r) ell
  else
    4 * (105 * ell + Nat.clog 2 (hRatioTail ell r)) + 1

theorem fairCallsSmall_eq (r ell : ℕ) (h1 : 1 ≤ ell) :
    fairCallsSmall r ell = fairCallsBound (2 ^ (35 * ell)) r := by
  unfold fairCallsSmall
  split_ifs with hlt
  · rw [Coordinates.read, List.getElem?_ofFn, dif_pos hlt]; rfl
  · have hge : fairThreshold r ≤ ell := Nat.le_of_not_lt hlt
    unfold fairCallsBound auxIterationBound auxIterationRatio
    have htail := hRatioTail_eq (r := r) h1
    have hmul : 48 * (2 ^ (35 * ell) + 1) ^ 3 * invEpsBound (2 ^ (35 * ell)) r *
        invGammaBound (2 ^ (35 * ell)) r =
        (2 ^ (35 * ell) + 1) ^ 3 * hRatioTail ell r := by
      rw [htail]; ring
    rw [hmul]
    have h3 : 3 ∣ hRatioTail ell r := by
      unfold hRatioTail
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    have hK1 : 1 < hRatioTail ell r := by
      rw [htail]
      have hrb : 1 ≤ roundBound (2 ^ (35 * ell)) r := by
        unfold roundBound
        exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
          (Nat.one_le_pow 2 _ (logCount_pos _))
      have hIE : 1 ≤ invEpsBound (2 ^ (35 * ell)) r := by
        unfold invEpsBound
        exact Nat.mul_pos (by decide) (Nat.one_le_pow 2 _ hrb)
      have hIG : 1 ≤ invGammaBound (2 ^ (35 * ell)) r := by
        unfold invGammaBound invPhiBound
        have hIP : 1 ≤ 208 * (depthBound (2 ^ (35 * ell)) r + 1) * roundBound (2 ^ (35 * ell)) r :=
          Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hrb
        exact Nat.mul_pos (Nat.mul_pos (by decide) hIE) hIP
      have hprod : 1 ≤ invEpsBound (2 ^ (35 * ell)) r * invGammaBound (2 ^ (35 * ell)) r :=
        Nat.mul_pos hIE hIG
      calc
        1 < 48 := by decide
        _ ≤ 48 * (invEpsBound (2 ^ (35 * ell)) r * invGammaBound (2 ^ (35 * ell)) r) :=
          Nat.le_mul_of_pos_right 48 hprod
        _ = 48 * invEpsBound (2 ^ (35 * ell)) r * invGammaBound (2 ^ (35 * ell)) r := by ring
    have hclog := clog_shift_exact h3 hK1 (ratioTail_le_pow r ell hge)
    rw [hclog]
    set c := Nat.clog 2 (hRatioTail ell r)
    have h35 : 3 * (35 * ell) = 105 * ell := by ring
    rw [h35]

private noncomputable def ratioTailRegion (r : ℕ) : VerifiedRegion (fun ell : ℕ => hRatioTail ell r) :=
  let r0 : VerifiedRegion (fun ell : ℕ => (ell, r)) :=
    ((verified_moving_action (fun ell : ℕ => (ell, ell))).thenDo
      (regionSecondNN (scalarRegion r))).congr (fun _ => rfl)
  let r1 : VerifiedRegion (fun z : ℕ × ℕ =>
      let L := 35 * z.1 + 2
      let rnd := 829440 * (z.2 + 8) * (L * L)
      let dep := 36 * rnd * L
      (rnd, dep)) :=
    verified_moving_action (fun z : ℕ × ℕ =>
      let L := 35 * z.1 + 2
      let rnd := 829440 * (z.2 + 8) * (L * L)
      let dep := 36 * rnd * L
      (rnd, dep))
  let r2 : VerifiedRegion (fun w : ℕ × ℕ =>
      let invPhi := 208 * (w.2 + 1) * w.1
      let invEps := 18 * (w.1 * w.1)
      let invGam := 2 * invEps * invPhi
      48 * invEps * invGam) :=
    verified_moving_action (fun w : ℕ × ℕ =>
      let invPhi := 208 * (w.2 + 1) * w.1
      let invEps := 18 * (w.1 * w.1)
      let invGam := 2 * invEps * invPhi
      48 * invEps * invGam)
  ((r0.thenDo r1).thenDo r2).congr (fun _ => rfl)

private theorem ratioTailRegion_cost (r ell : ℕ) : (ratioTailRegion r).plan.cost ell = 6 := by
  simp only [ratioTailRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    regionSecondNN_cost, scalar_cost]
  rfl

private noncomputable def ltProbe : CheckedProbe (fun z : ℕ × ℕ => z.1 < z.2) :=
  compile_checked_probe(fun z : ℕ × ℕ => z.1 < z.2)

/-- Compiled `VerifiedRegion` for `fairCallsSmall r` with `O(ell + 1)` cost! -/
theorem fairCallsRegion (r : ℕ) :
    ∃ (R : VerifiedRegion (fairCallsSmall r)) (C : ℕ),
      ∀ ell, R.plan.cost ell ≤ C * (ell + 1) := by
  let tbl : List ℕ := List.ofFn fun i : Fin (fairThreshold r) => fairCallsBound (2 ^ (35 * i.val)) r
  let rPair : VerifiedRegion (fun ell : ℕ => (ell, fairThreshold r)) :=
    ((verified_moving_action (fun ell : ℕ => (ell, ell))).thenDo
      (regionSecondNN (scalarRegion (fairThreshold r)))).congr (fun _ => rfl)
  let rSmall : VerifiedRegion (fun z : ℕ × ℕ => Coordinates.read tbl z.1) :=
    ((((verified_moving_action (fun z : ℕ × ℕ => z.1)).thenDo
      (verified_moving_action (fun ell : ℕ => (ell, ell)))).thenDo
      ((tableRegion tbl).first ℕ)).thenDo
      (verified_moving_action (fun z : List ℕ × ℕ => Coordinates.read z.1 z.2))).congr (fun _ => rfl)
  let rLarge : VerifiedRegion (fun z : ℕ × ℕ => 4 * (105 * z.1 + Nat.clog 2 (hRatioTail z.1 r)) + 1) :=
    (((((verified_moving_action (fun z : ℕ × ℕ => (z.1, z.1))).thenDo
      ((ratioTailRegion r).first ℕ)).thenDo
      (ceilLogRegion.first ℕ)).thenDo
      (verified_moving_action (fun z : ℕ × ℕ => 4 * (105 * z.2 + z.1) + 1)))).congr (fun _ => rfl)
  let rBr : VerifiedRegion (fun z : ℕ × ℕ =>
      if z.1 < z.2 then Coordinates.read tbl z.1
      else 4 * (105 * z.1 + Nat.clog 2 (hRatioTail z.1 r)) + 1) :=
    VerifiedRegion.branch (fun z : ℕ × ℕ => z.1 < z.2) ltProbe rSmall rLarge
  let R : VerifiedRegion (fairCallsSmall r) :=
    (rPair.thenDo rBr).congr (fun ell => by unfold fairCallsSmall; rfl)
  obtain ⟨Ct, hCt⟩ := hRatioTail_poly r
  let C := 2 * tbl.length + 2 * (Ct + 14) + 40
  refine ⟨R, C, fun ell => ?_⟩
  dsimp only [R, rPair, rBr, rSmall, rLarge]
  rw [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.congr_cost,
    VerifiedRegion.thenDo_cost, regionSecondNN_cost, scalar_cost, VerifiedRegion.branch_cost]
  split_ifs
  · simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      table_cost]
    change 1 + (1 + 1 + 1) + (1 + (1 + 1 + (2 * tbl.length + 3) + 1)) ≤ _
    have h2 : C ≤ C * (ell + 1) := Nat.le_mul_of_pos_right C (Nat.succ_pos ell)
    dsimp only [C] at h2 ⊢; omega
  · simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      ratioTailRegion_cost]
    have hcl : ceilLogRegion.plan.cost (hRatioTail ell r) = 2 * (hRatioTail ell r).log2 + 6 := rfl
    rw [hcl]
    have hlog : (hRatioTail ell r).log2 ≤ (Ct + 14) * (ell + 1) := by
      have hval := hCt ell
      have hpow : Ct * (ell + 1) ^ 13 ≤ 2 ^ ((Ct + 14) * (ell + 1)) := by
        have hC : Ct ≤ 2 ^ (Ct * (ell + 1)) :=
          Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
        have hd : (ell + 1) ^ 13 ≤ 2 ^ (13 * (ell + 1)) :=
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 13).trans_eq (by rw [← pow_mul, Nat.mul_comm])
        calc
          Ct * (ell + 1) ^ 13 ≤ 2 ^ (Ct * (ell + 1)) * 2 ^ (13 * (ell + 1)) := Nat.mul_le_mul hC hd
          _ = 2 ^ ((Ct + 13) * (ell + 1)) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ ((Ct + 14) * (ell + 1)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
      by_cases hz : hRatioTail ell r = 0
      · simp [hz]
      · exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr
          ((hval.trans hpow).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
    change 1 + (1 + 1 + 1) + (1 + (1 + 6 + (2 * (hRatioTail ell r).log2 + 6) + 1)) ≤ _
    have hmul : C * (ell + 1) =
        (2 * tbl.length + 40) * (ell + 1) + 2 * ((Ct + 14) * (ell + 1)) := by dsimp only [C]; ring
    have hle1 : 20 ≤ (2 * tbl.length + 40) * (ell + 1) :=
      le_trans (by decide : 20 ≤ 40) (by nlinarith only [Nat.succ_pos ell])
    omega

/-! ## 4. Complete small-word seed packet, flat-tuple O(ell + 1) DAG, & `SeedsValid` -/

abbrev PowExps := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
abbrev SeedPacket := WideSeeds × PowExps

def materializeSeeds (pkt : SeedPacket) : WideSeeds :=
  let s := pkt.1
  let e := pkt.2
  (s.1,
   (2 ^ e.1.1, 2 ^ e.1.2.1, 2 ^ e.1.2.2),
   (s.2.2.1.1, s.2.2.1.2.1, 2 ^ e.2.1),
   (s.2.2.2.1.1, 2 ^ e.2.2.1, s.2.2.2.1.2.2),
   (2 ^ e.2.2.2, s.2.2.2.2.2.1, s.2.2.2.2.2.2))

private theorem mat_B (pkt : SeedPacket) : (materializeSeeds pkt).B = 2 ^ pkt.2.1.1 := rfl
private theorem mat_Z (pkt : SeedPacket) : (materializeSeeds pkt).Z = 2 ^ pkt.2.1.2.1 := rfl
private theorem mat_kappaPow (pkt : SeedPacket) : (materializeSeeds pkt).kappaPow = 2 ^ pkt.2.1.2.2 := rfl
private theorem mat_floorScale (pkt : SeedPacket) : (materializeSeeds pkt).floorScale = 2 ^ pkt.2.2.2.2 := rfl
private theorem mat_hierWidthPow (pkt : SeedPacket) : (materializeSeeds pkt).hierWidthPow = 2 ^ pkt.2.2.2.1 := rfl

private theorem baseScale_rearr (w : WideSeeds) :
    w.baseScale =
      w.B + w.Z + w.kappaPow + w.floorScale + w.hierWidthPow +
      (w.smallSum + w.hierBudget + w.hierGameExp + w.quality + w.overlap + w.fuel + w.reps + 2) := by
  unfold WideSeeds.baseScale; ring

private theorem two_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

def seedPacketOf (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) : SeedPacket :=
  (((ell, unit, kb, wb),
    (0, 0, 0),
    (reps, fuel, 0),
    (hb, 0, r),
    (0, qual, ov)),
   ((ell, unit, kb), (capE, hw, fe)))

private theorem mat_of_ell (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).ell = ell := rfl
private theorem mat_of_unit (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).unit = unit := rfl
private theorem mat_of_kb (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).kappaBits = kb := rfl
private theorem mat_of_wb (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).widthBase = wb := rfl
private theorem mat_of_B (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).B = 2 ^ ell := rfl
private theorem mat_of_Z (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).Z = 2 ^ unit := rfl
private theorem mat_of_kPow (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).kappaPow = 2 ^ kb := rfl
private theorem mat_of_reps (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).reps = reps := rfl
private theorem mat_of_fuel (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).fuel = fuel := rfl
private theorem mat_of_hb (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).hierBudget = hb := rfl
private theorem mat_of_hw (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).hierWidthPow = 2 ^ hw := rfl
private theorem mat_of_ge (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).hierGameExp = r := rfl
private theorem mat_of_fe (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).floorScale = 2 ^ fe := rfl
private theorem mat_of_qual (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).quality = qual := rfl
private theorem mat_of_ov (ell unit kb wb reps fuel hb r qual ov fe capE hw : ℕ) :
    (materializeSeeds (seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capE hw)).overlap = ov := rfl

def seedPacket (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) : SeedPacket :=
  let r := gameExponent (a + 1)
  let kd := cutDegree a
  let fc := fairCallsSmall r ell
  let kappaBits := C_κ * (ell + 2)
  let widthBase := C_W₀ * (ell + 1)
  let sum0 := ell + kappaBits + widthBase + 1
  let unit := (kd + 1) * (C_w * (kd + 1) * sum0 + sum0)
  let reps := a * ell + 15 * ell + 2
  let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
  let hierBudget := hHierBudget ell r
  let hierWidthExp := hHierWidth ell r fc
  let floorExp := A_setup * (kd + 1) * ell
  let quality := hQuality ell r
  let overlap := hLvl ell
  let capExp := e_cap * (2 * hierWidthExp + unit + kappaBits + floorExp +
    D_cap * (ell + 1) ^ d_cap + 500)
  seedPacketOf ell unit kappaBits widthBase reps fuel hierBudget r quality overlap
    floorExp capExp hierWidthExp

private theorem seedPacket_ell (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell).2.1.1 = ell := rfl

private theorem seedPacket_unit_eq (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    let pkt := seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell
    pkt.1.1.2.1 = pkt.2.1.2.1 := rfl

private theorem seedPacket_kb_eq (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    let pkt := seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell
    pkt.1.1.2.2.1 = pkt.2.1.2.2 := rfl

private theorem seedPacket_floorExp (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell).2.2.2.2 =
      A_setup * (cutDegree a + 1) * ell := rfl

private theorem mat_smallSum_ge (pkt : SeedPacket)
    (hu : pkt.1.1.2.1 = pkt.2.1.2.1) (hk : pkt.1.1.2.2.1 = pkt.2.1.2.2) :
    pkt.2.1.2.1 + pkt.2.1.2.2 ≤ (materializeSeeds pkt).smallSum := by
  unfold WideSeeds.smallSum materializeSeeds WideSeeds.ell WideSeeds.unit WideSeeds.kappaBits
    WideSeeds.widthBase
  dsimp only; omega

private theorem seedPacket_capExp (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell : ℕ) :
    let pkt := seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell
    pkt.2.2.1 = e_cap * (2 * pkt.2.2.2.1 + pkt.2.1.2.1 + pkt.2.1.2.2 + pkt.2.2.2.2 +
      D_cap * (ell + 1) ^ d_cap + 500) := rfl

/-- Flat-tuple compiled region for `hHierBudget ell r` (`O(1)` cost!). -/
private noncomputable def hierBudgetRegion (r : ℕ) :
    VerifiedRegion (fun ell : ℕ => hHierBudget ell r) :=
  let tbl : List ℕ := [r, hRespCoeff1 r, hRespCoeff2 r]
  let r0 : VerifiedRegion (fun ell : ℕ => (35 * ell + 2, 35 * ell + 2)) :=
    verified_moving_action (fun ell : ℕ => (35 * ell + 2, 35 * ell + 2))
  let r64 : VerifiedRegion (fun z : ℕ × ℕ => (z.1 ^ 64, z.2)) := (powNatRegion 64).first ℕ
  let r10 : VerifiedRegion (fun z : ℕ × ℕ => (z.2 ^ 10, z.1, z.2)) :=
    ((verified_moving_action (fun z : ℕ × ℕ => (z.2, (z.1, z.2)))).thenDo
      ((powNatRegion 10).first (ℕ × ℕ))).congr (fun _ => rfl)
  let rTbl : VerifiedRegion (fun z : ℕ × ℕ × ℕ => (tbl, z)) :=
    ((verified_moving_action (fun z : ℕ × ℕ × ℕ => ((0 : ℕ), z))).thenDo
      ((tableRegion tbl).first (ℕ × ℕ × ℕ))).congr (fun _ => rfl)
  let rCalc1 : VerifiedRegion (fun z : List ℕ × (ℕ × ℕ × ℕ) =>
      let rv := Coordinates.read z.1 0
      let c1 := Coordinates.read z.1 1
      let c2 := Coordinates.read z.1 2
      let L10 := z.2.1; let L64 := z.2.2.1; let L := z.2.2.2
      let resp := c1 * (L64 * L10) + c2 * L64
      let pair := 64 * (729 * (rv + 8) * L + 2 * L + 1) +
        (729 * (rv + 8) * L + 2 * L + resp) * (64 * L)
      let rnd := 829440 * (rv + 8) * (L * L)
      (L, rnd, pair)) :=
    verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ) =>
      let rv := Coordinates.read z.1 0
      let c1 := Coordinates.read z.1 1
      let c2 := Coordinates.read z.1 2
      let L10 := z.2.1; let L64 := z.2.2.1; let L := z.2.2.2
      let resp := c1 * (L64 * L10) + c2 * L64
      let pair := 64 * (729 * (rv + 8) * L + 2 * L + 1) +
        (729 * (rv + 8) * L + 2 * L + resp) * (64 * L)
      let rnd := 829440 * (rv + 8) * (L * L)
      (L, rnd, pair))
  let rCalc2 : VerifiedRegion (fun w : ℕ × ℕ × ℕ =>
      let L := w.1; let rnd := w.2.1; let pair := w.2.2
      let dep := 36 * rnd * L
      let node := 32 + rnd + 4 * pair + rnd * (48 + 16 * rnd + 40 * L + 4 * pair)
      3 * L * (4 + 2 * node * (3 * dep + 2))) :=
    verified_moving_action (fun w : ℕ × ℕ × ℕ =>
      let L := w.1; let rnd := w.2.1; let pair := w.2.2
      let dep := 36 * rnd * L
      let node := 32 + rnd + 4 * pair + rnd * (48 + 16 * rnd + 40 * L + 4 * pair)
      3 * L * (4 + 2 * node * (3 * dep + 2)))
  (((((r0.thenDo r64).thenDo r10).thenDo rTbl).thenDo rCalc1).thenDo rCalc2).congr (fun ell => by
    simp only [hHierBudget, hL, hRnd, hDep, tbl, Coordinates.read,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hpow : (35 * ell + 2) ^ 64 * (35 * ell + 2) ^ 10 = (35 * ell + 2) ^ 74 := by
      rw [← pow_add]
    rw [hpow])

private theorem hierBudgetRegion_cost_le (r ell : ℕ) :
    (hierBudgetRegion r).plan.cost ell ≤ 180 := by
  simp only [hierBudgetRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, table_cost]
  have h64 := powNatRegion_cost_le 64 (35 * ell + 2)
  have h10 := powNatRegion_cost_le 10 (35 * ell + 2)
  change 1 + (powNatRegion 64).plan.cost (35 * ell + 2) +
    (1 + (powNatRegion 10).plan.cost (35 * ell + 2)) +
    (1 + (2 * 3 + 3)) + 1 + 1 ≤ 180
  omega

/-- Flat-tuple compiled region for `(hHierWidth ell r fc, hQuality ell r)` (`O(1)` cost!).
Every intermediate state has at most 6 flat `ℕ`s (zero deep nesting!). -/
private noncomputable def hierWidthQualRegion (r : ℕ) :
    VerifiedRegion (fun z : ℕ × ℕ => (hHierWidth z.1 r z.2, hQuality z.1 r)) :=
  -- Step 0: load `r`
  let s0 : VerifiedRegion (fun z : ℕ × ℕ => (z.1, z.2, r)) :=
    (((verified_moving_action (fun z : ℕ × ℕ => ((0 : ℕ), z))).thenDo
      ((scalarRegion r).first (ℕ × ℕ))).thenDo
      (verified_moving_action (fun w : ℕ × (ℕ × ℕ) => (w.2.1, w.2.2, w.1)))).congr (fun _ => rfl)
  -- Step 1: `(ell, fc, r) ↦ (ell, fc, r, rnd, dep)`
  let s1 := verified_moving_action (fun z : ℕ × ℕ × ℕ =>
    let ell := z.1; let fc := z.2.1; let rv := z.2.2
    let L := 35 * ell + 2
    let rnd := 829440 * (rv + 8) * (L * L)
    let dep := 36 * rnd * L
    (ell, fc, rv, rnd, dep))
  -- Step 2: compute `(qual, invEps, invGam)` keeping `(ell, fc, r, rnd, dep)` via 2 flat groups
  let s2 := verified_moving_action (fun w : ℕ × ℕ × ℕ × ℕ × ℕ =>
    let ell := w.1; let fc := w.2.1; let rv := w.2.2.1; let rnd := w.2.2.2.1; let dep := w.2.2.2.2
    let lvl := 1 + 3 * (35 * ell + 2)
    let invPhi := 208 * (dep + 1) * rnd
    let K := 4 * rnd + 1
    let invEps := 18 * (rnd * rnd)
    let invGam := 2 * invEps * invPhi
    let qual := 16 * (lvl * lvl) * max 1 (dep * (6 * rnd * invPhi)) * max 1 (2 * dep * K)
    ((ell, fc, rv, rnd), (dep, qual, invEps, invGam)))
  -- Step 3: compute `(resMWU, corrMWU)` keeping `(ell, fc, r, rnd, dep, qual)`
  let s3 := verified_moving_action (fun w : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
    let ell := w.1.1; let fc := w.1.2.1; let rv := w.1.2.2.1; let rnd := w.1.2.2.2
    let dep := w.2.1; let qual := w.2.2.1; let invEps := w.2.2.2.1; let invGam := w.2.2.2.2
    let L := 35 * ell + 2
    let K := 4 * rnd + 1
    let aq := 1 + (3 + 2 * (2 * rnd + 2 * dep * K + 2)) * (qual + 1) * invGam
    let t1 := 36 * (24 * fc * aq * invEps)
    let t2 := 72 * aq
    ((ell, fc, rv, rnd), (dep, qual, 8 * L * (t1 * t1), 8 * L * (t2 * t2))))
  -- Step 4: compute `(b, fm)` keeping `(ell, fc, rnd, qual, resMWU, corrMWU)`
  let s4 := verified_moving_action (fun w : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
    let ell := w.1.1; let fc := w.1.2.1; let rv := w.1.2.2.1; let rnd := w.1.2.2.2
    let dep := w.2.1; let qual := w.2.2.1; let resMWU := w.2.2.2.1; let corrMWU := w.2.2.2.2
    let L := 35 * ell + 2
    let lvl := 1 + 3 * L
    let bf := (60 * ell + 1) + 10000000 * (rnd + dep + lvl + 13) +
      (6 + 3 * (rnd + 1) + (rv + 5) * L) + rnd + resMWU + corrMWU + L + 4
    let b := 20 * bf
    let fm := 128 * ((b + 1) * (b + 1)) * (fc + 1)
    ((ell, fc, rnd, qual), (b, fm, resMWU, corrMWU)))
  -- Step 5: compute `(pb, err, gr)` and `(rb1, rb2)` and final `(hw, qual)`
  let s5 := verified_moving_action (fun w : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
    let ell := w.1.1; let fc := w.1.2.1; let rnd := w.1.2.2.1; let qual := w.1.2.2.2
    let b := w.2.1; let fm := w.2.2.1; let resMWU := w.2.2.2.1; let corrMWU := w.2.2.2.2
    let pb := ((fm + 1) + (b + (fm + 1)) + 4) + (fm + 6)
    let err := b + (fm + 1) + 1
    let gr := fm + (b + err) + 1 + 2 * pb + 2
    ((ell, fc, rnd, qual), (b, fm, pb, err, 1 + resMWU * gr, 1 + corrMWU * gr)))
  let s6 := verified_moving_action (fun w : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let ell := w.1.1; let fc := w.1.2.1; let rnd := w.1.2.2.1; let qual := w.1.2.2.2
    let b := w.2.1; let fm := w.2.2.1; let pb := w.2.2.2.1
    let err := w.2.2.2.2.1; let k1 := w.2.2.2.2.2.1; let k2 := w.2.2.2.2.2.2
    let ov := 1 + 3 * (35 * ell + 2) + 2
    let rb1 := pb + ((ov + 1) * (k1 + k1 + 1 + pb + 1) + fm + (b + err) + 1)
    let rb2 := pb + ((ov + 1) * (k2 + k2 + 1 + pb + 1) + fm + (b + err) + 1)
    let fb := 4 * fm + 6 + rb1 + rb2
    let fo := b + (1 + b) * fc + (b + 5) + (1 + b) * b + (4 * b + 26)
    let nb := b + fb + fo + fm
    (4000000 * nb * (rnd + 1) + 60 * ell + 1, qual))
  ((((((s0.thenDo s1).thenDo s2).thenDo s3).thenDo s4).thenDo s5).thenDo s6).congr (fun _ => rfl)

private theorem hierWidthQualRegion_cost (r : ℕ) (z : ℕ × ℕ) :
    (hierWidthQualRegion r).plan.cost z = 9 := by
  simp only [hierWidthQualRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, scalar_cost]
  rfl

/-- Compiled `VerifiedRegion` for `seedPacket` with `O(ell + 1)` cost! -/
theorem seedPacket_region (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap : ℕ) :
    ∃ (R : VerifiedRegion (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap)) (C : ℕ),
      ∀ ell, R.plan.cost ell ≤ C * (ell + 1) := by
  let r := gameExponent (a + 1)
  let kd := cutDegree a
  obtain ⟨Rfc, Cfc, hfc⟩ := fairCallsRegion r
  let rPair : VerifiedRegion (fun ell : ℕ => (ell, fairCallsSmall r ell)) :=
    ((verified_moving_action (fun ell : ℕ => (ell, ell))).thenDo (regionSecondNN Rfc)).congr
      (fun _ => rfl)
  -- Compute `(hb, (ell, fc))`
  let rHB : VerifiedRegion (fun z : ℕ × ℕ => (hHierBudget z.1 r, z)) :=
    ((verified_moving_action (fun z : ℕ × ℕ => (z.1, z))).thenDo
      ((hierBudgetRegion r).first (ℕ × ℕ))).congr (fun _ => rfl)
  -- Compute `((hw, qual), (hb, ell))`
  let rHWQ : VerifiedRegion (fun w : ℕ × (ℕ × ℕ) =>
      ((hHierWidth w.2.1 r w.2.2, hQuality w.2.1 r), (w.1, w.2.1))) :=
    ((verified_moving_action (fun w : ℕ × (ℕ × ℕ) => (w.2, (w.1, w.2.1)))).thenDo
      ((hierWidthQualRegion r).first (ℕ × ℕ))).congr (fun _ => rfl)
  -- Compute `((ell + 1) ^ d_cap, (hw, qual, hb, ell))`
  let rPow : VerifiedRegion (fun u : (ℕ × ℕ) × (ℕ × ℕ) =>
      ((u.2.2 + 1) ^ d_cap, (u.1.1, u.1.2, u.2.1, u.2.2))) :=
    ((verified_moving_action (fun u : (ℕ × ℕ) × (ℕ × ℕ) =>
      (u.2.2 + 1, (u.1.1, u.1.2, u.2.1, u.2.2)))).thenDo
      ((powNatRegion d_cap).first (ℕ × ℕ × ℕ × ℕ))).congr (fun _ => rfl)
  -- Load constant parameters via `tableRegion`
  let consts : List ℕ := [r, kd, a, A_setup, C_w, C_κ, C_W₀, D_cap, e_cap]
  let rConsts : VerifiedRegion (fun v : ℕ × (ℕ × ℕ × ℕ × ℕ) => (consts, v)) :=
    ((verified_moving_action (fun v : ℕ × (ℕ × ℕ × ℕ × ℕ) => ((0 : ℕ), v))).thenDo
      ((tableRegion consts).first (ℕ × (ℕ × ℕ × ℕ × ℕ)))).congr (fun _ => rfl)
  -- Assemble `SeedPacket` in 2 tiny flat steps!
  let rPack1 : VerifiedRegion (fun v : List ℕ × (ℕ × (ℕ × ℕ × ℕ × ℕ)) =>
      let cs := v.1; let powVal := v.2.1
      let hw := v.2.2.1; let qual := v.2.2.2.1; let hb := v.2.2.2.2.1; let ell := v.2.2.2.2.2
      let rv := Coordinates.read cs 0; let kdv := Coordinates.read cs 1
      let av := Coordinates.read cs 2; let As := Coordinates.read cs 3
      let Cwv := Coordinates.read cs 4; let Ckv := Coordinates.read cs 5
      let CW0v := Coordinates.read cs 6; let Dcv := Coordinates.read cs 7
      let ecv := Coordinates.read cs 8
      let kb := Ckv * (ell + 2)
      let wb := CW0v * (ell + 1)
      let sum0 := ell + kb + wb + 1
      let unit := (kdv + 1) * (Cwv * (kdv + 1) * sum0 + sum0)
      let fe := As * (kdv + 1) * ell
      let capE := ecv * (2 * hw + unit + kb + fe + Dcv * powVal + 500)
      ((ell, unit, kb, wb), (av, rv, hb, hw), (qual, fe, capE))) :=
    verified_moving_action (fun v : List ℕ × (ℕ × (ℕ × ℕ × ℕ × ℕ)) =>
      let cs := v.1; let powVal := v.2.1
      let hw := v.2.2.1; let qual := v.2.2.2.1; let hb := v.2.2.2.2.1; let ell := v.2.2.2.2.2
      let rv := Coordinates.read cs 0; let kdv := Coordinates.read cs 1
      let av := Coordinates.read cs 2; let As := Coordinates.read cs 3
      let Cwv := Coordinates.read cs 4; let Ckv := Coordinates.read cs 5
      let CW0v := Coordinates.read cs 6; let Dcv := Coordinates.read cs 7
      let ecv := Coordinates.read cs 8
      let kb := Ckv * (ell + 2)
      let wb := CW0v * (ell + 1)
      let sum0 := ell + kb + wb + 1
      let unit := (kdv + 1) * (Cwv * (kdv + 1) * sum0 + sum0)
      let fe := As * (kdv + 1) * ell
      let capE := ecv * (2 * hw + unit + kb + fe + Dcv * powVal + 500)
      ((ell, unit, kb, wb), (av, rv, hb, hw), (qual, fe, capE)))
  let rPack2 : VerifiedRegion (fun u : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      let ell := u.1.1; let unit := u.1.2.1; let kb := u.1.2.2.1; let wb := u.1.2.2.2
      let av := u.2.1.1; let rv := u.2.1.2.1; let hb := u.2.1.2.2.1; let hw := u.2.1.2.2.2
      let qual := u.2.2.1; let fe := u.2.2.2.1; let capE := u.2.2.2.2
      let reps := av * ell + 15 * ell + 2
      let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
      let ov := 1 + 3 * (35 * ell + 2)
      (((ell, unit, kb, wb), (0, 0, 0), (reps, fuel, 0), (hb, 0, rv), (0, qual, ov)),
       ((ell, unit, kb), (capE, hw, fe)))) :=
    verified_moving_action (fun u : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      let ell := u.1.1; let unit := u.1.2.1; let kb := u.1.2.2.1; let wb := u.1.2.2.2
      let av := u.2.1.1; let rv := u.2.1.2.1; let hb := u.2.1.2.2.1; let hw := u.2.1.2.2.2
      let qual := u.2.2.1; let fe := u.2.2.2.1; let capE := u.2.2.2.2
      let reps := av * ell + 15 * ell + 2
      let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
      let ov := 1 + 3 * (35 * ell + 2)
      (((ell, unit, kb, wb), (0, 0, 0), (reps, fuel, 0), (hb, 0, rv), (0, qual, ov)),
       ((ell, unit, kb), (capE, hw, fe))))
  let R : VerifiedRegion (seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap) :=
    ((((((rPair.thenDo rHB).thenDo rHWQ).thenDo rPow).thenDo rConsts).thenDo rPack1).thenDo rPack2).congr
      (fun ell => by dsimp only [seedPacket, seedPacketOf, consts, hLvl, hL, Coordinates.read]; rfl)
  refine ⟨R, Cfc + 2 * d_cap + 250, fun ell => ?_⟩
  dsimp only [R, rPair, rHB, rHWQ, rPow, rConsts, rPack1, rPack2]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    regionSecondNN_cost, table_cost, hierWidthQualRegion_cost]
  have h0 := hfc ell
  have hhb := hierBudgetRegion_cost_le r ell
  have hp := powNatRegion_cost_le d_cap (ell + 1)
  have hcl : consts.length = 9 := rfl
  rw [hcl]
  change 1 + (1 + Rfc.plan.cost ell + 1) +
    (1 + (hierBudgetRegion r).plan.cost ell) +
    (1 + 9) +
    (1 + (powNatRegion d_cap).plan.cost (ell + 1)) +
    (1 + (2 * 9 + 3)) + 1 + 1 ≤ _
  have h1 : (2 * d_cap + 250) ≤ (2 * d_cap + 250) * (ell + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos ell)
  have hmul : (Cfc + 2 * d_cap + 250) * (ell + 1) =
      Cfc * (ell + 1) + (2 * d_cap + 250) * (ell + 1) := by ring
  omega

/-! ### Explicit polynomial envelopes for `hHierBudget`, `hHierWidth`, `hQuality` -/

private theorem poly_mono {x C d1 d2 ell : ℕ} (hx : x ≤ C * (ell + 1) ^ d1) (hd : d1 ≤ d2) :
    x ≤ C * (ell + 1) ^ d2 :=
  hx.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos ell) hd))

private theorem poly_add1 {x C d ell : ℕ} (hx : x ≤ C * (ell + 1) ^ d) :
    x + 1 ≤ (C + 1) * (ell + 1) ^ d := by
  have h1 : 1 ≤ (ell + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos ell)
  rw [Nat.add_mul, Nat.one_mul]; omega

private theorem poly_add {x y Cx Cy d ell : ℕ}
    (hx : x ≤ Cx * (ell + 1) ^ d) (hy : y ≤ Cy * (ell + 1) ^ d) :
    x + y ≤ (Cx + Cy) * (ell + 1) ^ d := by
  rw [Nat.add_mul]; exact Nat.add_le_add hx hy

private theorem poly_mul {x y Cx Cy dx dy ell : ℕ}
    (hx : x ≤ Cx * (ell + 1) ^ dx) (hy : y ≤ Cy * (ell + 1) ^ dy) :
    x * y ≤ (Cx * Cy) * (ell + 1) ^ (dx + dy) := by
  calc
    x * y ≤ (Cx * (ell + 1) ^ dx) * (Cy * (ell + 1) ^ dy) := Nat.mul_le_mul hx hy
    _ = (Cx * Cy) * (ell + 1) ^ (dx + dy) := by
      rw [pow_add]; generalize (ell + 1) ^ dx = A; generalize (ell + 1) ^ dy = B; ring

private theorem poly_mul_eq {x y Cx Cy dx dy dz ell : ℕ}
    (hx : x ≤ Cx * (ell + 1) ^ dx) (hy : y ≤ Cy * (ell + 1) ^ dy) (hd : dx + dy = dz) :
    x * y ≤ (Cx * Cy) * (ell + 1) ^ dz := by
  subst hd; exact poly_mul hx hy

private theorem poly_envelopes (r : ℕ) :
    ∃ (Chb Chw Cq d_env : ℕ), 5 ≤ d_env ∧
      ∀ ell fc, fc ≤ 729 * (r + 8) * 37 * (ell + 1) →
        hHierBudget ell r ≤ Chb * (ell + 1) ^ d_env ∧
        hQuality ell r ≤ Cq * (ell + 1) ^ d_env ∧
        hHierWidth ell r fc ≤ Chw * (ell + 1) ^ d_env := by
  have hL_b : ∀ ell, hL ell ≤ 37 * (ell + 1) ^ 1 := fun ell => by unfold hL; simp; omega
  have hLvl_b : ∀ ell, hLvl ell ≤ 120 * (ell + 1) ^ 1 := fun ell => by unfold hLvl hL; simp; omega
  let cRnd := 829440 * (r + 8) * 37 ^ 2
  have hRnd_b : ∀ ell, hRnd ell r ≤ cRnd * (ell + 1) ^ 2 := fun ell => by
    unfold hRnd; rw [← sq]
    calc
      829440 * (r + 8) * (hL ell) ^ 2
          ≤ 829440 * (r + 8) * (37 * (ell + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using hL_b ell) 2)
      _ = cRnd * (ell + 1) ^ 2 := by dsimp only [cRnd]; rw [mul_pow]; ring
  let cDep := 36 * cRnd * 37 + 1
  have hDep1_b : ∀ ell, hDep ell r + 1 ≤ cDep * (ell + 1) ^ 3 := fun ell => by
    have h0 : hDep ell r ≤ (36 * cRnd * 37) * (ell + 1) ^ 3 := by
      unfold hDep
      have h1 : 36 * hRnd ell r ≤ (36 * cRnd) * (ell + 1) ^ 2 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 36 (hRnd_b ell)
      exact poly_mul h1 (hL_b ell)
    exact poly_add1 h0
  let cIP := 208 * cDep * cRnd
  have hIP_b : ∀ ell, hInvPhi ell r ≤ cIP * (ell + 1) ^ 5 := fun ell => by
    unfold hInvPhi
    have h1 : 208 * (hDep ell r + 1) ≤ (208 * cDep) * (ell + 1) ^ 3 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 208 (hDep1_b ell)
    exact poly_mul h1 (hRnd_b ell)
  let cK := 4 * cRnd + 1
  have hK_b : ∀ ell, hK ell r ≤ cK * (ell + 1) ^ 2 := fun ell => by
    unfold hK
    have h1 : 4 * hRnd ell r ≤ (4 * cRnd) * (ell + 1) ^ 2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (hRnd_b ell)
    exact poly_add1 h1
  let cIE := 18 * cRnd * cRnd
  have hIE_b : ∀ ell, hInvEps ell r ≤ cIE * (ell + 1) ^ 4 := fun ell => by
    unfold hInvEps
    have h1 := poly_mul (hRnd_b ell) (hRnd_b ell)
    calc 18 * (hRnd ell r * hRnd ell r) ≤ 18 * ((cRnd * cRnd) * (ell + 1) ^ 4) := Nat.mul_le_mul_left _ h1
      _ = cIE * (ell + 1) ^ 4 := by dsimp only [cIE]; ring
  let cIG := 2 * cIE * cIP
  have hIG_b : ∀ ell, hInvGam ell r ≤ cIG * (ell + 1) ^ 9 := fun ell => by
    unfold hInvGam
    have h1 : 2 * hInvEps ell r ≤ (2 * cIE) * (ell + 1) ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (hIE_b ell)
    exact poly_mul h1 (hIP_b ell)
  -- `hHierBudget` (degree 81 ≤ 250): abstract `hRespCoeff1 r`, `hRespCoeff2 r`, `37^74`, `37^64`
  -- so Lean never reduces 100-digit numerals during `isDefEq`!
  have hHB_exists : ∃ Chb : ℕ, ∀ ell, hHierBudget ell r ≤ Chb * (ell + 1) ^ 250 := by
    generalize hK1 : hRespCoeff1 r = K1
    generalize hK2 : hRespCoeff2 r = K2
    generalize hP74 : (37 : ℕ) ^ 74 = P74
    generalize hP64 : (37 : ℕ) ^ 64 = P64
    let cResp := K1 * P74 + K2 * P64
    let cLin := 729 * (r + 8) * 37 + 74
    let cPair := 64 * (cLin + 1) + (cLin + cResp) * (64 * 37)
    let cNode := 32 + cRnd + 4 * cPair + cRnd * (48 + 16 * cRnd + 40 * 37 + 4 * cPair)
    let cLvlP := 2 * cNode * (3 * cDep + 2)
    let Chb := 3 * 37 * (4 + cLvlP)
    refine ⟨Chb, fun ell => ?_⟩
    have hDep_b : hDep ell r ≤ cDep * (ell + 1) ^ 3 := Nat.le_trans (Nat.le_succ _) (hDep1_b ell)
    unfold hHierBudget
    rw [hK1, hK2]
    have hL74 : (hL ell) ^ 74 ≤ P74 * (ell + 1) ^ 74 := by
      have := Nat.pow_le_pow_left (by simpa using hL_b ell : hL ell ≤ 37 * (ell + 1)) 74
      rwa [mul_pow, hP74] at this
    have hL64 : (hL ell) ^ 64 ≤ P64 * (ell + 1) ^ 74 := by
      have := Nat.pow_le_pow_left (by simpa using hL_b ell : hL ell ≤ 37 * (ell + 1)) 64
      rw [mul_pow, hP64] at this
      exact poly_mono this (by decide : 64 ≤ 74)
    have hresp : K1 * (hL ell) ^ 74 + K2 * (hL ell) ^ 64 ≤ cResp * (ell + 1) ^ 74 := by
      have ha : K1 * (hL ell) ^ 74 ≤ (K1 * P74) * (ell + 1) ^ 74 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hL74
      have hb : K2 * (hL ell) ^ 64 ≤ (K2 * P64) * (ell + 1) ^ 74 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hL64
      exact poly_add ha hb
    have hlin : 729 * (r + 8) * hL ell + 2 * hL ell ≤ cLin * (ell + 1) ^ 1 := by
      have h1 : 729 * (r + 8) * hL ell ≤ (729 * (r + 8) * 37) * (ell + 1) ^ 1 := by
        calc
          729 * (r + 8) * hL ell ≤ 729 * (r + 8) * (37 * (ell + 1) ^ 1) :=
            Nat.mul_le_mul_left _ (hL_b ell)
          _ = (729 * (r + 8) * 37) * (ell + 1) ^ 1 := by ring
      have h2 : 2 * hL ell ≤ 74 * (ell + 1) ^ 1 := by
        have := hL_b ell; simp at this ⊢; omega
      exact poly_add h1 h2
    have hpair : 64 * (729 * (r + 8) * hL ell + 2 * hL ell + 1) +
        (729 * (r + 8) * hL ell + 2 * hL ell +
          (K1 * (hL ell) ^ 74 + K2 * (hL ell) ^ 64)) * (64 * hL ell) ≤
        cPair * (ell + 1) ^ 75 := by
      have ha1 : 64 * (729 * (r + 8) * hL ell + 2 * hL ell + 1) ≤ (64 * (cLin + 1)) * (ell + 1) ^ 1 :=
        (Nat.mul_le_mul_left 64 (poly_add1 hlin)).trans_eq (Nat.mul_assoc 64 (cLin + 1) _).symm
      have ha : 64 * (729 * (r + 8) * hL ell + 2 * hL ell + 1) ≤ (64 * (cLin + 1)) * (ell + 1) ^ 75 :=
        poly_mono ha1 (by decide : 1 ≤ 75)
      have hlin74 := poly_mono hlin (by decide : 1 ≤ 74)
      have hsum74 := poly_add hlin74 hresp
      have h64L : 64 * hL ell ≤ (64 * 37) * (ell + 1) ^ 1 :=
        (Nat.mul_le_mul_left 64 (hL_b ell)).trans_eq (Nat.mul_assoc 64 37 _).symm
      have hb : _ ≤ ((cLin + cResp) * (64 * 37)) * (ell + 1) ^ 75 :=
        poly_mul_eq hsum74 h64L (by decide)
      exact poly_add ha hb
    set pair := 64 * (729 * (r + 8) * hL ell + 2 * hL ell + 1) +
      (729 * (r + 8) * hL ell + 2 * hL ell +
        (K1 * (hL ell) ^ 74 + K2 * (hL ell) ^ 64)) * (64 * hL ell)
    have hnode : 32 + hRnd ell r + 4 * pair +
        hRnd ell r * (48 + 16 * hRnd ell r + 40 * hL ell + 4 * pair) ≤ cNode * (ell + 1) ^ 77 := by
      have h32 : 32 ≤ 32 * (ell + 1) ^ 77 := Nat.le_mul_of_pos_right 32 (Nat.one_le_pow _ _ (Nat.succ_pos _))
      have hr77 := poly_mono (hRnd_b ell) (by decide : 2 ≤ 77)
      have hp75 : 4 * pair ≤ (4 * cPair) * (ell + 1) ^ 75 :=
        (Nat.mul_le_mul_left 4 hpair).trans_eq (Nat.mul_assoc 4 cPair _).symm
      have hp77 : 4 * pair ≤ (4 * cPair) * (ell + 1) ^ 77 := poly_mono hp75 (by decide : 75 ≤ 77)
      have hinner : 48 + 16 * hRnd ell r + 40 * hL ell + 4 * pair ≤
          (48 + 16 * cRnd + 40 * 37 + 4 * cPair) * (ell + 1) ^ 75 := by
        have h48 : 48 ≤ 48 * (ell + 1) ^ 75 := Nat.le_mul_of_pos_right 48 (Nat.one_le_pow _ _ (Nat.succ_pos _))
        have h16a : 16 * hRnd ell r ≤ (16 * cRnd) * (ell + 1) ^ 2 :=
          (Nat.mul_le_mul_left 16 (hRnd_b ell)).trans_eq (Nat.mul_assoc 16 cRnd _).symm
        have h16 : 16 * hRnd ell r ≤ (16 * cRnd) * (ell + 1) ^ 75 := poly_mono h16a (by decide : 2 ≤ 75)
        have h40a : 40 * hL ell ≤ (40 * 37) * (ell + 1) ^ 1 :=
          (Nat.mul_le_mul_left 40 (hL_b ell)).trans_eq (Nat.mul_assoc 40 37 _).symm
        have h40 : 40 * hL ell ≤ (40 * 37) * (ell + 1) ^ 75 := poly_mono h40a (by decide : 1 ≤ 75)
        exact poly_add (poly_add (poly_add h48 h16) h40) hp75
      have hmul : _ ≤ (cRnd * (48 + 16 * cRnd + 40 * 37 + 4 * cPair)) * (ell + 1) ^ 77 :=
        poly_mul_eq (hRnd_b ell) hinner (by decide)
      exact poly_add (poly_add (poly_add h32 hr77) hp77) hmul
    set node := 32 + hRnd ell r + 4 * pair +
      hRnd ell r * (48 + 16 * hRnd ell r + 40 * hL ell + 4 * pair)
    have hlvlP : 2 * node * (3 * hDep ell r + 2) ≤ cLvlP * (ell + 1) ^ 80 := by
      have h2n : 2 * node ≤ (2 * cNode) * (ell + 1) ^ 77 :=
        (Nat.mul_le_mul_left 2 hnode).trans_eq (Nat.mul_assoc 2 cNode _).symm
      have h3d : 3 * hDep ell r + 2 ≤ (3 * cDep + 2) * (ell + 1) ^ 3 := by
        have h1 : 3 * hDep ell r ≤ (3 * cDep) * (ell + 1) ^ 3 :=
          (Nat.mul_le_mul_left 3 hDep_b).trans_eq (Nat.mul_assoc 3 cDep _).symm
        have h2 : 2 ≤ 2 * (ell + 1) ^ 3 := Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ _ (Nat.succ_pos _))
        exact poly_add h1 h2
      exact poly_mul_eq h2n h3d (by decide)
    have h4 : 4 + 2 * node * (3 * hDep ell r + 2) ≤ (4 + cLvlP) * (ell + 1) ^ 80 := by
      have h4p : 4 ≤ 4 * (ell + 1) ^ 80 := Nat.le_mul_of_pos_right 4 (Nat.one_le_pow _ _ (Nat.succ_pos _))
      exact poly_add h4p hlvlP
    have h3L : 3 * hL ell ≤ (3 * 37) * (ell + 1) ^ 1 :=
      (Nat.mul_le_mul_left 3 (hL_b ell)).trans_eq (Nat.mul_assoc 3 37 _).symm
    exact poly_mono (poly_mul_eq h3L h4 (by decide)) (by decide : 81 ≤ 250)
  obtain ⟨Chb, hHB_all⟩ := hHB_exists
  -- `hQuality` (degree 17)
  have hQ_ex : ∃ Cq : ℕ, ∀ ell, hQuality ell r ≤ Cq * (ell + 1) ^ 17 := by
    let cQ1 := 6 * cDep * cRnd * cIP + 1
    let cQ2 := 2 * cDep * cK + 1
    refine ⟨16 * 120 * 120 * cQ1 * cQ2, fun ell => ?_⟩
    have hDep_b : hDep ell r ≤ cDep * (ell + 1) ^ 3 := Nat.le_trans (Nat.le_succ _) (hDep1_b ell)
    unfold hQuality
    have hl2 : 16 * (hLvl ell * hLvl ell) ≤ (16 * 120 * 120) * (ell + 1) ^ 2 := by
      have hsq := poly_mul (hLvl_b ell) (hLvl_b ell)
      calc 16 * (hLvl ell * hLvl ell) ≤ 16 * ((120 * 120) * (ell + 1) ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = (16 * 120 * 120) * (ell + 1) ^ 2 := by ring
    have hm1 : max 1 (hDep ell r * (6 * hRnd ell r * hInvPhi ell r)) ≤ cQ1 * (ell + 1) ^ 10 := by
      have ha : 1 ≤ cQ1 * (ell + 1) ^ 10 :=
        Nat.mul_pos (by dsimp only [cQ1]; omega) (Nat.one_le_pow _ _ (Nat.succ_pos _))
      have hb : hDep ell r * (6 * hRnd ell r * hInvPhi ell r) ≤ (6 * cDep * cRnd * cIP) * (ell + 1) ^ 10 := by
        have h6 : 6 * hRnd ell r ≤ (6 * cRnd) * (ell + 1) ^ 2 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (hRnd_b ell)
        have hprod := poly_mul hDep_b (poly_mul h6 (hIP_b ell))
        calc
          _ ≤ (cDep * (6 * cRnd * cIP)) * (ell + 1) ^ 10 := hprod
          _ = (6 * cDep * cRnd * cIP) * (ell + 1) ^ 10 := by ring
      exact max_le ha (hb.trans (Nat.mul_le_mul_right _ (by dsimp only [cQ1]; omega)))
    have hm2 : max 1 (2 * hDep ell r * hK ell r) ≤ cQ2 * (ell + 1) ^ 5 := by
      have ha : 1 ≤ cQ2 * (ell + 1) ^ 5 :=
        Nat.mul_pos (by dsimp only [cQ2]; omega) (Nat.one_le_pow _ _ (Nat.succ_pos _))
      have hb : 2 * hDep ell r * hK ell r ≤ (2 * cDep * cK) * (ell + 1) ^ 5 := by
        have h2 : 2 * hDep ell r ≤ (2 * cDep) * (ell + 1) ^ 3 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hDep_b
        exact poly_mul h2 (hK_b ell)
      exact max_le ha (hb.trans (Nat.mul_le_mul_right _ (by dsimp only [cQ2]; omega)))
    exact poly_mul_eq (poly_mul_eq hl2 hm1 (by decide : 2 + 10 = 12)) hm2 (by decide : 12 + 5 = 17)
  obtain ⟨Cq, hQ17⟩ := hQ_ex
  -- `hAuxQual` (degree 31)
  have hAQ_ex : ∃ cAQ : ℕ, ∀ ell, hAuxQual ell r ≤ cAQ * (ell + 1) ^ 31 := by
    refine ⟨1 + (3 + 2 * (2 * cRnd + 2 * cDep * cK + 2)) * (Cq + 1) * cIG, fun ell => ?_⟩
    have hDep_b : hDep ell r ≤ cDep * (ell + 1) ^ 3 := Nat.le_trans (Nat.le_succ _) (hDep1_b ell)
    unfold hAuxQual
    have hmid : 3 + 2 * (2 * hRnd ell r + 2 * hDep ell r * hK ell r + 2) ≤
        (3 + 2 * (2 * cRnd + 2 * cDep * cK + 2)) * (ell + 1) ^ 5 := by
      have h1_5 : 1 ≤ (ell + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hr5 : 2 * hRnd ell r ≤ (2 * cRnd) * (ell + 1) ^ 5 :=
        poly_mono (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (hRnd_b ell)) (by decide : 2 ≤ 5)
      have hdk : 2 * hDep ell r * hK ell r ≤ (2 * cDep * cK) * (ell + 1) ^ 5 := by
        have h2 : 2 * hDep ell r ≤ (2 * cDep) * (ell + 1) ^ 3 := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hDep_b
        exact poly_mul h2 (hK_b ell)
      have hdist : (3 + 2 * (2 * cRnd + 2 * cDep * cK + 2)) * (ell + 1) ^ 5 =
          3 * (ell + 1) ^ 5 + 2 * ((2 * cRnd) * (ell + 1) ^ 5 + (2 * cDep * cK) * (ell + 1) ^ 5 +
            2 * (ell + 1) ^ 5) := by ring
      omega
    have hprod : _ ≤ ((3 + 2 * (2 * cRnd + 2 * cDep * cK + 2)) * (Cq + 1) * cIG) * (ell + 1) ^ 31 :=
      poly_mul_eq (poly_mul_eq hmid (poly_add1 (hQ17 ell)) (by decide : 5 + 17 = 22)) (hIG_b ell) (by decide : 22 + 9 = 31)
    have h1_31 : 1 ≤ 1 * (ell + 1) ^ 31 := by simpa using Nat.one_le_pow 31 (ell + 1) (Nat.succ_pos _)
    exact poly_add h1_31 hprod
  obtain ⟨cAQ, hAQ⟩ := hAQ_ex
  let cFC := 729 * (r + 8) * 37
  -- `hResMWU` (degree 73)
  have hRes_ex : ∃ cRes : ℕ, ∀ ell fc, fc ≤ cFC * (ell + 1) →
      hResMWU ell r fc ≤ cRes * (ell + 1) ^ 73 := by
    let cT1 := 36 * (24 * cFC * cAQ * cIE)
    refine ⟨8 * 37 * (cT1 * cT1), fun ell fc hfc => ?_⟩
    have hfc1 : fc ≤ cFC * (ell + 1) ^ 1 := by simpa using hfc
    unfold hResMWU
    have ht1 : 36 * (24 * fc * hAuxQual ell r * hInvEps ell r) ≤ cT1 * (ell + 1) ^ 36 := by
      have h24 : 24 * fc ≤ (24 * cFC) * (ell + 1) ^ 1 :=
        (Nat.mul_le_mul_left 24 hfc1).trans_eq (Nat.mul_assoc 24 cFC _).symm
      have hp : _ ≤ (24 * cFC * cAQ * cIE) * (ell + 1) ^ 36 :=
        poly_mul_eq (poly_mul_eq h24 (hAQ ell) (by decide : 1 + 31 = 32)) (hIE_b ell) (by decide : 32 + 4 = 36)
      exact (Nat.mul_le_mul_left 36 hp).trans_eq (Nat.mul_assoc 36 _ _).symm
    have h8L : 8 * hL ell ≤ (8 * 37) * (ell + 1) ^ 1 :=
      (Nat.mul_le_mul_left 8 (hL_b ell)).trans_eq (Nat.mul_assoc 8 37 _).symm
    exact poly_mul_eq h8L (poly_mul_eq ht1 ht1 (by decide : 36 + 36 = 72)) (by decide : 1 + 72 = 73)
  obtain ⟨cRes, hRes⟩ := hRes_ex
  -- `hCorrMWU` (degree 63)
  have hCorr_ex : ∃ cCorr : ℕ, ∀ ell, hCorrMWU ell r ≤ cCorr * (ell + 1) ^ 63 := by
    let cT2 := 72 * cAQ
    refine ⟨8 * 37 * (cT2 * cT2), fun ell => ?_⟩
    unfold hCorrMWU
    have ht2 : 72 * hAuxQual ell r ≤ cT2 * (ell + 1) ^ 31 :=
      (Nat.mul_le_mul_left 72 (hAQ ell)).trans_eq (Nat.mul_assoc 72 cAQ _).symm
    have h8L : 8 * hL ell ≤ (8 * 37) * (ell + 1) ^ 1 :=
      (Nat.mul_le_mul_left 8 (hL_b ell)).trans_eq (Nat.mul_assoc 8 37 _).symm
    exact poly_mul_eq h8L (poly_mul_eq ht2 ht2 (by decide : 31 + 31 = 62)) (by decide : 1 + 62 = 63)
  obtain ⟨cCorr, hCorr⟩ := hCorr_ex
  -- `hFairInput` (degree 73)
  have hFI_ex : ∃ cFI : ℕ, ∀ ell fc, fc ≤ cFC * (ell + 1) →
      hFairInput ell r fc ≤ cFI * (ell + 1) ^ 73 := by
    let cBF := 61 + 10000000 * (cRnd + cDep + 120 + 13) + (6 + 3 * (cRnd + 1) + (r + 5) * 37) +
      cRnd + cRes + cCorr + 37 + 4
    refine ⟨20 * cBF, fun ell fc hfc => ?_⟩
    have hRnd1 : hRnd ell r + 1 ≤ (cRnd + 1) * (ell + 1) ^ 2 := poly_add1 (hRnd_b ell)
    have hDep_b : hDep ell r ≤ cDep * (ell + 1) ^ 3 := Nat.le_trans (Nat.le_succ _) (hDep1_b ell)
    have hBF : hBeforeFair ell r fc ≤ cBF * (ell + 1) ^ 73 := by
      unfold hBeforeFair
      have h1_73 : 1 ≤ (ell + 1) ^ 73 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h60 : 60 * ell + 1 ≤ 61 * (ell + 1) ^ 73 :=
        poly_mono (by simp; omega : 60 * ell + 1 ≤ 61 * (ell + 1) ^ 1) (by decide : 1 ≤ 73)
      have hpub : 10000000 * (hRnd ell r + hDep ell r + hLvl ell + 13) ≤
          (10000000 * (cRnd + cDep + 120 + 13)) * (ell + 1) ^ 73 := by
        have hr73 := poly_mono (hRnd_b ell) (by decide : 2 ≤ 73)
        have hd73 := poly_mono hDep_b (by decide : 3 ≤ 73)
        have hl73 := poly_mono (hLvl_b ell) (by decide : 1 ≤ 73)
        have h13 : 13 ≤ 13 * (ell + 1) ^ 73 := Nat.le_mul_of_pos_right 13 h1_73
        have hsum := poly_add (poly_add (poly_add hr73 hd73) hl73) h13
        exact (Nat.mul_le_mul_left _ hsum).trans_eq (Nat.mul_assoc _ _ _).symm
      have hgrid : 6 + 3 * (hRnd ell r + 1) + (r + 5) * hL ell ≤
          (6 + 3 * (cRnd + 1) + (r + 5) * 37) * (ell + 1) ^ 73 := by
        have h6 : 6 ≤ 6 * (ell + 1) ^ 73 := Nat.le_mul_of_pos_right 6 h1_73
        have h3a : 3 * (hRnd ell r + 1) ≤ (3 * (cRnd + 1)) * (ell + 1) ^ 2 :=
          (Nat.mul_le_mul_left 3 hRnd1).trans_eq (Nat.mul_assoc 3 _ _).symm
        have h3 := poly_mono h3a (by decide : 2 ≤ 73)
        have hL1 : (r + 5) * hL ell ≤ ((r + 5) * 37) * (ell + 1) ^ 1 :=
          (Nat.mul_le_mul_left (r + 5) (hL_b ell)).trans_eq (Nat.mul_assoc _ _ _).symm
        have hL73 := poly_mono hL1 (by decide : 1 ≤ 73)
        exact poly_add (poly_add h6 h3) hL73
      have hr73 := poly_mono (hRnd_b ell) (by decide : 2 ≤ 73)
      have hc73 := poly_mono (hCorr ell) (by decide : 63 ≤ 73)
      have hL73 := poly_mono (hL_b ell) (by decide : 1 ≤ 73)
      have h4 : 4 ≤ 4 * (ell + 1) ^ 73 := Nat.le_mul_of_pos_right 4 h1_73
      exact poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add h60 hpub) hgrid) hr73) (hRes ell fc hfc)) hc73) hL73) h4
    unfold hFairInput
    exact (Nat.mul_le_mul_left 20 hBF).trans_eq (Nat.mul_assoc 20 cBF _).symm
  obtain ⟨cFI, hFI⟩ := hFI_ex
  -- `hFairMass` (degree 147)
  have hFM_ex : ∃ cFM : ℕ, ∀ ell fc, fc ≤ cFC * (ell + 1) →
      hFairMass ell r fc ≤ cFM * (ell + 1) ^ 147 := by
    refine ⟨128 * ((cFI + 1) * (cFI + 1)) * (cFC + 1), fun ell fc hfc => ?_⟩
    have hfc1 : fc ≤ cFC * (ell + 1) ^ 1 := by simpa using hfc
    unfold hFairMass
    have hb1 : hFairInput ell r fc + 1 ≤ (cFI + 1) * (ell + 1) ^ 73 := poly_add1 (hFI ell fc hfc)
    have hfc_add : fc + 1 ≤ (cFC + 1) * (ell + 1) ^ 1 := poly_add1 hfc1
    have hsq : _ ≤ ((cFI + 1) * (cFI + 1)) * (ell + 1) ^ 146 := poly_mul_eq hb1 hb1 (by decide)
    have h1 : 128 * ((hFairInput ell r fc + 1) * (hFairInput ell r fc + 1)) ≤
        (128 * ((cFI + 1) * (cFI + 1))) * (ell + 1) ^ 146 :=
      (Nat.mul_le_mul_left 128 hsq).trans_eq (Nat.mul_assoc 128 _ _).symm
    exact poly_mul_eq h1 hfc_add (by decide)
  obtain ⟨cFM, hFM⟩ := hFM_ex
  -- `hRouteBits` (degree 221)
  have hRB_ex : ∀ cK0 : ℕ, ∃ cRB : ℕ, ∀ ell fc K, fc ≤ cFC * (ell + 1) →
      K ≤ cK0 * (ell + 1) ^ 73 →
      hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) K ≤
        cRB * (ell + 1) ^ 221 := by
    intro cK0
    let cPB := 3 * cFM + cFI + 12
    let cErr := cFI + cFM + 2
    let cGr := cFM + cFI + cErr + 2 * cPB + 3
    refine ⟨cPB + 123 * (2 * (1 + cK0 * cGr) + cPB + 2) + cFM + cFI + cErr + 1,
      fun ell fc K hfc hKb => ?_⟩
    unfold hRouteBits
    set b := hFairMass ell r fc; set w := hFairInput ell r fc; set ov := hLvl ell + 2
    have hFI0 := hFI ell fc hfc
    have hFM0 := hFM ell fc hfc
    have hw147 := poly_mono hFI0 (by decide : 73 ≤ 147)
    have h1_147 : 1 ≤ (ell + 1) ^ 147 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hpb : ((b + 1) + (w + (b + 1)) + 4) + (b + 6) ≤ cPB * (ell + 1) ^ 147 := by
      have h12 : 12 ≤ 12 * (ell + 1) ^ 147 := Nat.le_mul_of_pos_right 12 h1_147
      have h3b : 3 * b ≤ (3 * cFM) * (ell + 1) ^ 147 :=
        (Nat.mul_le_mul_left 3 hFM0).trans_eq (Nat.mul_assoc 3 cFM _).symm
      have htot := poly_add (poly_add h3b hw147) h12
      have hlhs : ((b + 1) + (w + (b + 1)) + 4) + (b + 6) = 3 * b + w + 12 := by omega
      rw [hlhs]; exact htot
    have herr : w + (b + 1) + 1 ≤ cErr * (ell + 1) ^ 147 := by
      have h2 : 2 ≤ 2 * (ell + 1) ^ 147 := Nat.le_mul_of_pos_right 2 h1_147
      have htot := poly_add (poly_add hw147 hFM0) h2
      have hlhs : w + (b + 1) + 1 = w + b + 2 := by omega
      rw [hlhs]; exact htot
    have hgr : b + (w + (w + (b + 1) + 1)) + 1 + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 2 ≤
        cGr * (ell + 1) ^ 147 := by
      have h3 : 3 ≤ 3 * (ell + 1) ^ 147 := Nat.le_mul_of_pos_right 3 h1_147
      have h2pb : 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) ≤ (2 * cPB) * (ell + 1) ^ 147 :=
        (Nat.mul_le_mul_left 2 hpb).trans_eq (Nat.mul_assoc 2 cPB _).symm
      have htot := poly_add (poly_add (poly_add (poly_add hFM0 hw147) herr) h2pb) h3
      have hlhs : b + (w + (w + (b + 1) + 1)) + 1 + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 2 =
          b + w + (w + (b + 1) + 1) + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 3 := by omega
      rw [hlhs]; exact htot
    have hk : 1 + K * (b + (w + (w + (b + 1) + 1)) + 1 + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 2) ≤
        (1 + cK0 * cGr) * (ell + 1) ^ 220 := by
      have hm : _ ≤ (cK0 * cGr) * (ell + 1) ^ 220 := poly_mul_eq hKb hgr (by decide)
      have h1_220 : 1 ≤ 1 * (ell + 1) ^ 220 := by simpa using Nat.one_le_pow 220 (ell + 1) (Nat.succ_pos _)
      exact poly_add h1_220 hm
    have hov1 : ov + 1 ≤ 123 * (ell + 1) ^ 1 := by
      dsimp only [ov]; have := hLvl_b ell; simp at this ⊢; omega
    have hpb220 := poly_mono hpb (by decide : 147 ≤ 220)
    have hmid : (1 + K * (b + (w + (w + (b + 1) + 1)) + 1 + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 2)) +
        (1 + K * (b + (w + (w + (b + 1) + 1)) + 1 + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 2)) +
        1 + (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 1 ≤
        (2 * (1 + cK0 * cGr) + cPB + 2) * (ell + 1) ^ 220 := by
      have h1_220 : 1 ≤ (ell + 1) ^ 220 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2k : 2 * (1 + K * (b + (w + (w + (b + 1) + 1)) + 1 + 2 * (((b + 1) + (w + (b + 1)) + 4) + (b + 6)) + 2)) ≤
          (2 * (1 + cK0 * cGr)) * (ell + 1) ^ 220 :=
        (Nat.mul_le_mul_left 2 hk).trans_eq (Nat.mul_assoc 2 _ _).symm
      have h2 : 2 ≤ 2 * (ell + 1) ^ 220 := Nat.le_mul_of_pos_right 2 h1_220
      have htot := poly_add (poly_add h2k hpb220) h2
      have hlhs : ∀ x y : ℕ, x + x + 1 + y + 1 = 2 * x + y + 2 := fun _ _ => by omega
      rw [hlhs]; exact htot
    have hprod : _ ≤ (123 * (2 * (1 + cK0 * cGr) + cPB + 2)) * (ell + 1) ^ 221 :=
      poly_mul_eq hov1 hmid (by decide)
    have hpb221 := poly_mono hpb (by decide : 147 ≤ 221)
    have hb221 := poly_mono hFM0 (by decide : 147 ≤ 221)
    have hw221 := poly_mono hFI0 (by decide : 73 ≤ 221)
    have herr221 := poly_mono herr (by decide : 147 ≤ 221)
    have h1_221 : 1 ≤ 1 * (ell + 1) ^ 221 := by simpa using Nat.one_le_pow 221 (ell + 1) (Nat.succ_pos _)
    have htot := poly_add (poly_add (poly_add (poly_add (poly_add hpb221 hprod) hb221) hw221) herr221) h1_221
    have hlhs : ∀ a b c d e : ℕ, a + (b + c + (d + e) + 1) = a + b + c + d + e + 1 := fun _ _ _ _ _ => by omega
    rw [hlhs]; exact htot
  obtain ⟨cRB1, hRB1⟩ := hRB_ex cRes
  obtain ⟨cRB2, hRB2⟩ := hRB_ex cCorr
  -- `hHierWidth` (degree 223 ≤ 250)
  have hHW_ex : ∃ Chw : ℕ, ∀ ell fc, fc ≤ cFC * (ell + 1) →
      hHierWidth ell r fc ≤ Chw * (ell + 1) ^ 250 := by
    let cFB := 4 * cFM + 6 + cRB1 + cRB2
    let cFO := cFI + (1 + cFI) * cFC + (cFI + 5) + (1 + cFI) * cFI + (4 * cFI + 26)
    let cNB := cFI + cFB + cFO + cFM
    let Chw := 4000000 * cNB * (cRnd + 1) + 61
    refine ⟨Chw, fun ell fc hfc => ?_⟩
    have hfc1 : fc ≤ cFC * (ell + 1) ^ 1 := by simpa using hfc
    have hRnd1 : hRnd ell r + 1 ≤ (cRnd + 1) * (ell + 1) ^ 2 := poly_add1 (hRnd_b ell)
    have hFI0 := hFI ell fc hfc
    have hFM0 := hFM ell fc hfc
    have hrb1 := hRB1 ell fc (hResMWU ell r fc) hfc (hRes ell fc hfc)
    have hrb2 := hRB2 ell fc (hCorrMWU ell r) hfc (poly_mono (hCorr ell) (by decide : 63 ≤ 73))
    unfold hHierWidth
    have hfm221 := poly_mono hFM0 (by decide : 147 ≤ 221)
    have hfi221 := poly_mono hFI0 (by decide : 73 ≤ 221)
    have h1_221 : 1 ≤ (ell + 1) ^ 221 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hfb : 4 * hFairMass ell r fc + 6 +
        hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hResMWU ell r fc) +
        hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hCorrMWU ell r) ≤
        cFB * (ell + 1) ^ 221 := by
      have h4fm : 4 * hFairMass ell r fc ≤ (4 * cFM) * (ell + 1) ^ 221 :=
        (Nat.mul_le_mul_left 4 hfm221).trans_eq (Nat.mul_assoc 4 cFM _).symm
      have h6 : 6 ≤ 6 * (ell + 1) ^ 221 := Nat.le_mul_of_pos_right 6 h1_221
      exact poly_add (poly_add (poly_add h4fm h6) hrb1) hrb2
    have hfo : hFairInput ell r fc + (1 + hFairInput ell r fc) * fc + (hFairInput ell r fc + 5) +
        (1 + hFairInput ell r fc) * hFairInput ell r fc + (4 * hFairInput ell r fc + 26) ≤
        cFO * (ell + 1) ^ 221 := by
      have hb1 : 1 + hFairInput ell r fc ≤ (1 + cFI) * (ell + 1) ^ 73 := by
        have := poly_add1 hFI0; rw [Nat.add_comm 1 cFI, Nat.add_comm 1 (hFairInput ell r fc)]; exact this
      have hfo1 := poly_mono (poly_mul_eq hb1 hfc1 (by decide : 73 + 1 = 74)) (by decide : 74 ≤ 221)
      have hfo2 := poly_mono (poly_mul_eq hb1 hFI0 (by decide : 73 + 73 = 146)) (by decide : 146 ≤ 221)
      have h5 : 5 ≤ 5 * (ell + 1) ^ 221 := Nat.le_mul_of_pos_right 5 h1_221
      have h26 : 26 ≤ 26 * (ell + 1) ^ 221 := Nat.le_mul_of_pos_right 26 h1_221
      have h4fi : 4 * hFairInput ell r fc ≤ (4 * cFI) * (ell + 1) ^ 221 :=
        (Nat.mul_le_mul_left 4 hfi221).trans_eq (Nat.mul_assoc 4 cFI _).symm
      exact poly_add (poly_add (poly_add (poly_add hfi221 hfo1) (poly_add hfi221 h5)) hfo2)
        (poly_add h4fi h26)
    have hnb : hFairInput ell r fc +
        (4 * hFairMass ell r fc + 6 +
          hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hResMWU ell r fc) +
          hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hCorrMWU ell r)) +
        (hFairInput ell r fc + (1 + hFairInput ell r fc) * fc + (hFairInput ell r fc + 5) +
          (1 + hFairInput ell r fc) * hFairInput ell r fc + (4 * hFairInput ell r fc + 26)) +
        hFairMass ell r fc ≤ cNB * (ell + 1) ^ 221 :=
      poly_add (poly_add (poly_add hfi221 hfb) hfo) hfm221
    have hmain : 4000000 * (hFairInput ell r fc +
        (4 * hFairMass ell r fc + 6 +
          hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hResMWU ell r fc) +
          hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hCorrMWU ell r)) +
        (hFairInput ell r fc + (1 + hFairInput ell r fc) * fc + (hFairInput ell r fc + 5) +
          (1 + hFairInput ell r fc) * hFairInput ell r fc + (4 * hFairInput ell r fc + 26)) +
        hFairMass ell r fc) * (hRnd ell r + 1) ≤ (4000000 * cNB * (cRnd + 1)) * (ell + 1) ^ 223 := by
      have h1 : 4000000 * (hFairInput ell r fc + _ + _ + hFairMass ell r fc) ≤
          (4000000 * cNB) * (ell + 1) ^ 221 :=
        (Nat.mul_le_mul_left 4000000 hnb).trans_eq (Nat.mul_assoc 4000000 cNB _).symm
      exact poly_mul_eq h1 hRnd1 (by decide)
    have h60 : 60 * ell + 1 ≤ 61 * (ell + 1) ^ 223 :=
      poly_mono (by simp; omega : 60 * ell + 1 ≤ 61 * (ell + 1) ^ 1) (by decide : 1 ≤ 223)
    have h223 := poly_add hmain h60
    have h223' : 4000000 * (hFairInput ell r fc +
        (4 * hFairMass ell r fc + 6 +
          hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hResMWU ell r fc) +
          hRouteBits (hFairMass ell r fc) (hFairInput ell r fc) (hLvl ell + 2) (hCorrMWU ell r)) +
        (hFairInput ell r fc + (1 + hFairInput ell r fc) * fc + (hFairInput ell r fc + 5) +
          (1 + hFairInput ell r fc) * hFairInput ell r fc + (4 * hFairInput ell r fc + 26)) +
        hFairMass ell r fc) * (hRnd ell r + 1) + 60 * ell + 1 ≤ Chw * (ell + 1) ^ 223 := by
      simpa only [Chw, Nat.add_assoc] using h223
    exact poly_mono h223' (by decide : 223 ≤ 250)
  obtain ⟨Chw, hHW⟩ := hHW_ex
  exact ⟨Chb, Chw, Cq, 250, by decide, fun ell fc hfc =>
    ⟨hHB_all ell, poly_mono (hQ17 ell) (by decide : 17 ≤ 250), hHW ell fc hfc⟩⟩

/-- Abstract numeric core of `seedPacket_valid`, over opaque `ℕ` parameters so the kernel
never unfolds `seedPacket`, `hHierBudget`, or `hHierWidth`. -/
private theorem seedPacket_valid_core
    (a A_setup kd r C_sm Chb Chw Cq D_base d_base D_cap d_cap e_cap ell
      unit kb wb reps fuel hb hw qual ov fe capExp : ℕ)
    (hell_pos : 1 ≤ ell) (hd5 : 5 ≤ d_base)
    (hD_def : D_base = 2 * Chw + Chb + Cq + 2 * C_sm + A_setup * (kd + 1) + a + r + 1000)
    (hsmall : ell + unit + kb + wb + 1 ≤ C_sm * (ell + 1))
    (hhb : hb ≤ Chb * (ell + 1) ^ d_base)
    (hq : qual ≤ Cq * (ell + 1) ^ d_base)
    (hhw : hw ≤ Chw * (ell + 1) ^ d_base)
    (hov : ov = 1 + 3 * (35 * ell + 2))
    (hreps : reps = a * ell + 15 * ell + 2)
    (hfuel : fuel = (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1)
    (hfe : fe = A_setup * (kd + 1) * ell)
    (hcap : capExp = e_cap * (2 * hw + unit + kb + fe + D_cap * (ell + 1) ^ d_cap + 500)) :
    let pkt : SeedPacket := seedPacketOf ell unit kb wb reps fuel hb r qual ov fe capExp hw
    let w := materializeSeeds pkt
    w.smallSum ≤ C_sm * (ell + 1) ∧
    pkt.2.2.1 ≤ e_cap * (3 * D_base + D_cap + 500) * (ell + 1) ^ (Nat.max d_base d_cap) ∧
    w.baseScale ≤ 2 ^ (2 * pkt.2.2.2.1 + pkt.2.1.2.1 + pkt.2.1.2.2 + pkt.2.2.2.2 +
      D_base * (ell + 1) ^ d_base) ∧
    (1 ≤ e_cap → D_base ≤ D_cap → d_base ≤ d_cap →
      w.baseScale ≤ 2 ^ (pkt.2.2.1 / e_cap)) := by
  intro pkt w
  have hsmall_w : w.smallSum ≤ C_sm * (ell + 1) := hsmall
  set P := (ell + 1) ^ d_base
  have h1P : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hell_P : ell + 1 ≤ P := le_self_pow₀ (Nat.succ_pos _) (by omega)
  have hbase_le : w.baseScale ≤ 2 ^ (2 * hw + unit + kb + fe + D_base * P) := by
    set E0 := 2 * hw + unit + kb + fe + D_base * P
    have hE_ge4 : 4 ≤ D_base * P := by
      have h1 : 1000 ≤ D_base := by omega
      exact le_trans (by decide : 4 ≤ 1000 * 1) (Nat.mul_le_mul h1 h1P)
    set E1 := E0 - 4
    have hE0_eq : 2 ^ E0 = 16 * 2 ^ E1 := by
      have : E0 = E1 + 4 := by omega
      rw [this, pow_add]; ring
    have h1000P : 1000 * (ell + 1) ≤ D_base * P := Nat.mul_le_mul (by omega) hell_P
    have hE1_ge : hw ≤ E1 ∧ unit ≤ E1 ∧ kb ≤ E1 ∧ fe ≤ E1 ∧ ell ≤ E1 :=
      ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hsm_P : w.smallSum ≤ C_sm * P :=
      hsmall_w.trans (Nat.mul_le_mul_left C_sm hell_P)
    have hrest : r + ov + fuel + reps + 2 ≤ (r + a + 4000) * (ell + 1) ^ 2 := by
      rw [hov, hfuel, hreps]
      have hsq : (ell + 1) ^ 2 = ell ^ 2 + 2 * ell + 1 := by ring
      rw [hsq]
      have hr1 : r ≤ r * (ell ^ 2 + 2 * ell + 1) := Nat.le_mul_of_pos_right r (by omega)
      have ha1 : a * ell ≤ a * (ell ^ 2 + 2 * ell + 1) :=
        Nat.mul_le_mul_left a (by nlinarith only [hell_pos])
      have hdist : (r + a + 4000) * (ell ^ 2 + 2 * ell + 1) =
          r * (ell ^ 2 + 2 * ell + 1) + a * (ell ^ 2 + 2 * ell + 1) +
          4000 * ell ^ 2 + 8000 * ell + 4000 := by ring
      have hnum : (1 + 3 * (35 * ell + 2)) +
          ((8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1) +
          (15 * ell + 2) + 2 ≤ 4000 * ell ^ 2 + 8000 * ell + 4000 := by
        have hex : (8 * ell + 12 * ell + 1) * (169 * ell + 1) =
            3380 * ell ^ 2 + 189 * ell + 1 := by ring
        omega
      omega
    have h8 : 8 ≤ (ell + 1) ^ 3 :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega : 2 ≤ ell + 1) 3)
    have hrest2 : (r + a + 4000) * (ell + 1) ^ 2 ≤ (r + a + 500) * (ell + 1) ^ 5 := by
      have : (ell + 1) ^ 5 = (ell + 1) ^ 3 * (ell + 1) ^ 2 := by ring
      rw [this]
      have h1 : r + a + 4000 ≤ (r + a + 500) * 8 := by omega
      have h2 : (r + a + 500) * 8 ≤ (r + a + 500) * (ell + 1) ^ 3 := Nat.mul_le_mul_left _ h8
      calc
        (r + a + 4000) * (ell + 1) ^ 2 ≤ ((r + a + 500) * (ell + 1) ^ 3) * (ell + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (h1.trans h2)
        _ = (r + a + 500) * ((ell + 1) ^ 3 * (ell + 1) ^ 2) := by ring
    have hrest_P : r + ov + fuel + reps + 2 ≤ (r + a + 500) * P :=
      poly_mono (hrest.trans hrest2) hd5
    have hsum_le_E1 : w.smallSum + hb + r + qual + ov + fuel + reps + 2 ≤ E1 := by
      have hsumD : C_sm + Chb + Cq + (r + a + 500) + 4 ≤ D_base := by omega
      have hmul := Nat.mul_le_mul_right P hsumD
      have hdist : (C_sm + Chb + Cq + (r + a + 500) + 4) * P =
          C_sm * P + Chb * P + Cq * P + (r + a + 500) * P + 4 * P := by ring
      have h4P : 4 ≤ 4 * P := by omega
      omega
    have hpoly_le : w.smallSum + hb + r + qual + ov + fuel + reps + 2 ≤ 2 ^ E1 :=
      hsum_le_E1.trans Nat.lt_two_pow_self.le
    have hB_le : 2 ^ ell ≤ 2 ^ E1 := two_pow_mono hE1_ge.2.2.2.2
    have hZ_le : 2 ^ unit ≤ 2 ^ E1 := two_pow_mono hE1_ge.2.1
    have hK_le : 2 ^ kb ≤ 2 ^ E1 := two_pow_mono hE1_ge.2.2.1
    have hF_le : 2 ^ fe ≤ 2 ^ E1 := two_pow_mono hE1_ge.2.2.2.1
    have hH_le : 2 ^ hw ≤ 2 ^ E1 := two_pow_mono hE1_ge.1
    rw [baseScale_rearr w, hE0_eq]
    change 2 ^ ell + 2 ^ unit + 2 ^ kb + 2 ^ fe + 2 ^ hw +
      (w.smallSum + hb + r + qual + ov + fuel + reps + 2) ≤ 16 * 2 ^ E1
    omega
  have hcap_le : capExp ≤ e_cap * (3 * D_base + D_cap + 500) * (ell + 1) ^ (Nat.max d_base d_cap) := by
    set dM := Nat.max d_base d_cap
    set PM := (ell + 1) ^ dM
    have hpow_b : P ≤ PM := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hpow_c : (ell + 1) ^ d_cap ≤ PM := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hpow1 : ell + 1 ≤ PM := hell_P.trans hpow_b
    have h1M : 1 ≤ PM := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2hw : 2 * hw ≤ D_base * PM := by
      have h1 : 2 * hw ≤ (2 * Chw) * P := (Nat.mul_le_mul_left 2 hhw).trans_eq (Nat.mul_assoc 2 Chw P).symm
      exact h1.trans (Nat.mul_le_mul (by omega) hpow_b)
    have hukb : unit + kb ≤ D_base * PM :=
      (show unit + kb ≤ C_sm * (ell + 1) by omega).trans (Nat.mul_le_mul (by omega) hpow1)
    have hfe_M : fe ≤ D_base * PM := by
      have h1 : fe ≤ (A_setup * (kd + 1)) * (ell + 1) := by
        rw [hfe]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact h1.trans (Nat.mul_le_mul (by omega) hpow1)
    have hDcap_M : D_cap * (ell + 1) ^ d_cap ≤ D_cap * PM := Nat.mul_le_mul_left _ hpow_c
    have h500_M : 500 ≤ 500 * PM := Nat.le_mul_of_pos_right 500 h1M
    have hinner : 2 * hw + unit + kb + fe + D_cap * (ell + 1) ^ d_cap + 500 ≤
        (3 * D_base + D_cap + 500) * PM := by
      have hdist : (3 * D_base + D_cap + 500) * PM =
          D_base * PM + D_base * PM + D_base * PM + D_cap * PM + 500 * PM := by ring
      omega
    rw [hcap, Nat.mul_assoc]
    exact Nat.mul_le_mul_left e_cap hinner
  refine ⟨hsmall_w, hcap_le, hbase_le, ?_⟩
  intro he1 hD hd
  change w.baseScale ≤ 2 ^ (capExp / e_cap)
  rw [hcap, Nat.mul_div_cancel_left _ he1]
  refine hbase_le.trans (two_pow_mono ?_)
  have hterm : D_base * P ≤ D_cap * (ell + 1) ^ d_cap :=
    Nat.mul_le_mul hD (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
  omega

private theorem seedPacket_seedsValid (a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap Rpub : ℕ)
    (hR2 : 2 ≤ Rpub) (κ : ℝ) (hκ : κ ≤ (2 : ℝ) ^ (C_κ * (Nat.clog 2 Rpub + 2))) :
    let ell := Nat.clog 2 Rpub
    let pkt := seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell
    let w := materializeSeeds pkt
    SeedsValid a A_setup C_w Rpub κ (C_W₀ * (ell + 1)) w := by
  intro ell pkt w
  have hell_pos : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hell_sb : ell = BlockFlow.Gen.scaleBits (Rpub : ℝ) := by
    unfold BlockFlow.Gen.scaleBits; rw [Nat.ceil_natCast]
  have hcutSize : cutSize (Rpub : ℝ) = 2 ^ (35 * ell) := by
    unfold cutSize; rw [← hell_sb]
  have hfc_eq : fairCallsSmall (gameExponent (a + 1)) ell =
      fairCallsBound (2 ^ (35 * ell)) (gameExponent (a + 1)) :=
    fairCallsSmall_eq (gameExponent (a + 1)) ell hell_pos
  have hw_def : w = materializeSeeds (seedPacketOf ell
      ((cutDegree a + 1) * (C_w * (cutDegree a + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) +
        (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1)))
      (C_κ * (ell + 2)) (C_W₀ * (ell + 1))
      (a * ell + 15 * ell + 2)
      ((8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1)
      (hHierBudget ell (gameExponent (a + 1))) (gameExponent (a + 1))
      (hQuality ell (gameExponent (a + 1))) (hLvl ell)
      (A_setup * (cutDegree a + 1) * ell)
      (e_cap * (2 * hHierWidth ell (gameExponent (a + 1)) (fairCallsSmall (gameExponent (a + 1)) ell) +
        (cutDegree a + 1) * (C_w * (cutDegree a + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) +
          (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1)) +
        C_κ * (ell + 2) + A_setup * (cutDegree a + 1) * ell + D_cap * (ell + 1) ^ d_cap + 500))
      (hHierWidth ell (gameExponent (a + 1)) (fairCallsSmall (gameExponent (a + 1)) ell))) := rfl
  rw [hw_def]
  refine
    { ell_eq := by rw [mat_of_ell]; exact hell_sb
      B_eq := by rw [mat_of_B, mat_of_ell]
      kappa_le := by rw [mat_of_kb]; exact hκ
      kappaPow_eq := by rw [mat_of_kPow, mat_of_kb]
      widthBase_eq := by rw [mat_of_wb]
      unit_ge := by
        rw [mat_of_ell, mat_of_kb, mat_of_unit]
        exact le_of_eq (by ring)
      Z_eq := by rw [mat_of_Z, mat_of_unit]
      hierBudget_eq := by
        rw [mat_of_hb, hcutSize, hHierBudget_eq hell_pos]
      hierWidthPow_eq := by
        rw [mat_of_hw, mat_of_ell, hHierWidth_eq hell_pos hfc_eq]
      hierGameExp_eq := by rw [mat_of_ge]
      floorScale_eq := by rw [mat_of_fe, mat_of_ell]
      quality_eq := by
        rw [mat_of_qual]; unfold cutQuality; rw [hcutSize, hQuality_eq hell_pos]
      overlap_eq := by
        rw [mat_of_ov]; unfold cutOverlap; rw [hcutSize, hLvl_eq hell_pos]
      reps_ge := by rw [mat_of_ell, mat_of_reps]
      fuel_eq := by rw [mat_of_ell, mat_of_fuel] }

/-- Correctness & quantitative envelope bounds for `materializeSeeds (seedPacket ... ell)`.
`D_base, d_base, C_sm` depend ONLY on `(a, A_setup, C_w, C_κ, C_W₀)`. -/
theorem seedPacket_valid (a A_setup C_w C_κ C_W₀ : ℕ) :
    ∃ (D_base d_base C_sm : ℕ),
      ∀ (D_cap d_cap e_cap : ℕ) (Rpub : ℕ) (hR2 : 2 ≤ Rpub)
        (κ : ℝ) (hκ : κ ≤ (2 : ℝ) ^ (C_κ * (Nat.clog 2 Rpub + 2))),
        let ell := Nat.clog 2 Rpub
        let pkt := seedPacket a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap ell
        let w := materializeSeeds pkt
        SeedsValid a A_setup C_w Rpub κ (C_W₀ * (ell + 1)) w ∧
        w.smallSum ≤ C_sm * (ell + 1) ∧
        pkt.2.2.1 ≤ e_cap * (3 * D_base + D_cap + 500) * (ell + 1) ^ (Nat.max d_base d_cap) ∧
        w.baseScale ≤ 2 ^ (2 * pkt.2.2.2.1 + pkt.2.1.2.1 + pkt.2.1.2.2 + pkt.2.2.2.2 +
          D_base * (ell + 1) ^ d_base) ∧
        (1 ≤ e_cap → D_base ≤ D_cap → d_base ≤ d_cap →
          w.baseScale ≤ 2 ^ (pkt.2.2.1 / e_cap)) := by
  let r := gameExponent (a + 1)
  let kd := cutDegree a
  obtain ⟨Chb, Chw, Cq, d_base, hd5, henv⟩ := poly_envelopes r
  let C_sm := 1 + C_κ * 2 + C_W₀ + (kd + 1) * (C_w * (kd + 1) + 1) * (1 + C_κ * 2 + C_W₀ + 1) + 10
  let D_base := 2 * Chw + Chb + Cq + 2 * C_sm + A_setup * (kd + 1) + a + r + 1000
  refine ⟨D_base, d_base, C_sm, ?_⟩
  intro D_cap d_cap e_cap Rpub hR2 κ hκ ell pkt w
  have hell_pos : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hfc_eq : fairCallsSmall r ell = fairCallsBound (2 ^ (35 * ell)) r :=
    fairCallsSmall_eq r ell hell_pos
  have hfc_le : fairCallsSmall r ell ≤ 729 * (r + 8) * 37 * (ell + 1) := by
    rw [hfc_eq]
    have h1 := fairCallsBound_monomial (2 ^ (35 * ell)) r
    have hL : logCount (2 ^ (35 * ell)) = 35 * ell + 2 := logCount_two_pow (by omega)
    rw [hL] at h1
    have hL2 : 35 * ell + 2 ≤ 37 * (ell + 1) := by omega
    calc
      fairCallsBound (2 ^ (35 * ell)) r ≤ 729 * (r + 8) * (37 * (ell + 1)) :=
        h1.trans (Nat.mul_le_mul_left _ hL2)
      _ = 729 * (r + 8) * 37 * (ell + 1) := by ring
  obtain ⟨hhb_le, hq_le, hhw_le⟩ := henv ell (fairCallsSmall r ell) hfc_le
  have hseeds : SeedsValid a A_setup C_w Rpub κ (C_W₀ * (ell + 1)) w :=
    seedPacket_seedsValid a A_setup C_w C_κ C_W₀ D_cap d_cap e_cap Rpub hR2 κ hκ
  have hsmall_in : ell +
      ((kd + 1) * (C_w * (kd + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) +
        (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1))) +
      C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1 ≤ C_sm * (ell + 1) := by
    have hkb : C_κ * (ell + 2) ≤ (C_κ * 2) * (ell + 1) := by
      have : ell + 2 ≤ 2 * (ell + 1) := by omega
      calc C_κ * (ell + 2) ≤ C_κ * (2 * (ell + 1)) := Nat.mul_le_mul_left _ this
        _ = (C_κ * 2) * (ell + 1) := by ring
    have hsum0 : ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1 ≤
        (1 + C_κ * 2 + C_W₀ + 1) * (ell + 1) := by
      have hdist : (1 + C_κ * 2 + C_W₀ + 1) * (ell + 1) =
          (ell + 1) + (C_κ * 2) * (ell + 1) + C_W₀ * (ell + 1) + (ell + 1) := by ring
      omega
    have hunit : (kd + 1) * (C_w * (kd + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) +
        (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1)) ≤
        ((kd + 1) * (C_w * (kd + 1) + 1) * (1 + C_κ * 2 + C_W₀ + 1)) * (ell + 1) := by
      have hfac : C_w * (kd + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) +
          (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) =
          (C_w * (kd + 1) + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1) := by ring
      rw [hfac, ← Nat.mul_assoc]
      calc
        (kd + 1) * (C_w * (kd + 1) + 1) * (ell + C_κ * (ell + 2) + C_W₀ * (ell + 1) + 1)
            ≤ (kd + 1) * (C_w * (kd + 1) + 1) * ((1 + C_κ * 2 + C_W₀ + 1) * (ell + 1)) :=
          Nat.mul_le_mul_left _ hsum0
        _ = ((kd + 1) * (C_w * (kd + 1) + 1) * (1 + C_κ * 2 + C_W₀ + 1)) * (ell + 1) := by ring
    dsimp only [C_sm]
    have hexp : (1 + C_κ * 2 + C_W₀ + (kd + 1) * (C_w * (kd + 1) + 1) * (1 + C_κ * 2 + C_W₀ + 1) + 10) *
        (ell + 1) =
        (ell + 1) + (C_κ * 2) * (ell + 1) + C_W₀ * (ell + 1) +
        ((kd + 1) * (C_w * (kd + 1) + 1) * (1 + C_κ * 2 + C_W₀ + 1)) * (ell + 1) + 10 * (ell + 1) := by ring
    omega
  exact ⟨hseeds, seedPacket_valid_core a A_setup kd r C_sm Chb Chw Cq D_base d_base D_cap d_cap
    e_cap ell _ _ _ _ _ _ _ _ _ _ _ hell_pos hd5 rfl hsmall_in hhb_le hq_le hhw_le rfl rfl rfl rfl rfl⟩

end BlockFlow.Word.Program.CoreSeedPoly
