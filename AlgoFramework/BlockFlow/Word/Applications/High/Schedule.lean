import BlockFlow.Word.Applications.High.BankIO
import BlockFlow.MaxFlow.Public.WriteConstants
import MachineKit.FixedPolynomialWork

/-!
# WP7b: Stage 0 small-word schedule & parameter verification for `THigh`

Computes all small-word solver parameters, power-of-two seed exponents (`PowExps7`),
and wide-VM dimensions `(L1, T1, L2, T2, capOut, totalTape)` on the small-word RAM
in `O(log R)` time without ever computing super-polynomial `2 ^ b` (Protocol Rule 6).

All hierarchy constants (`cutOverlap`, `cutQuality`, `hierarchyPolynomial`,
`Hierarchy.width`) are computed EXACTLY from `ell = Nat.clog 2 subR` and `B = 2 ^ ell ≤ 2 * subR`
via explicit polynomials in `L_cut = 35 * ell + 2` plus one `ceilLogRegion` call on
`auxIterationRatio (B ^ 35) (gameExponent (a_hier + 1))`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.High

open Engine Engine.Library Engine.FixedGrid Engine.SignedRatio
open MachineKit.Control MachineKit.Portable MachineKit.Wide
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow BlockFlow.Gen BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Level BlockFlow.Impl.Fair BlockFlow.Impl.Fair.Trace BlockFlow.Impl.Services
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.Program

/-! ## 1. Compile-time schedule constants and flat scalar packet types -/

/-- Compile-time constants collected from `clip_implements`, `clipStore_ops`,
`stage1_region`, `stage2_region`, and `MachineKit.Wide.extract`. -/
structure ScheduleParams where
  a_hier : ℕ
  A_setup : ℕ
  C_w : ℕ
  C1 : ℕ
  e1 : ℕ
  C2 : ℕ
  e2 : ℕ
  A_clip : ℕ
  C_sc : ℕ
  C_sm : ℕ
  K1 : ℕ
  C1_ex : ℕ
  d1_ex : ℕ
  K2 : ℕ
  C2_ex : ℕ
  d2_ex : ℕ

/-- Flat scalar input to Stage 0 schedule computation:
- `((n, m, J, K), (U, eps, p, lo))`
- `((hi, deg, k, sMax), (Q, blkLen, gateLen))`
- `(baseLen, xsLen)`. -/
abbrev SchedIn :=
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) ×
  ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) ×
  (ℕ × ℕ)

/-- Small scalar fields of `WideSeeds`, `evalParams`, and bisection schedule:
- `(ell, unit, kappaBits, W_0)`
- `(reps, fuel, hierBudget, hierGameExp)`
- `(quality, overlap, b_eval, W_eval)`
- `(steps, tps, tapeSlice, capAB)`. -/
abbrev SchedSmall :=
  (ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ)

/-- Wide-VM dimensions and output cap:
- `(L1, T1)`
- `(L2, T2)`
- `(capOut, totalTape)`. -/
abbrev SchedVM :=
  (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Complete small-word output of Stage 0 schedule computation. -/
abbrev SchedOut := SchedSmall × PowExps7 × SchedVM

def schedInOf (h : ParsedHigh) (bs : CircuitStore) (baseLen xsLen : ℕ) : SchedIn :=
  (((h.n, h.m, h.J, h.K), (h.U, h.eps, h.p, h.lo)),
   ((h.hi, h.deg, h.arity, h.sMax), (bs.1, bs.2.1.length, bs.2.2.length)),
   (baseLen, xsLen))

/-! ## 2. Exact polynomial formulas for hierarchy constants at `B_cut = 2 ^ (35 * ell)` -/

theorem logCount_two_pow (k : ℕ) : logCount (2 ^ k) = k + 2 := by
  unfold logCount
  have h1 : 2 ^ k < 2 ^ k + 1 := Nat.lt_succ_self _
  have h2 : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hcl : Nat.clog 2 (2 ^ k + 1) = k + 1 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow h2
    · by_contra hlt
      push Not at hlt
      have hle : Nat.clog 2 (2 ^ k + 1) ≤ k := by omega
      have hp := (Nat.le_pow_clog (by decide : 1 < 2) (2 ^ k + 1)).trans
        (Nat.pow_le_pow_right (by decide) hle)
      omega
  omega

theorem graphInputBits_inputDenom (ell : ℕ) :
    graphInputBits (inputDenom ell) ell = 60 * ell + 1 := by
  unfold graphInputBits inputDenom
  rw [Nat.clog_pow _ _ (by decide : 1 < 2)]
  omega

/-- Pure polynomial versions of `Approx.Level` / `Impl.Hierarchy` / `Impl.Level` bounds,
parameterized by `L = logCount B_cut` (and `c_aux = Nat.clog 2 (auxIterationRatio B_cut r)`). -/
def roundBoundP (L r : ℕ) : ℕ := 829440 * (r + 8) * (L * L)
def depthBoundP (L r : ℕ) : ℕ := 36 * roundBoundP L r * L
def levelCountP (L : ℕ) : ℕ := 1 + 3 * L
def invPhiP (L r : ℕ) : ℕ := 208 * (depthBoundP L r + 1) * roundBoundP L r
def KBoundP (L r : ℕ) : ℕ := 4 * roundBoundP L r + 1
def mixCostP (L r : ℕ) : ℕ := 6 * roundBoundP L r * invPhiP L r
def alphaP (L r : ℕ) : ℕ :=
  let v := depthBoundP L r * mixCostP L r
  if 1 ≤ v then v else 1
def betaP (L r : ℕ) : ℕ :=
  let v := 2 * depthBoundP L r * KBoundP L r
  if 1 ≤ v then v else 1
def qualityP (L r : ℕ) : ℕ :=
  let lc := levelCountP L
  16 * (lc * lc) * alphaP L r * betaP L r

def powNatSq31 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x16 * x8 * x4 * x2 * x

def powNatSq24 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x16 * x8

def powNatSq64 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  x32 * x32

def powNatSq74 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  let x64 := x32 * x32
  x64 * x8 * x2

def powNatSq35 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  x32 * x2 * x

def powNatSq256 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  let x64 := x32 * x32
  let x128 := x64 * x64
  x128 * x128

theorem powNatSq31_eq (x : ℕ) : powNatSq31 x = x ^ 31 := by unfold powNatSq31; ring
theorem powNatSq24_eq (x : ℕ) : powNatSq24 x = x ^ 24 := by unfold powNatSq24; ring
theorem powNatSq64_eq (x : ℕ) : powNatSq64 x = x ^ 64 := by unfold powNatSq64; ring
theorem powNatSq74_eq (x : ℕ) : powNatSq74 x = x ^ 74 := by unfold powNatSq74; ring
theorem powNatSq35_eq (x : ℕ) : powNatSq35 x = x ^ 35 := by unfold powNatSq35; ring
theorem powNatSq256_eq (x : ℕ) : powNatSq256 x = x ^ 256 := by unfold powNatSq256; ring

def responseP (L r : ℕ) : ℕ :=
  (729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2) * powNatSq31 (r + 8) * powNatSq74 L +
    (16 * 72 ^ 2 * auxQualityCoeff ^ 2) * powNatSq24 (r + 8) * powNatSq64 L

def pairP (L r : ℕ) : ℕ :=
  64 * (729 * (r + 8) * L + 2 * L + 1) +
    (729 * (r + 8) * L + 2 * L + responseP L r) * (64 * L)

def nodeP (L r : ℕ) : ℕ :=
  let rb := roundBoundP L r
  let pp := pairP L r
  32 + rb + 4 * pp + rb * (48 + 16 * rb + 40 * L + 4 * pp)

def hierBudgetP (L a_g : ℕ) : ℕ :=
  let r := gameExponent a_g
  3 * L * (4 + 2 * nodeP L r * (3 * depthBoundP L r + 2))

def invEpsP (L r : ℕ) : ℕ :=
  let rb := roundBoundP L r
  18 * (rb * rb)

def invGammaP (L r : ℕ) : ℕ := 2 * invEpsP L r * invPhiP L r

def auxBetaP (L r : ℕ) : ℕ :=
  2 * roundBoundP L r + 2 * depthBoundP L r * KBoundP L r + 2

def auxQualityP (L r : ℕ) : ℕ :=
  1 + (3 + 2 * auxBetaP L r) * (qualityP L r + 1) * invGammaP L r

def auxIterRatioP (B35 L r : ℕ) : ℕ :=
  let b1 := B35 + 1
  48 * (b1 * b1 * b1) * invEpsP L r * invGammaP L r

def hierWidthP (ell L r c_aux : ℕ) : ℕ :=
  let q := 60 * ell + 1
  let fc := 4 * c_aux + 1
  let invFA := 24 * fc * auxQualityP L r * invEpsP L r
  let f1 := 36 * invFA
  let resMWU := 8 * L * (f1 * f1)
  let f2 := 72 * auxQualityP L r
  let corMWU := 8 * L * (f2 * f2)
  let rb := roundBoundP L r
  let db := depthBoundP L r
  let lc := levelCountP L
  let pubConst := 10000000 * (rb + db + lc + 13)
  let gridW := 6 + 3 * (rb + 1) + (r + 5) * L
  let bf := q + pubConst + gridW + rb + resMWU + corMWU + L + 4
  let fib := 20 * bf
  let fo := lc + 2
  let fmb := 128 * ((fib + 1) * (fib + 1)) * (fc + 1)
  let route := fun (K : ℕ) =>
    let d := fmb
    let l := fib
    let w := fmb
    let v := fmb
    let pb := (d + 1) + (l + (w + 1)) + 4 + (v + 6)
    let ew := l + (w + 1) + 1
    let gr := d + (l + ew) + 1 + 2 * pb + 2
    let kk := 1 + K * gr
    pb + ((fo + 1) * (kk + kk + 1 + pb + 1) + d + (l + ew) + 1)
  let pfb := 4 * fmb + 6 + route resMWU + route corMWU
  let pfob := fib + (1 + fib) * fc + (fib + 5) + (1 + fib) * fib + (4 * fib + 26)
  let pnb := fib + pfb + pfob + fmb
  4000000 * pnb * (rb + 1) + q

theorem roundBoundP_eq (B r : ℕ) : roundBoundP (logCount B) r = roundBound B r := by
  unfold roundBoundP roundBound; ring

theorem depthBoundP_eq (B r : ℕ) : depthBoundP (logCount B) r = depthBound B r := by
  unfold depthBoundP depthBound; rw [roundBoundP_eq]

theorem levelCountP_eq (B : ℕ) : levelCountP (logCount B) = levelCountBound B := rfl

theorem invPhiP_eq (B r : ℕ) : invPhiP (logCount B) r = invPhiBound B r := by
  unfold invPhiP invPhiBound; rw [depthBoundP_eq, roundBoundP_eq]

theorem KBoundP_eq (B r : ℕ) : KBoundP (logCount B) r = KBound B r := by
  unfold KBoundP KBound; rw [roundBoundP_eq]

theorem mixCostP_eq (B r : ℕ) : mixCostP (logCount B) r = mixCostBound B r := by
  unfold mixCostP mixCostBound; rw [roundBoundP_eq, invPhiP_eq]

theorem alphaP_eq (B r : ℕ) : alphaP (logCount B) r = alphaBound B r := by
  unfold alphaP alphaBound; rw [depthBoundP_eq, mixCostP_eq]; dsimp only; split_ifs <;> omega

theorem betaP_eq (B r : ℕ) : betaP (logCount B) r = betaBound B r := by
  unfold betaP betaBound; rw [depthBoundP_eq, KBoundP_eq]; dsimp only; split_ifs <;> omega

theorem qualityP_eq (B r : ℕ) : qualityP (logCount B) r = qualityBound B r := by
  unfold qualityP qualityBound
  rw [levelCountP_eq, alphaP_eq, betaP_eq]; ring

theorem responseP_eq (B r : ℕ) : responseP (logCount B) r = responsePolynomial B r := by
  unfold responseP responsePolynomial
  rw [powNatSq31_eq, powNatSq74_eq, powNatSq24_eq, powNatSq64_eq]

theorem pairP_eq (B r : ℕ) : pairP (logCount B) r = pairPolynomial B r := by
  unfold pairP pairPolynomial; rw [responseP_eq]

theorem nodeP_eq (B r : ℕ) : nodeP (logCount B) r = nodePolynomial B r := by
  unfold nodeP nodePolynomial; rw [roundBoundP_eq, pairP_eq]

theorem hierBudgetP_eq (B a_g : ℕ) : hierBudgetP (logCount B) a_g = hierarchyPolynomial B a_g := by
  unfold hierBudgetP hierarchyPolynomial levelPolynomial
  dsimp only
  rw [nodeP_eq, depthBoundP_eq]

theorem invEpsP_eq (B r : ℕ) : invEpsP (logCount B) r = invEpsBound B r := by
  unfold invEpsP invEpsBound; rw [roundBoundP_eq]; ring

theorem invGammaP_eq (B r : ℕ) : invGammaP (logCount B) r = invGammaBound B r := by
  unfold invGammaP invGammaBound; rw [invEpsP_eq, invPhiP_eq]

theorem auxBetaP_eq (B r : ℕ) : auxBetaP (logCount B) r = auxβBound B r := by
  unfold auxBetaP auxβBound; rw [roundBoundP_eq, depthBoundP_eq, KBoundP_eq]

theorem auxQualityP_eq (B r : ℕ) : auxQualityP (logCount B) r = auxQualityBound B r := by
  unfold auxQualityP auxQualityBound; rw [auxBetaP_eq, qualityP_eq, invGammaP_eq]

theorem auxIterRatioP_eq (B r : ℕ) :
    auxIterRatioP B (logCount B) r = auxIterationRatio B r := by
  unfold auxIterRatioP auxIterationRatio
  rw [invEpsP_eq, invGammaP_eq]; ring

private theorem hierWidthP_eq_core (ell B35 r c_aux : ℕ)
    (hL : logCount B35 = 35 * ell + 2)
    (hca : c_aux = Nat.clog 2 (auxIterationRatio B35 r)) :
    hierWidthP ell (35 * ell + 2) r c_aux =
      hierarchyWidthPolynomial B35 r (60 * ell + 1) + (60 * ell + 1) := by
  have hfc : 4 * c_aux + 1 = fairCallsBound B35 r := by
    unfold fairCallsBound auxIterationBound; rw [hca]
  have hinvFA : 24 * (4 * c_aux + 1) * auxQualityP (35 * ell + 2) r * invEpsP (35 * ell + 2) r =
      invFairAccuracyBound B35 r := by
    unfold invFairAccuracyBound; rw [hfc, ← hL, auxQualityP_eq, invEpsP_eq]
  have hresMWU : 8 * (35 * ell + 2) *
      ((36 * (24 * (4 * c_aux + 1) * auxQualityP (35 * ell + 2) r * invEpsP (35 * ell + 2) r)) *
       (36 * (24 * (4 * c_aux + 1) * auxQualityP (35 * ell + 2) r * invEpsP (35 * ell + 2) r))) =
      residualMWUBound B35 r := by
    unfold residualMWUBound; rw [hinvFA, ← hL, pow_two]
  have hcorMWU : 8 * (35 * ell + 2) *
      ((72 * auxQualityP (35 * ell + 2) r) * (72 * auxQualityP (35 * ell + 2) r)) =
      correctionMWUBound B35 r := by
    unfold correctionMWUBound; rw [← hL, auxQualityP_eq, pow_two]
  have hbf : (60 * ell + 1) +
      10000000 * (roundBoundP (35 * ell + 2) r + depthBoundP (35 * ell + 2) r +
        levelCountP (35 * ell + 2) + 13) +
      (6 + 3 * (roundBoundP (35 * ell + 2) r + 1) + (r + 5) * (35 * ell + 2)) +
      roundBoundP (35 * ell + 2) r +
      residualMWUBound B35 r + correctionMWUBound B35 r + (35 * ell + 2) + 4 =
      beforeFairBits B35 r (60 * ell + 1) := by
    unfold beforeFairBits publicConstantBits gridWidthPolynomial
    rw [← hL, roundBoundP_eq, depthBoundP_eq, levelCountP_eq]
  have hfib : 20 * beforeFairBits B35 r (60 * ell + 1) = fairInputBits B35 r (60 * ell + 1) := rfl
  have hfmb : 128 * ((fairInputBits B35 r (60 * ell + 1) + 1) *
      (fairInputBits B35 r (60 * ell + 1) + 1)) * (fairCallsBound B35 r + 1) =
      Trace.fairMassBits (fairInputBits B35 r (60 * ell + 1)) (publicCounts B35 r) := by
    unfold Trace.fairMassBits publicCounts; rw [pow_two]
  unfold hierWidthP
  dsimp only
  rw [hresMWU, hcorMWU, hbf, hfib, hfc, hfmb]
  have hfo : levelCountP (35 * ell + 2) + 2 = fairOverlap B35 := by
    unfold fairOverlap; rw [← hL, levelCountP_eq]
  have hrb : roundBoundP (35 * ell + 2) r = roundBound B35 r := by rw [← hL, roundBoundP_eq]
  rw [hfo, hrb]
  rfl

theorem hierWidthP_eq (ell a_g : ℕ) :
    let B35 := 2 ^ (35 * ell)
    let r := gameExponent a_g
    hierWidthP ell (35 * ell + 2) r (Nat.clog 2 (auxIterRatioP B35 (35 * ell + 2) r)) =
      BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width ell a_g := by
  intro B35 r
  have hL : logCount B35 = 35 * ell + 2 := logCount_two_pow (35 * ell)
  have hq : graphInputBits (inputDenom ell) ell = 60 * ell + 1 := graphInputBits_inputDenom ell
  have hB_eq : BlockFlow.Impl.Online.bound ell = B35 := rfl
  have hca : Nat.clog 2 (auxIterRatioP B35 (35 * ell + 2) r) =
      Nat.clog 2 (auxIterationRatio B35 r) := by
    rw [← hL, auxIterRatioP_eq]
  unfold BlockFlow.Ipm.Nonlinear.Native.Hierarchy.width
  rw [hB_eq, hq, hierWidthP_eq_core ell B35 r _ hL hca]
  dsimp only [r]
  omega

/-! ## 3. Exact small-word schedule function & compiled `VerifiedRegion` -/

/-- Compute `scaleMult, subU, subEps, subR, interiorDen` from `SchedIn`, matching
`ParsedHigh.{scaleMult, subU, subEps, subR, interiorDen}` verbatim. -/
def schedDerived (x : SchedIn) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let n := x.1.1.1
  let m := x.1.1.2.1
  let K := x.1.1.2.2.2
  let U := x.1.2.1
  let eps := x.1.2.2.1
  let p := x.1.2.2.2.1
  let deg := x.2.1.1.2.1
  let sMax := x.2.1.1.2.2.2
  let twoU2 := 2 * U * U
  let sm := K * (1 + p * twoU2 + p * p * twoU2 * twoU2) + 1
  let sU := 64 * sm * U
  let sEps := 32 * sm * eps
  let sR := 4 + 2 * n + 2 * m + 2 * K + 2 * sU + 2 * p * deg + 2 * sMax
  let iDen := 64 * sU * U
  (sm, sU, sEps, sR, iDen)

/-- Stage 0 small-word schedule function (purely polynomial in `log R` and `size`,
never computing super-polynomial `2 ^ b`). -/
def highScheduleFn (P : ScheduleParams) (x : SchedIn) : SchedOut :=
  let n := x.1.1.1
  let m := x.1.1.2.1
  let J := x.1.1.2.2.1
  let K := x.1.1.2.2.2
  let U := x.1.2.1
  let eps := x.1.2.2.1
  let p := x.1.2.2.2.1
  let hi := x.2.1.1.1
  let deg := x.2.1.1.2.1
  let k := x.2.1.1.2.2.1
  let sMax := x.2.1.1.2.2.2
  let Q := x.2.1.2.1
  let blkLen := x.2.1.2.2.1
  let gateLen := x.2.1.2.2.2
  let baseLen := x.2.2.1
  let xsLen := x.2.2.2
  let drv := schedDerived x
  let sU := drv.2.1
  let sR := drv.2.2.2.1
  let iDen := drv.2.2.2.2
  -- 1. Core logarithms & bounded powers
  let ell := Nat.clog 2 sR
  let B := min (2 * sR) (2 ^ ell)
  let B35 := powNatSq35 B
  let steps := Nat.clog 2 (32 * hi * p + 1) + 1
  let tps := min (128 * hi * p + 4) (2 ^ steps)
  let cQ := Nat.clog 2 (Q + 1)
  let cP := Nat.clog 2 (p + 1)
  let cU := Nat.clog 2 (U + 1)
  let cK := Nat.clog 2 (64 * K + 1)
  let cM := Nat.clog 2 (m + 1)
  let cInt := Nat.clog 2 (iDen + 1)
  let cSubU := Nat.clog 2 (sU + 1)
  let hiU := if 8 * hi ≤ 2 * U then 2 * U else 8 * hi
  let W_ext := Nat.clog 2 (hiU * tps + p * p + 2) + 1
  let W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
  let kappaBits := 16 + 5 * cQ + 2 * cP
  let b_eval := if kappaBits + 6 ≤ cK + 1 then cK + 1 else kappaBits + 6
  let wLoad := 120 * ell + 1 + cM + 4 * cU + cInt + cSubU + 4
  let W_eval := if W_0 ≤ wLoad then wLoad else W_0
  -- 2. Square root of `2 * U / eps + 1` up to factor 2
  let ratioEps := 2 * U / eps + 1
  let cEps := Nat.clog 2 ratioEps
  let sqrtS := min (4 * ratioEps + 2) (2 ^ ((cEps + 1) / 2))
  -- 3. Exact hierarchy parameters
  let L_cut := 35 * ell + 2
  let r_g := gameExponent (P.a_hier + 1)
  let cAux := Nat.clog 2 (auxIterRatioP B35 L_cut r_g)
  let hierBudget := hierBudgetP L_cut (P.a_hier + 1)
  let hierWidth := hierWidthP ell L_cut r_g cAux
  let hierGameExp := r_g
  let quality := qualityP L_cut r_g
  let overlap := levelCountP L_cut
  let d_cut := cutDegree P.a_hier
  let unit := (d_cut + 1) *
    (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
  let reps := P.a_hier * ell + 15 * ell + 2
  let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
  let eFl := P.A_setup * (d_cut + 1) * ell
  -- 4. SmallSum powers, query work, and tape slice
  let smallSum := ell + unit + kappaBits + W_0 + 1
  let smallPow1 := smallSum ^ P.e1
  let smallPow2 := smallSum ^ P.e2
  let tBase := sMax + k + cP + 1
  let T_q1 := P.A_clip * tBase * (2 * P.C1 * smallSum + cQ + 1)
  let T_q2 := P.A_clip * tBase * (2 * P.C2 * smallSum + cQ + 1)
  let T_eval := P.A_clip * tBase * (b_eval + W_eval + cQ + 1)
  let tapeSlice :=
    P.C1 * (reps + 1) * (n + m * k + K + 1) * (p * deg) * (sqrtS + 1) * smallPow1 + 1
  let totalTape := (steps + 2) * tapeSlice
  -- 5. Metric cap exponent `eM` and VM widths `L1, L2`
  let big1 := baseLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + sR + Q + 8 * hi * tps + 2 * U * tps + 1000
  let cBig1 := Nat.clog 2 big1
  let eM := (P.e1 + 1) * (Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * cBig1 + 40) + 10
  let big2 := baseLen + xsLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + sR + Q + m + n + 8 * hi * tps + 2 * U * tps + 1000
  let cBig2 := Nat.clog 2 big2
  let L1 := (P.d1_ex + 1) * (Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * cBig2 + 40) + 20
  let L2_raw := (P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits +
    hierWidth + eFl + b_eval + 4 * cBig2 + 40) + 20
  let L2 := if L1 ≤ L2_raw then L2_raw else L1
  -- 6. Stage 1 and Stage 2 step clocks `T1, T2`
  let csOps := (P.C_sc + P.C_sm) * (blkLen + gateLen + 1)
  let k2 := k * k
  let B_R1 :=
    P.C1 * (reps + 1) *
      (csOps + (n + m * k2 * (k2 + T_q1) + K * (1 + T_q1) + 1) *
        (p * deg) * (sqrtS + 1) + 1) * smallPow1 +
    P.C1 * fuel * (tapeSlice + 1) + 1
  let B_R2 :=
    P.C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 + 1
  let cost1 :=
    (steps + 2) * (B_R1 + B_R2 + 6 * P.C_sc * (blkLen + gateLen + 1) + 2 * tapeSlice +
      20 * n + 35 * m + 25 * J + K * (T_eval + 10 * b_eval + 70) + 600) +
    6 * (n + m + J + K + 1) + 200
  let T1 := P.K1 * (cost1 + baseLen + 23 + xsLen + 20) + 50
  let cost2 :=
    2 * P.C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 +
    2 * (10 * m + 22 * J + K * (T_eval + 10 * b_eval + 70) + 120) +
    2 * P.C_sc * (blkLen + gateLen + 1) +
    6 * (n + m + J + K + 1) + 200
  let T2 := P.K2 * (cost2 + baseLen + 26 + 4 * m + 4 * n + 20) + 50
  let capAB := 8 * hi * tps
  let capOut := powNatSq256 (sR + 2)
  let smOut : SchedSmall :=
    ((ell, unit, kappaBits, W_0),
     (reps, fuel, hierBudget, hierGameExp),
     (quality, overlap, b_eval, W_eval),
     (steps, tps, tapeSlice, capAB))
  let exOut : PowExps7 := (ell, unit, kappaBits, eM, hierWidth, eFl, b_eval)
  let vmOut : SchedVM := ((L1, T1), (L2, T2), (capOut, totalTape))
  (smOut, exOut, vmOut)

/-- Helper: run `ceilLogRegion` on `f s` while keeping state `s`. -/
private noncomputable def withClog {S : Type} [Layout S] [Formalgo.Code S ℕ] [Loader S]
    [Layout.MetricBound S] (f : S → ℕ) (prep : VerifiedRegion (fun s : S => (f s, s))) :
    VerifiedRegion (fun s : S => (Nat.clog 2 (f s), s)) :=
  (prep.thenDo (ceilLogRegion.first S)).congr (fun _ => rfl)

/-- Helper: run `cappedDyadicRegion` on `(e s, cap s)` while keeping state `s`. -/
private noncomputable def withDyadic {S : Type} [Layout S] [Formalgo.Code S ℕ] [Loader S]
    [Layout.MetricBound S] (e cap : S → ℕ)
    (prep : VerifiedRegion (fun s : S => ((e s, cap s), s))) :
    VerifiedRegion (fun s : S => (min (cap s) (2 ^ e s), s)) :=
  (prep.thenDo (cappedDyadicRegion.first S)).congr (fun _ => rfl)

/-- Helper: run `VerifiedRegion.fixedPower d` on `f s` while keeping state `s`. -/
private noncomputable def withFixedPow {S : Type} [Layout S] [Formalgo.Code S ℕ] [Loader S]
    [Layout.MetricBound S] (d : ℕ) (f : S → ℕ)
    (prep : VerifiedRegion (fun s : S => (f s, s))) :
    VerifiedRegion (fun s : S => (f s ^ d, s)) :=
  (prep.thenDo ((VerifiedRegion.fixedPower d).first S)).congr (fun _ => rfl)

-- Intermediate state types for clean step-by-step compilation of `highScheduleRegion`.
abbrev S0 := SchedIn × (ℕ × ℕ × ℕ × ℕ × ℕ)
-- `(x, (sm, sU, sEps, sR, iDen))`
abbrev Logs1 := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
-- `((ell, B, steps, tps), (cQ, cP, cU, cK), (cM, cInt, cSubU))`
abbrev Logs2 := (ℕ × ℕ × ℕ) × (ℕ × ℕ)
-- `((W_ext, sqrtS, cAux), (smallPow1, smallPow2))`

def stepLogs1Fn (x : SchedIn) : S0 × Logs1 :=
  let drv := schedDerived x
  let sU := drv.2.1
  let sR := drv.2.2.2.1
  let iDen := drv.2.2.2.2
  let ell := Nat.clog 2 sR
  let B := min (2 * sR) (2 ^ ell)
  let steps := Nat.clog 2 (32 * x.2.1.1.1 * x.1.2.2.2.1 + 1) + 1
  let tps := min (128 * x.2.1.1.1 * x.1.2.2.2.1 + 4) (2 ^ steps)
  let cQ := Nat.clog 2 (x.2.1.2.1 + 1)
  let cP := Nat.clog 2 (x.1.2.2.2.1 + 1)
  let cU := Nat.clog 2 (x.1.2.1 + 1)
  let cK := Nat.clog 2 (64 * x.1.1.2.2.2 + 1)
  let cM := Nat.clog 2 (x.1.1.2.1 + 1)
  let cInt := Nat.clog 2 (iDen + 1)
  let cSubU := Nat.clog 2 (sU + 1)
  ((x, drv), ((ell, B, steps, tps), (cQ, cP, cU, cK), (cM, cInt, cSubU)))

set_option maxHeartbeats 3000000 in
-- 9 sequential scalar `ceilLog`/`cappedDyadic` calls on `SchedIn`.
private noncomputable def stepLogs1Region : VerifiedRegion stepLogs1Fn :=
  let r0 : VerifiedRegion (fun x : SchedIn => (x, schedDerived x)) :=
    verified_action(fun x : SchedIn => (x, schedDerived x))
  let r1 := r0.thenDo (withClog (fun s : S0 => s.2.2.2.2.1)
    (verified_action(fun s : S0 => (s.2.2.2.2.1, s))))
  -- (ell, S0)
  let r2 := r1.thenDo (withDyadic (fun z : ℕ × S0 => z.1) (fun z => 2 * z.2.2.2.2.2.1)
    (verified_action(fun z : ℕ × S0 => ((z.1, 2 * z.2.2.2.2.2.1), z))))
  -- (B, (ell, S0))
  let r3 := (r2.thenDo (verified_action(fun z : ℕ × ℕ × S0 =>
      ((z.2.1, z.1), z.2.2)))).thenDo
    (withClog (fun z : (ℕ × ℕ) × S0 => 32 * z.2.1.2.1.1.1 * z.2.1.1.2.2.2.1 + 1)
      (verified_action(fun z : (ℕ × ℕ) × S0 =>
        (32 * z.2.1.2.1.1.1 * z.2.1.1.2.2.2.1 + 1, z))))
  -- (cSteps, ((ell, B), S0))
  let r4 := (r3.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ) × S0 =>
      ((z.2.1.1, z.2.1.2, z.1 + 1), z.2.2)))).thenDo
    (withDyadic (fun z : (ℕ × ℕ × ℕ) × S0 => z.1.2.2)
      (fun z => 128 * z.2.1.2.1.1.1 * z.2.1.1.2.2.2.1 + 4)
      (verified_action(fun z : (ℕ × ℕ × ℕ) × S0 =>
        ((z.1.2.2, 128 * z.2.1.2.1.1.1 * z.2.1.1.2.2.2.1 + 4), z))))
  -- (tps, ((ell, B, steps), S0))
  let r5 := (r4.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ × ℕ) × S0 =>
      ((z.2.1.1, z.2.1.2.1, z.2.1.2.2, z.1), z.2.2)))).thenDo
    (withClog (fun z : (ℕ × ℕ × ℕ × ℕ) × S0 => z.2.1.2.1.2.1 + 1)
      (verified_action(fun z : (ℕ × ℕ × ℕ × ℕ) × S0 => (z.2.1.2.1.2.1 + 1, z))))
  -- (cQ, (A4, S0))
  let r6 := (r5.thenDo (withClog (fun z : ℕ × (ℕ × ℕ × ℕ × ℕ) × S0 => z.2.2.1.1.2.2.2.1 + 1)
      (verified_action(fun z : ℕ × (ℕ × ℕ × ℕ × ℕ) × S0 => (z.2.2.1.1.2.2.2.1 + 1, z))))).thenDo
    (verified_action(fun z : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ) × S0 =>
      ((z.2.2.1, (z.2.1, z.1)), z.2.2.2)))
  -- ((A4, (cQ, cP)), S0)
  let r7 := (r6.thenDo (withClog (fun z : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × S0 => z.2.1.1.2.1 + 1)
      (verified_action(fun z : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × S0 => (z.2.1.1.2.1 + 1, z))))).thenDo
    (withClog (fun z : ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × S0 => 64 * z.2.2.1.1.1.2.2.2 + 1)
      (verified_action(fun z : ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × S0 =>
        (64 * z.2.2.1.1.1.2.2.2 + 1, z))))
  -- (cK, (cU, ((A4, (cQ, cP)), S0)))
  let r8 := (r7.thenDo (verified_action(fun z : ℕ × ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) × S0 =>
      ((z.2.2.1.1, (z.2.2.1.2.1, z.2.2.1.2.2, z.2.1, z.1)), z.2.2.2)))).thenDo
    (withClog (fun z : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 => z.2.1.1.1.2.1 + 1)
      (verified_action(fun z : ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 => (z.2.1.1.1.2.1 + 1, z))))
  -- (cM, ((A4, B4), S0))
  let r9 := (r8.thenDo (withClog (fun z : ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 =>
      z.2.2.2.2.2.2.2 + 1)
      (verified_action(fun z : ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 =>
        (z.2.2.2.2.2.2.2 + 1, z))))).thenDo
    (withClog (fun z : ℕ × ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 =>
      z.2.2.2.2.2.1 + 1)
      (verified_action(fun z : ℕ × ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 =>
        (z.2.2.2.2.2.1 + 1, z))))
  (r9.thenDo (verified_action(fun z : ℕ × ℕ × ℕ × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) × S0 =>
    (z.2.2.2.2, (z.2.2.2.1.1, z.2.2.2.1.2, (z.2.2.1, z.2.1, z.1)))))).congr (fun _ => rfl)

def stepLogs2Fn (P : ScheduleParams) (s : S0 × Logs1) : (S0 × Logs1) × Logs2 :=
  let x := s.1.1
  let U := x.1.2.1
  let eps := x.1.2.2.1
  let p := x.1.2.2.2.1
  let hi := x.2.1.1.1
  let ell := s.2.1.1
  let B := s.2.1.2.1
  let tps := s.2.1.2.2.2
  let cQ := s.2.2.1.1
  let cP := s.2.2.1.2.1
  let cU := s.2.2.1.2.2.1
  let hiU := if 8 * hi ≤ 2 * U then 2 * U else 8 * hi
  let W_ext := Nat.clog 2 (hiU * tps + p * p + 2) + 1
  let ratioEps := 2 * U / eps + 1
  let cEps := Nat.clog 2 ratioEps
  let sqrtS := min (4 * ratioEps + 2) (2 ^ ((cEps + 1) / 2))
  let L_cut := 35 * ell + 2
  let r_g := gameExponent (P.a_hier + 1)
  let cAux := Nat.clog 2 (auxIterRatioP (powNatSq35 B) L_cut r_g)
  let W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
  let kappaBits := 16 + 5 * cQ + 2 * cP
  let d_cut := cutDegree P.a_hier
  let unit := (d_cut + 1) *
    (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
  let smallSum := ell + unit + kappaBits + W_0 + 1
  (s, ((W_ext, sqrtS, cAux), (smallSum ^ P.e1, smallSum ^ P.e2)))

/-- Flat tuple of 19 compile-time schedule constants injected via `Write.tableRegion`
so no free Lean `ℕ` variables appear inside quoted `verified_action` blocks. -/
private abbrev PConst :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
  (ℕ × ℕ × ℕ × ℕ)

private def paramList (P : ScheduleParams) : List ℕ :=
  [P.a_hier, gameExponent (P.a_hier + 1), cutDegree P.a_hier, P.A_setup, P.C_w,
   P.C1, P.C2, P.A_clip, P.C_sc, P.C_sm,
   P.K1, Nat.clog 2 (P.C1 + 1), Nat.clog 2 (P.C1_ex + 1), P.d1_ex, P.K2,
   Nat.clog 2 (P.C2_ex + 1), P.d2_ex, P.e1, P.e2]

private def paramTuple (P : ScheduleParams) : PConst :=
  ((P.a_hier, gameExponent (P.a_hier + 1), cutDegree P.a_hier, P.A_setup, P.C_w),
   (P.C1, P.C2, P.A_clip, P.C_sc, P.C_sm),
   (P.K1, Nat.clog 2 (P.C1 + 1), Nat.clog 2 (P.C1_ex + 1), P.d1_ex, P.K2),
   (Nat.clog 2 (P.C2_ex + 1), P.d2_ex, P.e1, P.e2))

private noncomputable def pushNatRegion (S : Type) [Formalgo.Code S ℕ] [Layout S] [Loader S]
    [Layout.MetricBound S] (v : ℕ) : VerifiedRegion (fun s : S => (v, s)) :=
  ((verified_action(fun s : S => ((0 : ℕ), s))).thenDo
    ((BlockFlow.MaxFlow.Public.Write.scalarRegion v).first S)).congr (fun _ => rfl)

private theorem pushNatRegion_cost (S : Type) [Formalgo.Code S ℕ] [Layout S] [Loader S]
    [Layout.MetricBound S] (v : ℕ) (s : S) :
    (pushNatRegion S v).plan.cost s = 2 := by
  simp only [pushNatRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost,
    BlockFlow.MaxFlow.Public.Write.scalar_cost]

private noncomputable def constNat5Region (a b c d e : ℕ) :
    VerifiedRegion (fun _ : ℕ => (a, b, c, d, e)) :=
  (((((BlockFlow.MaxFlow.Public.Write.scalarRegion e).thenDo
      (pushNatRegion ℕ d)).thenDo
      (pushNatRegion (ℕ × ℕ) c)).thenDo
      (pushNatRegion (ℕ × ℕ × ℕ) b)).thenDo
      (pushNatRegion (ℕ × ℕ × ℕ × ℕ) a)).congr (fun _ => rfl)

private theorem constNat5Region_cost (a b c d e x : ℕ) :
    (constNat5Region a b c d e).plan.cost x = 9 := by
  simp only [constNat5Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    BlockFlow.MaxFlow.Public.Write.scalar_cost, pushNatRegion_cost]

private noncomputable def constNat4Region (a b c d : ℕ) :
    VerifiedRegion (fun _ : ℕ => (a, b, c, d)) :=
  ((((BlockFlow.MaxFlow.Public.Write.scalarRegion d).thenDo
      (pushNatRegion ℕ c)).thenDo
      (pushNatRegion (ℕ × ℕ) b)).thenDo
      (pushNatRegion (ℕ × ℕ × ℕ) a)).congr (fun _ => rfl)

private theorem constNat4Region_cost (a b c d x : ℕ) :
    (constNat4Region a b c d).plan.cost x = 7 := by
  simp only [constNat4Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    BlockFlow.MaxFlow.Public.Write.scalar_cost, pushNatRegion_cost]

private noncomputable def constPConstRegion (P : ScheduleParams) :
    VerifiedRegion (fun _ : ℕ => paramTuple P) :=
  let r4 := constNat4Region (Nat.clog 2 (P.C2_ex + 1)) P.d2_ex P.e1 P.e2
  let r3 := constNat5Region P.K1 (Nat.clog 2 (P.C1 + 1)) (Nat.clog 2 (P.C1_ex + 1)) P.d1_ex P.K2
  let r2 := constNat5Region P.C1 P.C2 P.A_clip P.C_sc P.C_sm
  let r1 := constNat5Region P.a_hier (gameExponent (P.a_hier + 1)) (cutDegree P.a_hier) P.A_setup P.C_w
  let s1 := r4.thenDo ((verified_action(fun g4 : ℕ × ℕ × ℕ × ℕ => ((0 : ℕ), g4))).thenDo
    (r3.first (ℕ × ℕ × ℕ × ℕ)))
  let s2 := s1.thenDo ((verified_action(fun g34 : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => ((0 : ℕ), g34))).thenDo
    (r2.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))))
  let s3 := s2.thenDo ((verified_action(fun g234 : (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => ((0 : ℕ), g234))).thenDo
    (r1.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ))))
  s3.congr (fun _ => rfl)

private theorem constPConstRegion_cost (P : ScheduleParams) (x : ℕ) :
    (constPConstRegion P).plan.cost x = 37 := by
  simp only [constPConstRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, constNat4Region_cost, constNat5Region_cost]

private noncomputable def attachParamsRegion (S : Type) [Formalgo.Code S ℕ] [Layout S] [Loader S]
    [Layout.MetricBound S]
    (P : ScheduleParams) : VerifiedRegion (fun s : S => (paramTuple P, s)) :=
  ((verified_action(fun s : S => ((0 : ℕ), s))).thenDo
    ((constPConstRegion P).first S)).congr (fun _ => rfl)

private theorem attachParamsRegion_cost (S : Type) [Formalgo.Code S ℕ] [Layout S] [Loader S]
    [Layout.MetricBound S]
    (P : ScheduleParams) (s : S) :
    (attachParamsRegion S P).plan.cost s = 38 := by
  simp only [attachParamsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, constPConstRegion_cost]

set_option maxHeartbeats 4000000 in
-- 4 `ceilLog`/`cappedDyadic` calls + 2 `fixedPower` calls for `smallSum^e1`, `smallSum^e2`.
private noncomputable def stepLogs2Region (P : ScheduleParams) :
    VerifiedRegion (stepLogs2Fn P) :=
  let r0 := attachParamsRegion (S0 × Logs1) P
  let r1 := r0.thenDo (withClog (fun p : PConst × (S0 × Logs1) =>
      let hi := p.2.1.1.2.1.1.1
      let U := p.2.1.1.1.2.1
      let pw := p.2.1.1.1.2.2.2.1
      let tps := p.2.2.1.2.2.2
      (if 8 * hi ≤ 2 * U then 2 * U else 8 * hi) * tps + pw * pw + 2)
    (verified_action(fun p : PConst × (S0 × Logs1) =>
      let hi := p.2.1.1.2.1.1.1
      let U := p.2.1.1.1.2.1
      let pw := p.2.1.1.1.2.2.2.1
      let tps := p.2.2.1.2.2.2
      ((if 8 * hi ≤ 2 * U then 2 * U else 8 * hi) * tps + pw * pw + 2, p))))
  let r2 := (r1.thenDo (verified_action(fun z : ℕ × (PConst × (S0 × Logs1)) =>
      (z.1 + 1, z.2)))).thenDo
    (withClog (fun z : ℕ × (PConst × (S0 × Logs1)) =>
        2 * z.2.2.1.1.1.2.1 / z.2.2.1.1.1.2.2.1 + 1)
      (verified_action(fun z : ℕ × (PConst × (S0 × Logs1)) =>
        (2 * z.2.2.1.1.1.2.1 / z.2.2.1.1.1.2.2.1 + 1, z))))
  let r3 := r2.thenDo (withDyadic (fun z : ℕ × ℕ × (PConst × (S0 × Logs1)) => (z.1 + 1) / 2)
    (fun z => 4 * (2 * z.2.2.2.1.1.1.2.1 / z.2.2.2.1.1.1.2.2.1 + 1) + 2)
    (verified_action(fun z : ℕ × ℕ × (PConst × (S0 × Logs1)) =>
      (((z.1 + 1) / 2, 4 * (2 * z.2.2.2.1.1.1.2.1 / z.2.2.2.1.1.1.2.2.1 + 1) + 2), z))))
  let r4 := (r3.thenDo (verified_action(fun z : ℕ × ℕ × ℕ × (PConst × (S0 × Logs1)) =>
      ((z.2.2.1, z.1), z.2.2.2)))).thenDo
    (withClog (fun z : (ℕ × ℕ) × (PConst × (S0 × Logs1)) =>
        auxIterRatioP (powNatSq35 z.2.2.2.1.2.1) (35 * z.2.2.2.1.1 + 2) z.2.1.1.2.1)
      (verified_action(fun z : (ℕ × ℕ) × (PConst × (S0 × Logs1)) =>
        (auxIterRatioP (powNatSq35 z.2.2.2.1.2.1) (35 * z.2.2.2.1.1 + 2) z.2.1.1.2.1, z))))
  let r5 := (r4.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ) × (PConst × (S0 × Logs1)) =>
      let pc := z.2.2.1
      let d_cut := pc.1.2.2.1
      let C_w := pc.1.2.2.2.2
      let ell := z.2.2.2.2.1.1
      let cQ := z.2.2.2.2.2.1.1
      let cP := z.2.2.2.2.2.1.2.1
      let cU := z.2.2.2.2.2.1.2.2.1
      let W_ext := z.2.1.1
      let W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
      let kappaBits := 16 + 5 * cQ + 2 * cP
      let unit := (d_cut + 1) *
        (C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
      let smallSum := ell + unit + kappaBits + W_0 + 1
      (smallSum, (z.2.1.1, z.2.1.2, z.1), z.2.2.2)))).thenDo
    (withFixedPow P.e1 (fun z : ℕ × (ℕ × ℕ × ℕ) × (S0 × Logs1) => z.1)
      (verified_action(fun z : ℕ × (ℕ × ℕ × ℕ) × (S0 × Logs1) => (z.1, z))))
  let r6 := r5.thenDo (withFixedPow P.e2
    (fun z : ℕ × ℕ × (ℕ × ℕ × ℕ) × (S0 × Logs1) => z.2.1)
    (verified_action(fun z : ℕ × ℕ × (ℕ × ℕ × ℕ) × (S0 × Logs1) => (z.2.1, z))))
  (r6.thenDo (verified_action(fun z : ℕ × ℕ × ℕ × (ℕ × ℕ × ℕ) × (S0 × Logs1) =>
    (z.2.2.2.2, (z.2.2.2.1, (z.2.1, z.1)))))).congr (fun _ => rfl)

private def stepFinishFn (P : ScheduleParams) (s : (S0 × Logs1) × Logs2) : SchedOut :=
  let x := s.1.1.1
  let drv := s.1.1.2
  let n := x.1.1.1
  let m := x.1.1.2.1
  let J := x.1.1.2.2.1
  let K := x.1.1.2.2.2
  let U := x.1.2.1
  let p := x.1.2.2.2.1
  let hi := x.2.1.1.1
  let deg := x.2.1.1.2.1
  let k := x.2.1.1.2.2.1
  let sMax := x.2.1.1.2.2.2
  let Q := x.2.1.2.1
  let blkLen := x.2.1.2.2.1
  let gateLen := x.2.1.2.2.2
  let baseLen := x.2.2.1
  let xsLen := x.2.2.2
  let sR := drv.2.2.2.1
  let ell := s.1.2.1.1
  let steps := s.1.2.1.2.2.1
  let tps := s.1.2.1.2.2.2
  let cQ := s.1.2.2.1.1
  let cP := s.1.2.2.1.2.1
  let cU := s.1.2.2.1.2.2.1
  let cK := s.1.2.2.1.2.2.2
  let cM := s.1.2.2.2.1
  let cInt := s.1.2.2.2.2.1
  let cSubU := s.1.2.2.2.2.2
  let W_ext := s.2.1.1
  let sqrtS := s.2.1.2.1
  let cAux := s.2.1.2.2
  let smallPow1 := s.2.2.1
  let smallPow2 := s.2.2.2
  let W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
  let kappaBits := 16 + 5 * cQ + 2 * cP
  let b_eval := if kappaBits + 6 ≤ cK + 1 then cK + 1 else kappaBits + 6
  let wLoad := 120 * ell + 1 + cM + 4 * cU + cInt + cSubU + 4
  let W_eval := if W_0 ≤ wLoad then wLoad else W_0
  let L_cut := 35 * ell + 2
  let r_g := gameExponent (P.a_hier + 1)
  let hierBudget := hierBudgetP L_cut (P.a_hier + 1)
  let hierWidth := hierWidthP ell L_cut r_g cAux
  let hierGameExp := r_g
  let quality := qualityP L_cut r_g
  let overlap := levelCountP L_cut
  let d_cut := cutDegree P.a_hier
  let unit := (d_cut + 1) *
    (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
  let reps := P.a_hier * ell + 15 * ell + 2
  let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
  let eFl := P.A_setup * (d_cut + 1) * ell
  let smallSum := ell + unit + kappaBits + W_0 + 1
  let tBase := sMax + k + cP + 1
  let T_q1 := P.A_clip * tBase * (2 * P.C1 * smallSum + cQ + 1)
  let T_q2 := P.A_clip * tBase * (2 * P.C2 * smallSum + cQ + 1)
  let T_eval := P.A_clip * tBase * (b_eval + W_eval + cQ + 1)
  let tapeSlice :=
    P.C1 * (reps + 1) * (n + m * k + K + 1) * (p * deg) * (sqrtS + 1) * smallPow1 + 1
  let totalTape := (steps + 2) * tapeSlice
  let big1 := baseLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + sR + Q + 8 * hi * tps + 2 * U * tps + 1000
  let cBig1 := Nat.clog 2 big1
  let eM := (P.e1 + 1) * (Nat.clog 2 (P.C1 + 1) + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * cBig1 + 40) + 10
  let big2 := baseLen + xsLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + sR + Q + m + n + 8 * hi * tps + 2 * U * tps + 1000
  let cBig2 := Nat.clog 2 big2
  let L1 := (P.d1_ex + 1) * (Nat.clog 2 (P.C1_ex + 1) + eM + ell + unit + kappaBits + hierWidth +
    eFl + b_eval + 4 * cBig2 + 40) + 20
  let L2_raw := (P.d2_ex + 1) * (Nat.clog 2 (P.C2_ex + 1) + L1 + eM + ell + unit + kappaBits +
    hierWidth + eFl + b_eval + 4 * cBig2 + 40) + 20
  let L2 := if L1 ≤ L2_raw then L2_raw else L1
  let csOps := (P.C_sc + P.C_sm) * (blkLen + gateLen + 1)
  let k2 := k * k
  let B_R1 :=
    P.C1 * (reps + 1) *
      (csOps + (n + m * k2 * (k2 + T_q1) + K * (1 + T_q1) + 1) *
        (p * deg) * (sqrtS + 1) + 1) * smallPow1 +
    P.C1 * fuel * (tapeSlice + 1) + 1
  let B_R2 :=
    P.C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 + 1
  let cost1 :=
    (steps + 2) * (B_R1 + B_R2 + 6 * P.C_sc * (blkLen + gateLen + 1) + 2 * tapeSlice +
      20 * n + 35 * m + 25 * J + K * (T_eval + 10 * b_eval + 70) + 600) +
    6 * (n + m + J + K + 1) + 200
  let T1 := P.K1 * (cost1 + baseLen + 23 + xsLen + 20) + 50
  let cost2 :=
    2 * P.C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 +
    2 * (10 * m + 22 * J + K * (T_eval + 10 * b_eval + 70) + 120) +
    2 * P.C_sc * (blkLen + gateLen + 1) +
    6 * (n + m + J + K + 1) + 200
  let T2 := P.K2 * (cost2 + baseLen + 26 + 4 * m + 4 * n + 20) + 50
  let capAB := 8 * hi * tps
  let capOut := powNatSq256 (sR + 2)
  (((ell, unit, kappaBits, W_0),
    (reps, fuel, hierBudget, hierGameExp),
    (quality, overlap, b_eval, W_eval),
    (steps, tps, tapeSlice, capAB)),
   (ell, unit, kappaBits, eM, hierWidth, eFl, b_eval),
   ((L1, T1), (L2, T2), (capOut, totalTape)))

abbrev FinMid :=
  SchedSmall × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  -- `(smOut, (hierWidth, eFl, totalTape), (T1, T2, capOut), (big1, big2, 0))`

def stepFinishPre (P : ScheduleParams) (s : (S0 × Logs1) × Logs2) : FinMid :=
  let x := s.1.1.1
  let drv := s.1.1.2
  let n := x.1.1.1
  let m := x.1.1.2.1
  let J := x.1.1.2.2.1
  let K := x.1.1.2.2.2
  let U := x.1.2.1
  let p := x.1.2.2.2.1
  let hi := x.2.1.1.1
  let deg := x.2.1.1.2.1
  let k := x.2.1.1.2.2.1
  let sMax := x.2.1.1.2.2.2
  let Q := x.2.1.2.1
  let blkLen := x.2.1.2.2.1
  let gateLen := x.2.1.2.2.2
  let baseLen := x.2.2.1
  let xsLen := x.2.2.2
  let sR := drv.2.2.2.1
  let ell := s.1.2.1.1
  let steps := s.1.2.1.2.2.1
  let tps := s.1.2.1.2.2.2
  let cQ := s.1.2.2.1.1
  let cP := s.1.2.2.1.2.1
  let cU := s.1.2.2.1.2.2.1
  let cK := s.1.2.2.1.2.2.2
  let cM := s.1.2.2.2.1
  let cInt := s.1.2.2.2.2.1
  let cSubU := s.1.2.2.2.2.2
  let W_ext := s.2.1.1
  let sqrtS := s.2.1.2.1
  let cAux := s.2.1.2.2
  let smallPow1 := s.2.2.1
  let smallPow2 := s.2.2.2
  let W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
  let kappaBits := 16 + 5 * cQ + 2 * cP
  let b_eval := if kappaBits + 6 ≤ cK + 1 then cK + 1 else kappaBits + 6
  let wLoad := 120 * ell + 1 + cM + 4 * cU + cInt + cSubU + 4
  let W_eval := if W_0 ≤ wLoad then wLoad else W_0
  let L_cut := 35 * ell + 2
  let r_g := gameExponent (P.a_hier + 1)
  let hierBudget := hierBudgetP L_cut (P.a_hier + 1)
  let hierWidth := hierWidthP ell L_cut r_g cAux
  let hierGameExp := r_g
  let quality := qualityP L_cut r_g
  let overlap := levelCountP L_cut
  let d_cut := cutDegree P.a_hier
  let unit := (d_cut + 1) *
    (P.C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
  let reps := P.a_hier * ell + 15 * ell + 2
  let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
  let eFl := P.A_setup * (d_cut + 1) * ell
  let smallSum := ell + unit + kappaBits + W_0 + 1
  let tBase := sMax + k + cP + 1
  let T_q1 := P.A_clip * tBase * (2 * P.C1 * smallSum + cQ + 1)
  let T_q2 := P.A_clip * tBase * (2 * P.C2 * smallSum + cQ + 1)
  let T_eval := P.A_clip * tBase * (b_eval + W_eval + cQ + 1)
  let tapeSlice :=
    P.C1 * (reps + 1) * (n + m * k + K + 1) * (p * deg) * (sqrtS + 1) * smallPow1 + 1
  let totalTape := (steps + 2) * tapeSlice
  let big1 := baseLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + sR + Q + 8 * hi * tps + 2 * U * tps + 1000
  let big2 := baseLen + xsLen + totalTape + hierBudget + quality + overlap + fuel + reps +
    tps + sR + Q + m + n + 8 * hi * tps + 2 * U * tps + 1000
  let csOps := (P.C_sc + P.C_sm) * (blkLen + gateLen + 1)
  let k2 := k * k
  let B_R1 :=
    P.C1 * (reps + 1) *
      (csOps + (n + m * k2 * (k2 + T_q1) + K * (1 + T_q1) + 1) *
        (p * deg) * (sqrtS + 1) + 1) * smallPow1 +
    P.C1 * fuel * (tapeSlice + 1) + 1
  let B_R2 :=
    P.C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 + 1
  let cost1 :=
    (steps + 2) * (B_R1 + B_R2 + 6 * P.C_sc * (blkLen + gateLen + 1) + 2 * tapeSlice +
      20 * n + 35 * m + 25 * J + K * (T_eval + 10 * b_eval + 70) + 600) +
    6 * (n + m + J + K + 1) + 200
  let T1 := P.K1 * (cost1 + baseLen + 23 + xsLen + 20) + 50
  let cost2 :=
    2 * P.C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 +
    2 * (10 * m + 22 * J + K * (T_eval + 10 * b_eval + 70) + 120) +
    2 * P.C_sc * (blkLen + gateLen + 1) +
    6 * (n + m + J + K + 1) + 200
  let T2 := P.K2 * (cost2 + baseLen + 26 + 4 * m + 4 * n + 20) + 50
  let capAB := 8 * hi * tps
  let capOut := powNatSq256 (sR + 2)
  (((ell, unit, kappaBits, W_0),
    (reps, fuel, hierBudget, hierGameExp),
    (quality, overlap, b_eval, W_eval),
    (steps, tps, tapeSlice, capAB)),
   (hierWidth, eFl, totalTape),
   (T1, T2, capOut),
   (big1, big2, 0))

set_option maxHeartbeats 4000000 in
-- Final polynomial assembly + 2 `ceilLog` calls for `eM`, `L1`, `L2`.
private noncomputable def stepFinishRegion (P : ScheduleParams) :
    VerifiedRegion (stepFinishFn P) :=
  let rInit := attachParamsRegion ((S0 × Logs1) × Logs2) P
  -- Action A: compute `(hierBudget, hierWidth, quality, overlap)` from `(pc, ell, cAux)`
  let actH :=
    verified_action(fun z : PConst × ((S0 × Logs1) × Logs2) =>
      let pc := z.1
      let a_hier := pc.1.1
      let r_g := pc.1.2.1
      let ell := z.2.1.2.1.1
      let L_cut := 35 * ell + 2
      ((hierBudgetP L_cut (a_hier + 1),
        hierWidthP ell L_cut r_g z.2.2.1.2.2,
        qualityP L_cut r_g,
        levelCountP L_cut), z))
  -- Action B: assemble `(pc, FinMid)`
  let actM :=
    verified_action(fun z : (ℕ × ℕ × ℕ × ℕ) × (PConst × ((S0 × Logs1) × Logs2)) =>
      let hierBudget := z.1.1
      let hierWidth := z.1.2.1
      let quality := z.1.2.2.1
      let overlap := z.1.2.2.2
      let pc := z.2.1
      let a_hier := pc.1.1
      let r_g := pc.1.2.1
      let d_cut := pc.1.2.2.1
      let A_setup := pc.1.2.2.2.1
      let C_w := pc.1.2.2.2.2
      let C1 := pc.2.1.1
      let C2 := pc.2.1.2.1
      let A_clip := pc.2.1.2.2.1
      let C_sc := pc.2.1.2.2.2.1
      let C_sm := pc.2.1.2.2.2.2
      let K1 := pc.2.2.1.1
      let K2 := pc.2.2.1.2.2.2.2
      let s := z.2.2
      let x := s.1.1.1
      let drv := s.1.1.2
      let n := x.1.1.1
      let m := x.1.1.2.1
      let J := x.1.1.2.2.1
      let K := x.1.1.2.2.2
      let U := x.1.2.1
      let p := x.1.2.2.2.1
      let hi := x.2.1.1.1
      let deg := x.2.1.1.2.1
      let k := x.2.1.1.2.2.1
      let sMax := x.2.1.1.2.2.2
      let Q := x.2.1.2.1
      let blkLen := x.2.1.2.2.1
      let gateLen := x.2.1.2.2.2
      let baseLen := x.2.2.1
      let xsLen := x.2.2.2
      let sR := drv.2.2.2.1
      let ell := s.1.2.1.1
      let steps := s.1.2.1.2.2.1
      let tps := s.1.2.1.2.2.2
      let cQ := s.1.2.2.1.1
      let cP := s.1.2.2.1.2.1
      let cU := s.1.2.2.1.2.2.1
      let cK := s.1.2.2.1.2.2.2
      let cM := s.1.2.2.2.1
      let cInt := s.1.2.2.2.2.1
      let cSubU := s.1.2.2.2.2.2
      let W_ext := s.2.1.1
      let sqrtS := s.2.1.2.1
      let smallPow1 := s.2.2.1
      let smallPow2 := s.2.2.2
      let W_0 := if 2 * cU + 1 ≤ W_ext then W_ext else 2 * cU + 1
      let kappaBits := 16 + 5 * cQ + 2 * cP
      let b_eval := if kappaBits + 6 ≤ cK + 1 then cK + 1 else kappaBits + 6
      let wLoad := 120 * ell + 1 + cM + 4 * cU + cInt + cSubU + 4
      let W_eval := if W_0 ≤ wLoad then wLoad else W_0
      let unit := (d_cut + 1) *
        (C_w * (d_cut + 1) * (ell + kappaBits + W_0 + 1) + ell + kappaBits + W_0 + 1)
      let reps := a_hier * ell + 15 * ell + 2
      let fuel := (8 * ell + 12 * ell + 1) * (169 * ell + 1) + 169 * ell + 1
      let eFl := A_setup * (d_cut + 1) * ell
      let smallSum := ell + unit + kappaBits + W_0 + 1
      let tBase := sMax + k + cP + 1
      let T_q1 := A_clip * tBase * (2 * C1 * smallSum + cQ + 1)
      let T_q2 := A_clip * tBase * (2 * C2 * smallSum + cQ + 1)
      let T_eval := A_clip * tBase * (b_eval + W_eval + cQ + 1)
      let tapeSlice :=
        C1 * (reps + 1) * (n + m * k + K + 1) * (p * deg) * (sqrtS + 1) * smallPow1 + 1
      let totalTape := (steps + 2) * tapeSlice
      let big1 := baseLen + totalTape + hierBudget + quality + overlap + fuel + reps +
        tps + sR + Q + 8 * hi * tps + 2 * U * tps + 1000
      let big2 := baseLen + xsLen + totalTape + hierBudget + quality + overlap + fuel + reps +
        tps + sR + Q + m + n + 8 * hi * tps + 2 * U * tps + 1000
      let csOps := (C_sc + C_sm) * (blkLen + gateLen + 1)
      let k2 := k * k
      let B_R1 :=
        C1 * (reps + 1) *
          (csOps + (n + m * k2 * (k2 + T_q1) + K * (1 + T_q1) + 1) *
            (p * deg) * (sqrtS + 1) + 1) * smallPow1 +
        C1 * fuel * (tapeSlice + 1) + 1
      let B_R2 :=
        C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 + 1
      let cost1 :=
        (steps + 2) * (B_R1 + B_R2 + 6 * C_sc * (blkLen + gateLen + 1) + 2 * tapeSlice +
          20 * n + 35 * m + 25 * J + K * (T_eval + 10 * b_eval + 70) + 600) +
        6 * (n + m + J + K + 1) + 200
      let T1 := K1 * (cost1 + baseLen + 23 + xsLen + 20) + 50
      let cost2 :=
        2 * C2 * (n + m + J + K * (1 + T_q2) + m + n + 1) * smallPow2 +
        2 * (10 * m + 22 * J + K * (T_eval + 10 * b_eval + 70) + 120) +
        2 * C_sc * (blkLen + gateLen + 1) +
        6 * (n + m + J + K + 1) + 200
      let T2 := K2 * (cost2 + baseLen + 26 + 4 * m + 4 * n + 20) + 50
      let capAB := 8 * hi * tps
      let capOut := powNatSq256 (sR + 2)
      (pc,
       ((((ell, unit, kappaBits, W_0),
          (reps, fuel, hierBudget, r_g),
          (quality, overlap, b_eval, W_eval),
          (steps, tps, tapeSlice, capAB)),
         (hierWidth, eFl, totalTape),
         (T1, T2, capOut),
         (big1, big2, 0)) : FinMid)))
  let r0 : VerifiedRegion (fun s : (S0 × Logs1) × Logs2 => (paramTuple P, stepFinishPre P s)) :=
    ((rInit.thenDo actH).thenDo actM).congr (fun _ => rfl)
  let r1 := r0.thenDo (withClog (fun p : PConst × FinMid => p.2.2.2.2.1)
    (verified_action(fun p : PConst × FinMid => (p.2.2.2.2.1, p))))
  let r2 := r1.thenDo (withClog (fun z : ℕ × (PConst × FinMid) => z.2.2.2.2.2.2.1)
    (verified_action(fun z : ℕ × (PConst × FinMid) => (z.2.2.2.2.2.2.1, z))))
  (r2.thenDo (verified_action(fun z : ℕ × ℕ × (PConst × FinMid) =>
    let cBig2 := z.1
    let cBig1 := z.2.1
    let pc := z.2.2.1
    let cC1 := pc.2.2.1.2.1
    let cC1ex := pc.2.2.1.2.2.1
    let d1_ex := pc.2.2.1.2.2.2.1
    let cC2ex := pc.2.2.2.1
    let d2_ex := pc.2.2.2.2.1
    let e1 := pc.2.2.2.2.2.1
    let m := z.2.2.2
    let ell := m.1.1.1
    let unit := m.1.1.2.1
    let kappaBits := m.1.1.2.2.1
    let b_eval := m.1.2.2.1.2.2.1
    let hierWidth := m.2.1.1
    let eFl := m.2.1.2.1
    let totalTape := m.2.1.2.2
    let T1 := m.2.2.1.1
    let T2 := m.2.2.1.2.1
    let capOut := m.2.2.1.2.2
    let eM := (e1 + 1) * (cC1 + ell + unit + kappaBits + hierWidth +
      eFl + b_eval + 4 * cBig1 + 40) + 10
    let L1 := (d1_ex + 1) * (cC1ex + eM + ell + unit + kappaBits + hierWidth +
      eFl + b_eval + 4 * cBig2 + 40) + 20
    let L2_raw := (d2_ex + 1) * (cC2ex + L1 + eM + ell + unit + kappaBits +
      hierWidth + eFl + b_eval + 4 * cBig2 + 40) + 20
    let L2 := if L1 ≤ L2_raw then L2_raw else L1
    (m.1, (ell, unit, kappaBits, eM, hierWidth, eFl, b_eval),
     ((L1, T1), (L2, T2), (capOut, totalTape)))))).congr (fun _ => rfl)

/-- Compiled Stage 0 schedule region. -/
noncomputable def highScheduleRegion (P : ScheduleParams) :
    VerifiedRegion (highScheduleFn P) :=
  ((stepLogs1Region.thenDo (stepLogs2Region P)).thenDo (stepFinishRegion P)).congr (fun _ => rfl)

/-- Cost bound of `highScheduleRegion`: purely logarithmic in the input arguments (`O(log R)`). -/
theorem highScheduleRegion_cost_le (P : ScheduleParams) (x : SchedIn) :
    let s1 := stepLogs1Fn x
    let s2 := stepLogs2Fn P s1
    let fm := stepFinishPre P s2
    (highScheduleRegion P).plan.cost x ≤
      2 * (s1.1.2.2.2.2.1.log2 + (32 * x.2.1.1.1 * x.1.2.2.2.1 + 1).log2 +
        (x.2.1.2.1 + 1).log2 + (x.1.2.2.2.1 + 1).log2 + (x.1.2.1 + 1).log2 +
        (64 * x.1.1.2.2.2 + 1).log2 + (x.1.1.2.1 + 1).log2 + (s1.1.2.2.2.2.2 + 1).log2 +
        (s1.1.2.2.1 + 1).log2 +
        ((if 8 * x.2.1.1.1 ≤ 2 * x.1.2.1 then 2 * x.1.2.1 else 8 * x.2.1.1.1) * s1.2.1.2.2.2 +
          x.1.2.2.2.1 * x.1.2.2.2.1 + 2).log2 +
        (2 * x.1.2.1 / x.1.2.2.1 + 1).log2 +
        (auxIterRatioP (powNatSq35 s1.2.1.2.1) (35 * s1.2.1.1 + 2)
          (gameExponent (P.a_hier + 1))).log2 +
        fm.2.2.2.1.log2 + fm.2.2.2.2.1.log2 +
        (2 * s1.1.2.2.2.2.1).log2 + (128 * x.2.1.1.1 * x.1.2.2.2.1 + 4).log2 +
        (4 * (2 * x.1.2.1 / x.1.2.2.1 + 1) + 2).log2) +
      P.e1 + P.e2 + 350 := by
  intro s1 s2 fm
  simp only [highScheduleRegion, stepLogs1Region, stepLogs2Region, stepFinishRegion,
    withClog, withDyadic, withFixedPow, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, attachParamsRegion_cost]
  have hcl : ∀ v : ℕ, ceilLogRegion.plan.cost v = 2 * v.log2 + 6 := fun _ => rfl
  have hdy : ∀ p : ℕ × ℕ, cappedDyadicRegion.plan.cost p = 2 * (p.2.log2 + 1) + 3 := fun _ => rfl
  have hfp : ∀ d v : ℕ, (VerifiedRegion.fixedPower d).plan.cost v = d + 2 := fun d v => by
    change (VerifiedRegion.fixedPowerKeep d).plan.cost v + 1 = d + 2
    rw [VerifiedRegion.fixedPowerKeep_cost]
  simp only [hcl, hdy, hfp]
  dsimp only [s1, s2, fm, stepLogs1Fn, stepLogs2Fn, stepFinishPre, paramTuple,
    Engine.Library.cappedPower]
  simp only [Nat.min_def]
  by_cases h1 : 8 * x.2.1.1.1 ≤ 2 * x.1.2.1 <;>
    by_cases h2 : 128 * x.2.1.1.1 * x.1.2.2.2.1 + 4 ≤
      2 ^ (Nat.clog 2 (32 * x.2.1.1.1 * x.1.2.2.2.1 + 1) + 1) <;>
    simp only [h1, h2, ↓reduceIte] <;>
    omega

/-! ## 4. Mathematical soundness of `highScheduleFn` on any valid `HighInput` (`m ≥ 1`) -/

/-- Reconstruct the wide `WideSeeds` mathematically from `SchedOut` (with exact powers of 2
written into the wide bank by `seedStage1BankRegion` / `seedStage2BankRegion`). -/
def schedWideSeeds (out : SchedOut) : WideSeeds :=
  let sm := out.1
  let ex := out.2.1
  ((sm.1.1, sm.1.2.1, sm.1.2.2.1, sm.1.2.2.2),
   (2 ^ ex.1, 2 ^ ex.2.1, 2 ^ ex.2.2.1),
   (sm.2.1.1, sm.2.1.2.1, 2 ^ ex.2.2.2.1),
   (sm.2.1.2.2.1, 2 ^ ex.2.2.2.2.1, sm.2.1.2.2.2),
   (2 ^ ex.2.2.2.2.2.1, sm.2.2.1.1, sm.2.2.1.2.1))

/-- Reconstruct the 22-word small seed prefix for Stage 1 (with `0` in the 7 power slots). -/
def schedSeedWords1 (out : SchedOut) : List ℕ :=
  let sm := out.1
  ([sm.1.1, sm.1.2.1, sm.1.2.2.1, sm.1.2.2.2, 0, 0, 0, sm.2.1.1, sm.2.1.2.1, 0,
    sm.2.1.2.2.1, 0, sm.2.1.2.2.2, 0, sm.2.2.1.1, sm.2.2.1.2.1,
    sm.2.2.1.2.2.1, 0, sm.2.2.1.2.2.2, sm.2.2.2.1, sm.2.2.2.2.1, sm.2.2.2.2.2.1])

/-- Reconstruct the 22-word small seed prefix for Stage 2 (with `0` in the 7 power slots). -/
def schedSeedWords2 (out : SchedOut) (a_num b_num : ℕ) : List ℕ :=
  let sm := out.1
  ([sm.1.1, sm.1.2.1, sm.1.2.2.1, sm.1.2.2.2, 0, 0, 0, sm.2.1.1, sm.2.1.2.1, 0,
    sm.2.1.2.2.1, 0, sm.2.1.2.2.2, 0, sm.2.2.1.1, sm.2.2.1.2.1,
    sm.2.2.1.2.2.1, 0, sm.2.2.1.2.2.2, sm.2.2.2.2.1, a_num, b_num])

/-- Compiled `O(1)` builder for `schedSeedWords1` (allocates 22 zeros, fills 15 non-power slots). -/
noncomputable def buildSeedWords1Region :
    VerifiedRegion (fun out : SchedOut => schedSeedWords1 out) :=
  let alloc : VerifiedRegion (fun out : SchedOut => (List.replicate 22 (0 : ℕ), out)) :=
    ((verified_action(fun out : SchedOut => ((0 : ℕ), out))).thenDo
      ((BlockFlow.MaxFlow.Public.Write.zerosRegion 22).first SchedOut)).congr (fun _ => rfl)
  (alloc.thenDo (verified_action(fun z : List ℕ × SchedOut =>
    let xs := z.1
    let sm := z.2.1
    (((((((((((((((xs.set 0 sm.1.1).set 1 sm.1.2.1).set 2 sm.1.2.2.1).set 3 sm.1.2.2.2).set
      7 sm.2.1.1).set 8 sm.2.1.2.1).set 10 sm.2.1.2.2.1).set 12 sm.2.1.2.2.2).set
      14 sm.2.2.1.1).set 15 sm.2.2.1.2.1).set 16 sm.2.2.1.2.2.1).set 18 sm.2.2.1.2.2.2).set
      19 sm.2.2.2.1).set 20 sm.2.2.2.2.1).set 21 sm.2.2.2.2.2.1)))).congr (fun out => by
    simp only [schedSeedWords1, List.replicate_succ, List.replicate_zero,
      List.set_cons_zero, List.set_cons_succ])

theorem buildSeedWords1Region_cost (out : SchedOut) :
    buildSeedWords1Region.plan.cost out = 26 := by
  simp only [buildSeedWords1Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost,
    BlockFlow.MaxFlow.Public.Write.zeros_cost]

/-- Compiled `O(1)` builder for `schedSeedWords2`. -/
noncomputable def buildSeedWords2Region :
    VerifiedRegion (fun p : SchedOut × (ℕ × ℕ) => schedSeedWords2 p.1 p.2.1 p.2.2) :=
  let alloc : VerifiedRegion (fun p : SchedOut × (ℕ × ℕ) => (List.replicate 22 (0 : ℕ), p)) :=
    ((verified_action(fun p : SchedOut × (ℕ × ℕ) => ((0 : ℕ), p))).thenDo
      ((BlockFlow.MaxFlow.Public.Write.zerosRegion 22).first (SchedOut × (ℕ × ℕ)))).congr
      (fun _ => rfl)
  (alloc.thenDo (verified_action(fun z : List ℕ × (SchedOut × (ℕ × ℕ)) =>
    let xs := z.1
    let sm := z.2.1.1
    (((((((((((((((xs.set 0 sm.1.1).set 1 sm.1.2.1).set 2 sm.1.2.2.1).set 3 sm.1.2.2.2).set
      7 sm.2.1.1).set 8 sm.2.1.2.1).set 10 sm.2.1.2.2.1).set 12 sm.2.1.2.2.2).set
      14 sm.2.2.1.1).set 15 sm.2.2.1.2.1).set 16 sm.2.2.1.2.2.1).set 18 sm.2.2.1.2.2.2).set
      19 sm.2.2.2.2.1).set 20 z.2.2.1).set 21 z.2.2.2)))).congr (fun p => by
    simp only [schedSeedWords2, List.replicate_succ, List.replicate_zero,
      List.set_cons_zero, List.set_cons_succ])

theorem buildSeedWords2Region_cost (p : SchedOut × (ℕ × ℕ)) :
    buildSeedWords2Region.plan.cost p = 26 := by
  simp only [buildSeedWords2Region, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost,
    BlockFlow.MaxFlow.Public.Write.zeros_cost]

/-! ## 5. Arithmetic lemmas for `scaleBits`, `inputMetric`, and `highSchedule_valid` -/

theorem scaleBits_natCast (N : ℕ) :
    BlockFlow.Gen.scaleBits (N : ℝ) = Nat.clog 2 N := by
  unfold BlockFlow.Gen.scaleBits
  rw [Nat.ceil_natCast]

theorem two_pow_clog_le_two_mul (N : ℕ) (hN : 1 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  rcases Nat.eq_or_lt_of_le hN with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 N := by
      have h1 : Nat.clog 2 2 ≤ Nat.clog 2 N := Nat.clog_mono_right 2 hgt
      have h2 : Nat.clog 2 2 = 1 := by decide
      omega
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by decide : 1 < 2) hgt
    have hpow : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [show Nat.clog 2 N = (Nat.clog 2 N - 1) + 1 by omega, pow_succ, mul_comm]
    calc 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := hpow
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 hlt.le

theorem sqrt_le_two_pow_half_clog (N : ℕ) :
    Nat.sqrt N ≤ 2 ^ ((Nat.clog 2 N + 1) / 2) := by
  set m := 2 ^ ((Nat.clog 2 N + 1) / 2)
  have hsq : N ≤ m * m := by
    calc N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by decide : 1 < 2) N
      _ ≤ 2 ^ (2 * ((Nat.clog 2 N + 1) / 2)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ = m * m := by dsimp only [m]; rw [two_mul, pow_add]
  calc Nat.sqrt N ≤ Nat.sqrt (m * m) := Nat.sqrt_le_sqrt hsq
    _ = m := Nat.sqrt_eq m

theorem two_pow_half_clog_le (N : ℕ) (hN : 1 ≤ N) :
    2 ^ ((Nat.clog 2 N + 1) / 2) ≤ 4 * N + 2 := by
  have h1 : (Nat.clog 2 N + 1) / 2 ≤ Nat.clog 2 N + 1 := by omega
  calc 2 ^ ((Nat.clog 2 N + 1) / 2) ≤ 2 ^ (Nat.clog 2 N + 1) :=
        Nat.pow_le_pow_right (by decide) h1
    _ = 2 * 2 ^ Nat.clog 2 N := by rw [pow_succ, mul_comm]
    _ ≤ 2 * (2 * N) := Nat.mul_le_mul_left 2 (two_pow_clog_le_two_mul N hN)
    _ ≤ 4 * N + 2 := by omega

theorem two_pow_half_clog_le_sqrt (N : ℕ) (hN : 1 ≤ N) :
    2 ^ ((Nat.clog 2 N + 1) / 2) ≤ 2 * (Nat.sqrt N + 1) := by
  have hle : 2 ^ ((Nat.clog 2 N + 1) / 2) ≤ 2 * 2 ^ ((Nat.clog 2 N - 1) / 2) := by
    rw [show 2 * 2 ^ ((Nat.clog 2 N - 1) / 2) = 2 ^ ((Nat.clog 2 N - 1) / 2 + 1) by
      rw [pow_succ, mul_comm]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine hle.trans ?_
  apply Nat.mul_le_mul_left 2
  rcases Nat.eq_or_lt_of_le hN with rfl | hgt
  · simp
  · have hlt : 2 ^ (Nat.clog 2 N - 1) < N := by
      simpa [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self (b := 2) (by decide : 1 < 2) hgt
    have hsq : 2 ^ ((Nat.clog 2 N - 1) / 2) * 2 ^ ((Nat.clog 2 N - 1) / 2) ≤ N := by
      rw [← pow_add, ← two_mul]
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hlt.le
    exact (Nat.le_sqrt.mpr hsq).trans (Nat.le_succ _)

theorem pow_two_clog_mul_le {a b : ℕ} :
    a * b ≤ 2 ^ (Nat.clog 2 (a + 1) + Nat.clog 2 (b + 1)) := by
  rw [pow_add]
  exact Nat.mul_le_mul
    ((Nat.le_succ a).trans (Nat.le_pow_clog (by decide) (a + 1)))
    ((Nat.le_succ b).trans (Nat.le_pow_clog (by decide) (b + 1)))

theorem foldr_max_init_le {xs : List ℕ} {init M : ℕ} (hi : init ≤ M) (h : ∀ v ∈ xs, v ≤ M) :
    xs.foldr max init ≤ M := by
  induction xs with
  | nil => exact hi
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem inputMetric_le_of_bound {α : Type} [Formalgo.Code α ℕ] (x : α) {M : ℕ}
    (hM : ∀ v ∈ Code.encode (Value := ℕ) x, v ≤ M) :
    inputMetric x ≤ (Code.encode (Value := ℕ) x).length + M := by
  unfold inputMetric
  exact foldr_max_init_le (Nat.le_add_right _ _) (fun v hv => (hM v hv).trans (Nat.le_add_left _ _))

private theorem highRatRows_words_le (U : ℕ) (hU : 0 < U) {J K : ℕ} (block : Fin J → Fin K)
    {n : ℕ} (dag : DAG J n) (hgc : GridConstants U dag) :
    ∀ g ∈ highRatRows U block dag,
      g.1 ≤ 5 ∧ g.2.1 ≤ max n J ∧ g.2.2.1 ≤ n ∧
      g.2.2.2.1.1 ≤ U ^ 2 ∧ g.2.2.2.1.2 = 0 ∧ g.2.2.2.2 ≤ max U 1 := by
  induction dag with
  | empty => intro g hg; simp [highRatRows] at hg
  | @snoc n' d gate ih =>
    intro g hg
    simp only [highRatRows, List.mem_append, List.mem_singleton] at hg
    rcases hg with hd | rfl
    · have h := ih hgc.1 g hd
      refine ⟨h.1, h.2.1.trans (max_le_max_right J (Nat.le_succ _)),
        h.2.2.1.trans (Nat.le_succ _), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    · cases gate with
      | input j =>
        have hr : ascRankVal block j < J := by
          have h1 : ascRankVal block j < (members block (block j)).card := by
            exact (ascRank block (block j) j rfl).isLt
          have h2 : (members block (block j)).card ≤ Fintype.card (Fin J) := Finset.card_le_univ _
          simp only [Fintype.card_fin] at h2; omega
        refine ⟨by simp [highRatRow], (le_of_lt hr).trans (le_max_right _ _), Nat.zero_le _,
          Nat.zero_le _, rfl, le_max_right _ _⟩
      | constant a ha =>
        obtain ⟨num, hnum, rfl⟩ := hgc.2
        have hU' : (U : ℝ) ≠ 0 := by positivity
        have hfl : ⌊((num : ℝ) / U) * U⌋₊ = num := by
          rw [div_mul_cancel₀ _ hU', Nat.floor_natCast]
        refine ⟨by simp [highRatRow], Nat.zero_le _, Nat.zero_le _,
          by simpa [highRatRow, hfl] using hnum, rfl, le_max_left _ _⟩
      | add i j =>
        refine ⟨by simp [highRatRow], (le_of_lt i.isLt).trans ((Nat.le_succ _).trans (le_max_left _ _)),
          (le_of_lt j.isLt).trans (Nat.le_succ _), Nat.zero_le _, rfl, le_max_right _ _⟩
      | mul i j =>
        refine ⟨by simp [highRatRow], (le_of_lt i.isLt).trans ((Nat.le_succ _).trans (le_max_left _ _)),
          (le_of_lt j.isLt).trans (Nat.le_succ _), Nat.zero_le _, rfl, le_max_right _ _⟩
      | div i j =>
        refine ⟨by simp [highRatRow], (le_of_lt i.isLt).trans ((Nat.le_succ _).trans (le_max_left _ _)),
          (le_of_lt j.isLt).trans (Nat.le_succ _), Nat.zero_le _, rfl, le_max_right _ _⟩

private theorem ofHighData_scaleMult (d : HighData) :
    (ParsedHigh.ofHighData d).scaleMult = highScaleMult d := by
  unfold ParsedHigh.scaleMult highScaleMult
  simp only [ParsedHigh.ofHighData, ParsedHigh.K, ParsedHigh.p, ParsedHigh.U]
  ring

private theorem ofHighData_subU (d : HighData) :
    (ParsedHigh.ofHighData d).subU = highSubU d := by
  unfold ParsedHigh.subU ParsedHigh.subMult highSubU
  rw [ofHighData_scaleMult]
  rfl

private theorem code_encode_parsedEdge (e : ParsedEdge) :
    Code.encode (Value := ℕ) e =
      [e.1.1, e.1.2, e.2.1.1.1, e.2.1.1.2, e.2.1.2.1.1, e.2.1.2.1.2,
       e.2.1.2.2.1, e.2.1.2.2.2, e.2.2.1, e.2.2.2] := by
  rcases e with ⟨⟨a, b⟩, ⟨⟨l1, l2⟩, ⟨u1, u2⟩, ⟨s1, s2⟩⟩, ⟨g, c⟩⟩
  rfl

private theorem code_encode_parts (p : FixedGrid.Parts) :
    Code.encode (Value := ℕ) p = [p.1, p.2] := by
  rcases p with ⟨a, b⟩; rfl

private theorem code_encode_blockEntry (b : ℕ × ℕ × ℕ) :
    Code.encode (Value := ℕ) b = [b.1, b.2.1, b.2.2] := by
  rcases b with ⟨a, c, d⟩; rfl

private theorem code_encode_ratRow (g : Applications.Circuit.Precision.Rational.RatRow) :
    Code.encode (Value := ℕ) g = [g.1, g.2.1, g.2.2.1, g.2.2.2.1.1, g.2.2.2.1.2, g.2.2.2.2] := by
  rcases g with ⟨o, a, b, ⟨⟨n1, n2⟩, d⟩⟩; rfl

private theorem code_encode_basePair_eq (x : BasePair) :
    Code.encode (Value := ℕ) x =
      [x.1.1.1.1, x.1.1.1.2.1, x.1.1.1.2.2.1, x.1.1.1.2.2.2,
       x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2,
       x.1.2.1.1, x.1.2.1.2.1, x.1.2.1.2.2,
       x.1.2.2.1.1, x.1.2.2.1.2.1, x.1.2.2.1.2.2] ++
      (x.1.2.2.2.1.length :: x.1.2.2.2.1.flatMap (Code.encode (Value := ℕ))) ++
      (x.1.2.2.2.2.1.length :: x.1.2.2.2.2.1.flatMap (Code.encode (Value := ℕ))) ++
      (x.1.2.2.2.2.2.length :: x.1.2.2.2.2.2) ++
      [x.2.1] ++
      (x.2.2.1.length :: x.2.2.1.flatMap (Code.encode (Value := ℕ))) ++
      (x.2.2.2.length :: x.2.2.2.flatMap (Code.encode (Value := ℕ))) := by
  rcases x with ⟨⟨⟨⟨n, m, J, K⟩, ⟨U, eps, del⟩⟩, ⟨p, lo, hi⟩, ⟨sMax, deg, ar⟩, es, ds, bs⟩,
    ⟨Q, bRows, gRows⟩⟩
  change ((([n] ++ ([m] ++ ([J] ++ [K]))) ++ ([U] ++ ([eps] ++ [del]))) ++
      (([p] ++ ([lo] ++ [hi])) ++ (([sMax] ++ ([deg] ++ [ar])) ++
      ((es.length :: es.flatMap (Code.encode (Value := ℕ))) ++
      ((ds.length :: ds.flatMap (Code.encode (Value := ℕ))) ++
      (bs.length :: bs.flatMap (fun v : ℕ => [v]))))))) ++
    ([Q] ++ ((bRows.length :: bRows.flatMap (Code.encode (Value := ℕ))) ++
      (gRows.length :: gRows.flatMap (Code.encode (Value := ℕ))))) = _
  have hbs : bs.flatMap (fun v : ℕ => [v]) = bs := by simp
  rw [hbs]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem foldl_add_le_mul {α : Type} (l : List α) (f : α → ℕ) (M init : ℕ)
    (hf : ∀ a ∈ l, f a ≤ M) :
    l.foldl (fun acc a => acc + f a) init ≤ init + l.length * M := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hx : f x ≤ M := hf x List.mem_cons_self
    have hrest := ih (init + f x) (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    calc xs.foldl (fun acc a => acc + f a) (init + f x)
        ≤ init + f x + xs.length * M := hrest
      _ ≤ init + (xs.length + 1) * M := by rw [Nat.add_mul, Nat.one_mul]; omega

private theorem circuitOffset_le (d : CircData) (i : ℕ) :
    circuitOffset d i ≤ d.K * d.size := by
  unfold circuitOffset
  have h1 := foldl_add_le_mul ((List.finRange d.K).take i) (fun B => (d.cost B).circuit.size)
    d.size 0 (fun B _ => Finset.le_sup (f := fun B' => (d.cost B').circuit.size) (Finset.mem_univ B))
  have hlen : ((List.finRange d.K).take i).length ≤ d.K := by
    simp [List.length_take]
  calc ((List.finRange d.K).take i).foldl (fun acc B => acc + (d.cost B).circuit.size) 0
      ≤ 0 + ((List.finRange d.K).take i).length * d.size := h1
    _ ≤ d.K * d.size := by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ hlen

/-- Every word in `Code.encode (ParsedHigh.ofHighData x.1, highCircuitStore x.1.toCircData)` is
bounded by `(h.subR + bs.1 + 2) ^ 2`. -/
theorem basePair_words_le (x : HighInput) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    ∀ v ∈ Code.encode (Value := ℕ) (h, bs),
      v ≤ (h.subR + bs.1 + 2) ^ 2 := by
  intro h bs v hv
  have hU1 : 1 ≤ x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hsubR_eq : h.subR = 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size := by
    change 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU + 2 * x.1.p * x.1.degree +
      2 * x.1.size = _
    rw [ofHighData_subU]
  have hU_le : x.1.U ≤ highSubU x.1 := by
    unfold highSubU; have := highScaleMult_pos x.1; nlinarith
  have hsz_le : x.1.size ≤ bs.1 := by
    change x.1.size ≤ max 1 (max x.1.size x.1.degree)
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hJ_le : x.1.J ≤ x.1.m := by
    have hcard : Fintype.card (Fin x.1.J) ≤ Fintype.card (Fin x.1.m) :=
      Fintype.card_le_of_surjective x.1.group x.2.shape.onto
    simpa using hcard
  have hk_le : blockArity x.1.block ≤ max 1 x.1.J := by
    unfold blockArity
    refine max_le (le_max_left 1 _) ?_
    refine (Finset.sup_le fun B _ => ?_).trans (le_max_right 1 _)
    have h1 : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
    simpa using h1
  have hlo_le : x.1.lo ≤ x.1.U ^ 2 := by
    have := (scaleBounds_of_high x).order
    have hlo_hi : x.1.lo ≤ x.1.hi := by
      have hUpos : (0 : ℝ) < x.1.U := x.2.shape.net.U_pos
      have : (x.1.lo : ℝ) / x.1.U ≤ (x.1.hi : ℝ) / x.1.U := this
      rw [div_le_div_iff_of_pos_right hUpos] at this
      exact_mod_cast this
    exact hlo_hi.trans x.2.hi_le
  have hM : x.1.U ^ 2 ≤ (h.subR + bs.1 + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hM1 : h.subR + bs.1 + 2 ≤ (h.subR + bs.1 + 2) ^ 2 := by nlinarith
  have hMdeg : x.1.degree ≤ h.subR := by
    have hp1 : 1 ≤ x.1.p := x.2.exponent
    have : x.1.degree ≤ 2 * x.1.p * x.1.degree := by nlinarith
    omega
  have hp_le : x.1.p ≤ h.subR := by
    have hd1 : 1 ≤ x.1.degree := le_max_left _ _
    have : x.1.p ≤ 2 * x.1.p * x.1.degree := by nlinarith
    omega
  rw [code_encode_basePair_eq] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hv
  rcases hv with ((((((hv0 | hv1) | hv2) | hv3) | hv4) | hv5) | hv6)
  · rcases hv0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show x.1.n ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show x.1.m ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show x.1.J ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show x.1.K ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show x.1.U ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show x.1.eps ≤ h.subR + bs.1 + 2 by have := x.2.shape.net.eps_le; omega).trans hM1
    · exact (show x.1.delta ≤ h.subR + bs.1 + 2 by have := x.2.shape.net.delta_le; omega).trans hM1
    · exact (show x.1.p ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact hlo_le.trans hM
    · exact x.2.hi_le.trans hM
    · exact (show x.1.size ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show x.1.degree ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · exact (show blockArity x.1.block ≤ h.subR + bs.1 + 2 by omega).trans hM1
  · rcases hv1 with rfl | ⟨e, he, hve⟩
    · simp only [h, ParsedHigh.ofHighData, List.length_ofFn]
      exact (show x.1.m ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · rw [code_encode_parsedEdge] at hve
      simp only [h, ParsedHigh.ofHighData, List.mem_ofFn] at he
      obtain ⟨idx, rfl⟩ := he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
      have hl : (x.1.lower idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.lower_small idx
      have hu : (x.1.upper idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.upper_small idx
      have hs : (x.1.start idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.start_small idx
      have hc : x.1.coeff idx ≤ x.1.U ^ 2 := x.2.shape.coeff_le idx
      rcases hve with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (show (x.1.tail idx).val ≤ h.subR + bs.1 + 2 by have := (x.1.tail idx).isLt; omega).trans hM1
      · exact (show (x.1.head idx).val ≤ h.subR + bs.1 + 2 by have := (x.1.head idx).isLt; omega).trans hM1
      · exact (show (x.1.lower idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (-x.1.lower idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (x.1.upper idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (-x.1.upper idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (x.1.start idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (-x.1.start idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (x.1.group idx).val ≤ h.subR + bs.1 + 2 by have := (x.1.group idx).isLt; omega).trans hM1
      · exact hc.trans hM
  · rcases hv2 with rfl | ⟨p, hp, hvp⟩
    · simp only [h, ParsedHigh.ofHighData, List.length_ofFn]
      exact (show x.1.n ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · rw [code_encode_parts] at hvp
      simp only [h, ParsedHigh.ofHighData, List.mem_ofFn] at hp
      obtain ⟨idx, rfl⟩ := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
      have hd : (x.1.demand idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.demand_small idx
      rcases hvp with rfl | rfl
      · exact (show (x.1.demand idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
      · exact (show (-x.1.demand idx).toNat ≤ x.1.U ^ 2 by omega).trans hM
  · rcases hv3 with rfl | hv3
    · simp only [h, ParsedHigh.ofHighData, List.length_ofFn]
      exact (show x.1.J ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · simp only [h, ParsedHigh.ofHighData, List.mem_ofFn] at hv3
      obtain ⟨idx, rfl⟩ := hv3
      exact (show (x.1.block idx).val ≤ h.subR + bs.1 + 2 by have := (x.1.block idx).isLt; omega).trans hM1
  · subst hv4
    exact (show bs.1 ≤ h.subR + bs.1 + 2 by omega).trans hM1
  · have hKsz_le : x.1.K * x.1.size ≤ (h.subR + bs.1 + 2) ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    rcases hv5 with rfl | ⟨b, hb, hvb⟩
    · rw [highCircuitStore_dir_length x.1.toCircData]
      exact (show x.1.K ≤ h.subR + bs.1 + 2 by omega).trans hM1
    · rw [code_encode_blockEntry] at hvb
      simp only [bs, highCircuitStore, List.mem_ofFn] at hb
      obtain ⟨B, rfl⟩ := hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
      have hszB : (x.1.cost B).circuit.size ≤ x.1.size :=
        Finset.le_sup (f := fun B' => (x.1.cost B').circuit.size) (Finset.mem_univ B)
      rcases hvb with rfl | rfl | rfl
      · exact (circuitOffset_le x.1.toCircData B.val).trans hKsz_le
      · exact (show (x.1.cost B).circuit.size ≤ h.subR + bs.1 + 2 by omega).trans hM1
      · have hout : (x.1.cost B).circuit.out.val < (x.1.cost B).circuit.size :=
          (x.1.cost B).circuit.out.isLt
        exact (show (x.1.cost B).circuit.out.val ≤ h.subR + bs.1 + 2 by omega).trans hM1
  · have hglen : bs.2.2.length ≤ x.1.K * x.1.size := highCircuitStore_rows_length x.1.toCircData
    have hg_le : bs.2.2.length ≤ (h.subR + bs.1 + 2) ^ 2 :=
      hglen.trans (by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
    rcases hv6 with rfl | ⟨g, hg, hvg⟩
    · exact hg_le
    · rw [code_encode_ratRow] at hvg
      simp only [bs, highCircuitStore, List.mem_flatMap, List.mem_finRange, true_and] at hg
      obtain ⟨B, hg⟩ := hg
      have hmem := highRatRows_words_le x.1.U (by omega) x.1.block (x.1.cost B).circuit.dag
        (x.2.shape.constants B) g hg
      have hsz : (x.1.cost B).circuit.size ≤ x.1.size :=
        Finset.le_sup (f := fun B' => (x.1.cost B').circuit.size) (Finset.mem_univ B)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvg
      rcases hvg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hmem.1.trans (by omega : 5 ≤ h.subR + bs.1 + 2)).trans hM1
      · exact (hmem.2.1.trans (max_le (by omega) (by omega) : _ ≤ h.subR + bs.1 + 2)).trans hM1
      · exact (hmem.2.2.1.trans (by omega : _ ≤ h.subR + bs.1 + 2)).trans hM1
      · exact hmem.2.2.2.1.trans hM
      · rw [hmem.2.2.2.2.1]; exact Nat.zero_le _
      · exact (hmem.2.2.2.2.2.trans (max_le (by omega) (by omega) : _ ≤ h.subR + bs.1 + 2)).trans hM1

/-- Every word in `Code.encode (ParsedHigh.ofHighData x.1).toSubCore` is bounded by
`(h.subR + (highCircuitStore x.1.toCircData).1 + 2) ^ 2`. -/
theorem subCore_words_le (x : HighInput) :
    let h := ParsedHigh.ofHighData x.1
    let Q := (highCircuitStore x.1.toCircData).1
    ∀ v ∈ Code.encode (Value := ℕ) h.toSubCore,
      v ≤ (h.subR + Q + 2) ^ 2 := by
  intro h Q v hv
  have hU1 : 1 ≤ x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hsubU_eq : h.subU = highSubU x.1 := ofHighData_subU x.1
  have hsm_eq : h.scaleMult = highScaleMult x.1 := ofHighData_scaleMult x.1
  have hsubR_eq : h.subR = 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size := by
    change 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU + 2 * x.1.p * x.1.degree +
      2 * x.1.size = _
    rw [hsubU_eq]
  have hM1 : h.subR + Q + 2 ≤ (h.subR + Q + 2) ^ 2 := by nlinarith
  have hU_le : x.1.U ≤ highSubU x.1 := by
    unfold highSubU; have := highScaleMult_pos x.1; nlinarith
  have hsz_le : x.1.size ≤ Q := by
    change x.1.size ≤ max 1 (max x.1.size x.1.degree)
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hJ_le : x.1.J ≤ x.1.m := by
    have hcard : Fintype.card (Fin x.1.J) ≤ Fintype.card (Fin x.1.m) :=
      Fintype.card_le_of_surjective x.1.group x.2.shape.onto
    simpa using hcard
  have hk_le : blockArity x.1.block ≤ max 1 x.1.J := by
    unfold blockArity
    refine max_le (le_max_left 1 _) ?_
    refine (Finset.sup_le fun B _ => ?_).trans (le_max_right 1 _)
    have h1 : (members x.1.block B).card ≤ Fintype.card (Fin x.1.J) := Finset.card_le_univ _
    simpa using h1
  have hp_le : x.1.p ≤ h.subR := by
    have hd1 : 1 ≤ x.1.degree := le_max_left _ _
    have : x.1.p ≤ 2 * x.1.p * x.1.degree := by nlinarith
    omega
  have hM : highSubU x.1 ^ 2 ≤ (h.subR + Q + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hcode : Code.encode (Value := ℕ) h.toSubCore =
      [h.n, h.m, h.J, h.K, h.subU, h.subEps, h.subDelta, h.subLnum, 1, h.subR, h.arity,
       h.baseWork] ++
      (h.toSubCore.edges.length :: h.toSubCore.edges.flatMap (Code.encode (Value := ℕ))) ++
      (h.toSubCore.demands.length :: h.toSubCore.demands.flatMap (Code.encode (Value := ℕ))) ++
      (h.toSubCore.blocks.length :: h.toSubCore.blocks) := by
    change (([h.n] ++ ([h.m] ++ ([h.J] ++ [h.K]))) ++ ([h.subU] ++ ([h.subEps] ++ [h.subDelta])) ++
      (([h.subLnum] ++ [1]) ++ ([h.subR] ++ ([h.arity] ++ [h.baseWork])))) ++
        ((h.toSubCore.edges.length :: h.toSubCore.edges.flatMap (Code.encode (Value := ℕ))) ++
         ((h.toSubCore.demands.length :: h.toSubCore.demands.flatMap (Code.encode (Value := ℕ))) ++
          (h.toSubCore.blocks.length :: h.toSubCore.blocks.flatMap (fun v : ℕ => [v])))) = _
    simp only [List.flatMap_singleton', List.append_assoc, List.cons_append, List.nil_append]
  rw [hcode] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hv
  have hsc_mul : h.subMult * x.1.U ^ 2 ≤ highSubU x.1 ^ 2 := by
    have h1 : h.subMult * x.1.U = highSubU x.1 := by
      change 64 * h.scaleMult * x.1.U = _; rw [hsm_eq]; rfl
    have h2 : h.subMult * x.1.U ^ 2 = highSubU x.1 * x.1.U := by
      rw [pow_two, ← mul_assoc, h1]
    rw [h2, pow_two]; exact Nat.mul_le_mul_left (highSubU x.1) hU_le
  have hclog : Nat.clog 2 (x.1.p + 1) ≤ x.1.p + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hpg : x.1.p ≤ 2 * x.1.p * x.1.degree := by
    have hd1 : 1 ≤ x.1.degree := le_max_left _ _
    nlinarith
  have heps : h.subEps ≤ highSubU x.1 := by
    change 32 * h.scaleMult * x.1.eps ≤ 64 * highScaleMult x.1 * x.1.U
    rw [hsm_eq]
    have h1 : 32 * highScaleMult x.1 ≤ 64 * highScaleMult x.1 := by omega
    exact Nat.mul_le_mul h1 x.2.shape.net.eps_le
  have hdel : h.subDelta ≤ highSubU x.1 := by
    change h.scaleMult * x.1.eps ≤ 64 * highScaleMult x.1 * x.1.U
    rw [hsm_eq]
    have h1 : highScaleMult x.1 ≤ 64 * highScaleMult x.1 := by omega
    exact Nat.mul_le_mul h1 x.2.shape.net.eps_le
  rcases hv with (((hv0 | hv1) | hv2) | hv3)
  · rcases hv0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (show x.1.n ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show x.1.m ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show x.1.J ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show x.1.K ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show h.subU ≤ h.subR + Q + 2 by rw [hsubU_eq]; omega).trans hM1
    · exact (show h.subEps ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show h.subDelta ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show 2 * x.1.p * x.1.degree ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show 1 ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show h.subR ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show blockArity x.1.block ≤ h.subR + Q + 2 by omega).trans hM1
    · exact (show x.1.size + blockArity x.1.block + Nat.clog 2 (x.1.p + 1) + 1 ≤ h.subR + Q + 2 by
        omega).trans hM1
  · rcases hv1 with rfl | ⟨e, he, hve⟩
    · have hl : h.toSubCore.edges.length = x.1.m := by
        simp [ParsedHigh.toSubCore, ParsedCore.edges, ParsedHigh.edges, h, ParsedHigh.ofHighData]
      rw [hl]; exact (show x.1.m ≤ h.subR + Q + 2 by omega).trans hM1
    · rw [code_encode_parsedEdge] at hve
      simp only [ParsedHigh.toSubCore, ParsedCore.edges, ParsedHigh.edges, List.mem_map,
        List.mem_range, h, ParsedHigh.ofHighData, List.length_ofFn] at he
      obtain ⟨i, hi, rfl⟩ := he
      let idx : Fin x.1.m := ⟨i, hi⟩
      have hget : (List.ofFn (fun e : Fin x.1.m =>
          (((x.1.tail e).val, (x.1.head e).val),
           ((((x.1.lower e).toNat, (-x.1.lower e).toNat),
             ((x.1.upper e).toNat, (-x.1.upper e).toNat),
             ((x.1.start e).toNat, (-x.1.start e).toNat)),
            ((x.1.group e).val, x.1.coeff e))))).getD i default =
          (((x.1.tail idx).val, (x.1.head idx).val),
           ((((x.1.lower idx).toNat, (-x.1.lower idx).toNat),
             ((x.1.upper idx).toNat, (-x.1.upper idx).toNat),
             ((x.1.start idx).toNat, (-x.1.start idx).toNat)),
            ((x.1.group idx).val, x.1.coeff idx))) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hi, idx]
      rw [hget] at hve
      simp only [ParsedHigh.scaleEdge, ParsedHigh.scaleParts, List.mem_cons,
        List.not_mem_nil, or_false] at hve
      have hl : (x.1.lower idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.lower_small idx
      have hu : (x.1.upper idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.upper_small idx
      have hs : (x.1.start idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.start_small idx
      have hc : x.1.coeff idx ≤ x.1.U ^ 2 := x.2.shape.coeff_le idx
      rcases hve with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (show (x.1.tail idx).val ≤ h.subR + Q + 2 by have := (x.1.tail idx).isLt; omega).trans hM1
      · exact (show (x.1.head idx).val ≤ h.subR + Q + 2 by have := (x.1.head idx).isLt; omega).trans hM1
      · exact ((Nat.mul_le_mul_left _ (by omega : (x.1.lower idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact ((Nat.mul_le_mul_left _ (by omega : (-x.1.lower idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact ((Nat.mul_le_mul_left _ (by omega : (x.1.upper idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact ((Nat.mul_le_mul_left _ (by omega : (-x.1.upper idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact ((Nat.mul_le_mul_left _ (by omega : (x.1.start idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact ((Nat.mul_le_mul_left _ (by omega : (-x.1.start idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact (show (x.1.group idx).val ≤ h.subR + Q + 2 by have := (x.1.group idx).isLt; omega).trans hM1
      · exact ((Nat.mul_le_mul_left _ hc).trans hsc_mul).trans hM
  · rcases hv2 with rfl | ⟨p, hp, hvp⟩
    · have hl : h.toSubCore.demands.length = x.1.n := by
        simp [ParsedHigh.toSubCore, ParsedCore.demands, ParsedHigh.demands, h, ParsedHigh.ofHighData]
      rw [hl]; exact (show x.1.n ≤ h.subR + Q + 2 by omega).trans hM1
    · rw [code_encode_parts] at hvp
      simp only [ParsedHigh.toSubCore, ParsedCore.demands, ParsedHigh.demands, List.mem_map,
        List.mem_range, h, ParsedHigh.ofHighData, List.length_ofFn] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      let idx : Fin x.1.n := ⟨i, hi⟩
      have hget : (List.ofFn (fun v : Fin x.1.n =>
          ((x.1.demand v).toNat, (-x.1.demand v).toNat))).getD i default =
          ((x.1.demand idx).toNat, (-x.1.demand idx).toNat) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hi, idx]
      rw [hget] at hvp
      simp only [ParsedHigh.scaleParts, List.mem_cons, List.not_mem_nil, or_false] at hvp
      have hd : (x.1.demand idx).natAbs ≤ x.1.U ^ 2 := x.2.shape.net.demand_small idx
      rcases hvp with rfl | rfl
      · exact ((Nat.mul_le_mul_left _ (by omega : (x.1.demand idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
      · exact ((Nat.mul_le_mul_left _ (by omega : (-x.1.demand idx).toNat ≤ x.1.U ^ 2)).trans hsc_mul).trans hM
  · rcases hv3 with rfl | hv3
    · have hl : h.toSubCore.blocks.length = x.1.J := by
        simp [ParsedHigh.toSubCore, ParsedCore.blocks, ParsedHigh.blocks, h, ParsedHigh.ofHighData]
      rw [hl]; exact (show x.1.J ≤ h.subR + Q + 2 by omega).trans hM1
    · simp only [ParsedHigh.toSubCore, ParsedCore.blocks, ParsedHigh.blocks, h,
        ParsedHigh.ofHighData, List.mem_ofFn] at hv3
      obtain ⟨idx, rfl⟩ := hv3
      exact (show (x.1.block idx).val ≤ h.subR + Q + 2 by have := (x.1.block idx).isLt; omega).trans hM1

private theorem encode_output_of_prices_nil (y : Output) (hp : y.2.2.2 = []) :
    Code.encode (Value := ℕ) y =
      [y.1, y.2.1, y.2.2.1.length] ++ y.2.2.1.flatMap (Code.encode (Value := ℕ)) ++ [0] := by
  rcases y with ⟨fl, den, fs, ps⟩
  dsimp only at hp; subst hp
  change [fl] ++ ([den] ++ ((fs.length :: fs.flatMap (Code.encode (Value := ℕ))) ++ [0])) = _
  simp only [List.cons_append, List.nil_append]

private theorem output_words_le_of_bounds (y : Output) (M U : ℕ)
    (h1 : y.1 ≤ M) (hden : y.2.1 ≤ M) (hlen : y.2.2.1.length ≤ M)
    (hp : y.2.2.2 = []) (hUden : U * y.2.1 ≤ M)
    (hcoords : ∀ q ∈ y.2.2.1, q.1 ≤ U * y.2.1 ∧ q.2 ≤ U * y.2.1) :
    ∀ v ∈ Code.encode (Value := ℕ) y, v ≤ M := by
  intro v hv
  rw [encode_output_of_prices_nil y hp] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hv
  rcases hv with (hv1 | ⟨q, hq, hvq⟩) | rfl
  · rcases hv1 with rfl | rfl | rfl
    · exact h1
    · exact hden
    · exact hlen
  · rw [code_encode_parts] at hvq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvq
    rcases hvq with rfl | rfl
    · exact (hcoords q hq).1.trans hUden
    · exact (hcoords q hq).2.trans hUden
  · exact Nat.zero_le _

/-- Every word in an accepting `highStage2Fn` output `y` is bounded by `powNatSq256 (h.subR + 2)`. -/
theorem stage2_accept_words_le (E : Evaluator ClipStore) (x : HighInput) (hm : 1 ≤ x.1.m)
    (a_hier A_setup C_w W_ext A_clip : ℕ) (w : WideSeeds)
    (b_eval W_eval tps a_num b_num : ℕ) (candA candB : List FixedGrid.Parts × List FixedGrid.Parts)
    (hWext_p : x.1.p ≤ 2 ^ W_ext)
    (hE : ∀ r_num r_den : ℕ, 0 < r_num → 0 < r_den → r_num ≤ 2 ^ W_ext → r_den ≤ 2 ^ W_ext →
      Implements E
        (clippedFamily (highCircuitBlocks x.1.toCircData x.2.shape) x.1.p ((r_num : ℝ) / r_den))
        (highCircuitStore x.1.toCircData, (x.1.p, r_num, r_den))
        (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
        (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext)
        (clipWork A_clip x.1.size (blockArity x.1.block)
          (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p)
        (clipExponent (highCircuitBlocks x.1.toCircData x.2.shape).Q x.1.p))
    (hw : SeedsValid a_hier A_setup C_w (ParsedHigh.ofHighData x.1).subR
      (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2)
      (max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext) w)
    (hWext_r : max (8 * x.1.hi) (2 * x.1.U) * tps ≤ 2 ^ W_ext)
    (hb1 : 1 ≤ b_eval)
    (hW0 : max (2 * Nat.clog 2 (x.1.U + 1) + 1) W_ext ≤ W_eval)
    (hW_load : 2 * (x.1.m + 1) * x.1.U ^ 2 *
      (interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ^ 2) ≤ 2 ^ W_eval)
    (hb_κ : 32 * (65536 * ((highCircuitBlocks x.1.toCircData x.2.shape).Q : ℝ) ^ 5 * (x.1.p : ℝ) ^ 2) ≤
      (Precision.scale b_eval : ℝ))
    (hb_K : 64 * x.1.K ≤ Precision.scale b_eval) :
    let h := ParsedHigh.ofHighData x.1
    let bs := highCircuitStore x.1.toCircData
    let y := highStage2Fn E (h, bs, (w, (b_eval, Precision.scale b_eval, W_eval), tps),
      (a_num, b_num), candA, candB)
    y.2.2.2 = [] ∧ y.2.2.1.length ≤ x.1.m ∧
    (∀ v ∈ Code.encode (Value := ℕ) y, v ≤ powNatSq256 (h.subR + 2)) := by
  intro h bs y
  have hsubR_eq : h.subR = 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * highSubU x.1 +
      2 * x.1.p * x.1.degree + 2 * x.1.size := by
    change 4 + 2 * x.1.n + 2 * x.1.m + 2 * x.1.K + 2 * h.subU + 2 * x.1.p * x.1.degree +
      2 * x.1.size = _
    rw [ofHighData_subU]
  have hsubR2 : 2 ≤ h.subR := by omega
  have hB_le : w.B ≤ 2 * h.subR := by
    rw [hw.B_eq, hw.ell_eq, scaleBits_natCast]
    exact two_pow_clog_le_two_mul h.subR (by omega)
  have hU1 : 1 ≤ x.1.U := le_trans x.2.shape.net.eps_pos x.2.shape.net.eps_le
  have hU_le : x.1.U ≤ h.subR := by
    have : x.1.U ≤ highSubU x.1 := by
      unfold highSubU; have := highScaleMult_pos x.1; nlinarith
    omega
  have hcap_ge : (h.subR + 2) ^ 256 = powNatSq256 (h.subR + 2) := (powNatSq256_eq _).symm
  rw [← hcap_ge]
  by_cases hy1 : y.1 = 1
  · have hsound := (highStage2_sound E x hm a_hier A_setup C_w W_ext A_clip w b_eval W_eval tps
      a_num b_num candA candB hWext_p hWext_r hE hw hb1 hW0 hW_load hb_κ hb_K).2 hy1
    have hshape : y.2.1 = interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U ∧
        y.2.2.1.length = x.1.m ∧ y.2.2.2 = [] ∧
        ∀ q ∈ y.2.2.1, q.1 ≤ x.1.U * y.2.1 ∧ q.2 ≤ x.1.U * y.2.1 := hsound
    clear hsound
    obtain ⟨hden_eq, hfl_len, hpr_nil, hcoords⟩ := hshape
    have hden_le : y.2.1 ≤ (h.subR + 2) ^ 190 := by
      rw [hden_eq]
      have h1 : interiorDenom x.1 ≤ 64 * h.subR * h.subR := by
        unfold interiorDenom; exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 (by omega)) hU_le
      have h2 : 64 * h.subR * h.subR * x.1.U * highSubU x.1 ≤ (h.subR + 2) ^ 10 := by
        have h64 : 64 ≤ (h.subR + 2) ^ 6 := by
          have : 4 ≤ h.subR + 2 := by omega
          calc 64 ≤ 4 ^ 6 := by decide
            _ ≤ (h.subR + 2) ^ 6 := Nat.pow_le_pow_left this 6
        have hRle : h.subR ≤ h.subR + 2 := by omega
        have hUle2 : x.1.U ≤ h.subR + 2 := by omega
        have hsUle2 : highSubU x.1 ≤ h.subR + 2 := by omega
        calc 64 * h.subR * h.subR * x.1.U * highSubU x.1
            ≤ (h.subR + 2) ^ 6 * (h.subR + 2) * (h.subR + 2) * (h.subR + 2) * (h.subR + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h64 hRle) hRle)
                hUle2) hsUle2
          _ = (h.subR + 2) ^ 10 := by simp only [← pow_succ]
      have h3 : w.B ^ 120 ≤ (h.subR + 2) ^ 180 := by
        have h4 : 4 ≤ h.subR + 2 := by omega
        have h2p : 2 ^ 120 ≤ (h.subR + 2) ^ 60 := by
          have h460 : 2 ^ 120 = 4 ^ 60 := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
          rw [h460]; exact Nat.pow_le_pow_left h4 60
        calc w.B ^ 120 ≤ (2 * h.subR) ^ 120 := Nat.pow_le_pow_left hB_le 120
          _ = 2 ^ 120 * h.subR ^ 120 := by rw [mul_pow]
          _ ≤ (h.subR + 2) ^ 60 * (h.subR + 2) ^ 120 :=
              Nat.mul_le_mul h2p (Nat.pow_le_pow_left (by omega) 120)
          _ = (h.subR + 2) ^ 180 := by rw [← pow_add]
      calc interiorDenom x.1 * (highSubU x.1 * w.B ^ 120) * x.1.U
          = (interiorDenom x.1 * x.1.U * highSubU x.1) * w.B ^ 120 := by ring
        _ ≤ (h.subR + 2) ^ 10 * (h.subR + 2) ^ 180 :=
            Nat.mul_le_mul ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)).trans h2) h3
        _ = (h.subR + 2) ^ 190 := by rw [← pow_add]
    have hR1 : 1 ≤ h.subR + 2 := Nat.le_add_left 1 _
    have hUleR2 : x.1.U ≤ h.subR + 2 := hU_le.trans (Nat.le_add_right _ 2)
    have hmleR2 : x.1.m ≤ h.subR + 2 := by
      have : x.1.m ≤ h.subR := by rw [hsubR_eq]; omega
      exact this.trans (Nat.le_add_right _ 2)
    have hprod_le : x.1.U * y.2.1 ≤ (h.subR + 2) ^ 256 := by
      calc x.1.U * y.2.1 ≤ (h.subR + 2) * (h.subR + 2) ^ 190 :=
            Nat.mul_le_mul hUleR2 hden_le
        _ = (h.subR + 2) ^ 191 := by rw [← pow_succ']
        _ ≤ (h.subR + 2) ^ 256 := Nat.pow_le_pow_right hR1 (by decide)
    have h1_le : y.1 ≤ (h.subR + 2) ^ 256 := by rw [hy1]; exact Nat.one_le_pow 256 _ hR1
    have hden_le2 : y.2.1 ≤ (h.subR + 2) ^ 256 :=
      hden_le.trans (Nat.pow_le_pow_right hR1 (by decide))
    have hlen_le2 : y.2.2.1.length ≤ (h.subR + 2) ^ 256 := by
      rw [hfl_len]; exact hmleR2.trans (Nat.le_self_pow (by decide) _)
    exact ⟨hpr_nil, hfl_len.le,
      output_words_le_of_bounds y ((h.subR + 2) ^ 256) x.1.U h1_le hden_le2 hlen_le2 hpr_nil
        hprod_le hcoords⟩
  · have hy0 : y = (0, 1, [], []) := by
      dsimp only [y] at hy1 ⊢
      unfold highStage2Fn at hy1 ⊢
      dsimp only at hy1 ⊢
      split_ifs at hy1 ⊢ with hbr hyab hev
      · exfalso
        have hea_pres := evalTotal_preserves E (h, (bs, (h.p, a_num, 2 * h.U * tps)),
          (b_eval, Precision.scale b_eval, W_eval),
          stage2Fn E (h.toSubCore, w, (bs, (h.p, a_num, 2 * h.U * tps)), candA.1, candA.2))
        have hfl_eq : (evalTotalFn E (h, (bs, (h.p, b_num, 2 * h.U * tps)),
            (b_eval, Precision.scale b_eval, W_eval),
            stage2Fn E (h.toSubCore, w, (bs, (h.p, b_num, 2 * h.U * tps)), candB.1, candB.2))).2.2.2.2.1 = 1 := rfl
        rw [hea_pres.1, congrArg Prod.fst hea_pres.2] at hy1
        exact hy1 hfl_eq
      all_goals rfl
    rw [hy0]
    refine ⟨rfl, Nat.zero_le _, ?_⟩
    intro v hv
    change v ∈ [0, 1, 0, 0] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    all_goals exact (show _ ≤ 1 by decide).trans (Nat.one_le_pow _ _ (by omega))

end BlockFlow.Word.Applications.High
