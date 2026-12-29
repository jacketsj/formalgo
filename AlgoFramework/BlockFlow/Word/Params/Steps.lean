import BlockFlow.Word.Params.Primitives

/-!
# WP4e arithmetic step regions

Small, shallow, constant-cost `VerifiedRegion`s for the rational-arithmetic blocks of
`BlockFlow.Word.Params`:
* `etaRegion` (`etaF`)
* `localRadLipRegion` (`localRadius`, `localLip`)
* `gapRegion` (`slackF`, `gapF`)
* `tolDistOmRegion` (`toleranceF`, `distanceF`, `omegaF`, `priceToleranceF`)
* `sevenArgsRegion` (the 7 fraction arguments to `sevenClogsRegion`)

Breaking each block into shallow 1-step `verified_action`s prevents `let`-inlining blowup
while keeping every block's cost an explicit small constant.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace BlockFlow.Word.Params.Steps

open Engine MachineKit.Control BlockFlow.Word.Params.Primitives

private abbrev Q := NatFraction.Parts
private abbrev nat (a : ℕ) : Q := NatFraction.ofNat a
private abbrev qAdd (a b : Q) : Q := NatFraction.add a b
private abbrev qMul (a b : Q) : Q := NatFraction.mul a b

/-- Scalar-component fraction division, equal to `NatFraction.div` without pair-valued `if`. -/
def qDiv (a b : Q) : Q :=
  (if b.1 = 0 then 0 else a.1 * b.2, if b.1 = 0 then 1 else a.2 * b.1)

/-- Scalar-component fraction minimum, equal to `NatFraction.min` without pair-valued `if`. -/
def qMin (a b : Q) : Q :=
  (if a.1 * b.2 ≤ b.1 * a.2 then a.1 else b.1,
   if a.1 * b.2 ≤ b.1 * a.2 then a.2 else b.2)

theorem qDiv_eq (a b : Q) : qDiv a b = NatFraction.div a b := by
  unfold qDiv NatFraction.div NatFraction.ofNat
  split_ifs <;> rfl

theorem qMin_eq (a b : Q) : qMin a b = NatFraction.min a b := by
  unfold qMin NatFraction.min NatFraction.le
  split_ifs <;> rfl

/-! ## 1. `etaFn` (`roundedTolerance`) -/

/-- `(m, quality, dim, ls, gd)` and `(L, h, alpha, mu)`. -/
abbrev EtaIn := (ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q)

def etaFn (z : EtaIn) : Q :=
  let m := z.1.1
  let quality := z.1.2.1
  let dim := z.1.2.2.1
  let ls := z.1.2.2.2.1
  let gd := z.1.2.2.2.2
  let L := z.2.1
  let h := z.2.2.1
  let α := z.2.2.2.1
  let mu := z.2.2.2.2
  let M := nat (dim + 300 * m)
  NatFraction.min (NatFraction.div mu (nat 2))
    (NatFraction.min (NatFraction.div (45 * m, gd) (qMul (qMul (qMul (nat 20) α) (qMul h h)) M))
      (NatFraction.min (NatFraction.div mu M)
        (NatFraction.min
          (NatFraction.div (NatFraction.div (qMul (nat m) h) (nat 2))
            (qMul (qMul (qMul (nat 8) α) h)
              (qAdd (nat (3 * m)) (qMul h (nat (1300 * m * ls))))))
          (NatFraction.div (1, 1000000) (qMul (nat (4 + 4 * quality)) L)))))

private def etaS1 (z : EtaIn) : (Q × Q × Q) × EtaIn :=
  let m := z.1.1
  let dim := z.1.2.2.1
  let gd := z.1.2.2.2.2
  let h := z.2.2.1
  let α := z.2.2.2.1
  let mu := z.2.2.2.2
  let M := nat (dim + 300 * m)
  let t1 := qDiv mu (nat 2)
  let t2 := qDiv (45 * m, gd) (qMul (qMul (qMul (nat 20) α) (qMul h h)) M)
  let t3 := qDiv mu M
  ((t1, t2, t3), z)

private def etaS2 (z : (Q × Q × Q) × EtaIn) : (Q × Q × Q) × (Q × Q × Q) :=
  let m := z.2.1.1
  let quality := z.2.1.2.1
  let ls := z.2.1.2.2.2.1
  let L := z.2.2.1
  let h := z.2.2.2.1
  let α := z.2.2.2.2.1
  let t4num := qDiv (qMul (nat m) h) (nat 2)
  let t4den := qMul (qMul (qMul (nat 8) α) h)
    (qAdd (nat (3 * m)) (qMul h (nat (1300 * m * ls))))
  let t5 := qDiv (1, 1000000) (qMul (nat (4 + 4 * quality)) L)
  (z.1, (t4num, t4den, t5))

private def etaS3 (z : (Q × Q × Q) × (Q × Q × Q)) : Q × Q × Q × Q :=
  let t4 := qDiv z.2.1 z.2.2.1
  (z.1.1, z.1.2.1, z.1.2.2, qMin t4 z.2.2.2)

private def etaS4 (z : Q × Q × Q × Q) : Q × Q × Q :=
  (z.1, z.2.1, qMin z.2.2.1 z.2.2.2)

private def etaS5 (z : Q × Q × Q) : Q × Q :=
  (z.1, qMin z.2.1 z.2.2)

private def etaS6 (z : Q × Q) : Q :=
  qMin z.1 z.2

noncomputable def etaRegion : VerifiedRegion etaFn := by
  let r1 := verified_action(etaS1)
  let r2 := verified_action(etaS2)
  let r3 := verified_action(etaS3)
  let r4 := verified_action(etaS4)
  let r5 := verified_action(etaS5)
  let r6 := verified_action(etaS6)
  refine (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).congr ?_
  intro z
  dsimp only [etaS1, etaS2, etaS3, etaS4, etaS5, etaS6, etaFn]
  simp only [qDiv_eq, qMin_eq]

theorem etaRegion_cost (z : EtaIn) : etaRegion.plan.cost z = 6 := by
  simp only [etaRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]

/-! ## 2. `localRadLipFn` (`localRadius` and `localLip`) -/

/-- `(m, (L, h, alpha, base, B))`. -/
abbrev RadLipIn := ℕ × (Q × Q × Q × Q × Q)

def localRadFn (L h B : Q) : Q :=
  NatFraction.div (nat 1) (qMul (qMul (qMul (nat 24) L) h) (qAdd B (nat 2)))

def localLipFn (m : ℕ) (L α base B : Q) : Q :=
  let G := qAdd B (qMul (qAdd (nat 1) (qMul (qAdd B (nat 2)) (qMul (nat 5) L))) base)
  let modulus := qAdd (nat (2 * (m + 1))) (qMul (qMul (nat 576) (qMul L L)) G)
  NatFraction.div (qMul modulus (qMul (qAdd B (nat 2)) (qAdd B (nat 2)))) α

def localRadLipFn (z : RadLipIn) : Q × Q :=
  let m := z.1
  let L := z.2.1
  let h := z.2.2.1
  let α := z.2.2.2.1
  let base := z.2.2.2.2.1
  let B := z.2.2.2.2.2
  (localRadFn L h B, localLipFn m L α base B)

private def rlS1 (z : RadLipIn) : (Q × Q) × RadLipIn :=
  let L := z.2.1
  let h := z.2.2.1
  let B := z.2.2.2.2.2
  let B2 := qAdd B (nat 2)
  let rad := qDiv (nat 1) (qMul (qMul (qMul (nat 24) L) h) B2)
  ((B2, rad), z)

private def rlS2 (z : (Q × Q) × RadLipIn) : (Q × Q × Q) × (ℕ × Q × Q) :=
  let B2 := z.1.1
  let rad := z.1.2
  let m := z.2.1
  let L := z.2.2.1
  let α := z.2.2.2.2.1
  let base := z.2.2.2.2.2.1
  let B := z.2.2.2.2.2.2
  let G := qAdd B (qMul (qAdd (nat 1) (qMul B2 (qMul (nat 5) L))) base)
  ((rad, B2, G), (m, L, α))

private def rlS3 (z : (Q × Q × Q) × (ℕ × Q × Q)) : Q × Q :=
  let rad := z.1.1
  let B2 := z.1.2.1
  let G := z.1.2.2
  let m := z.2.1
  let L := z.2.2.1
  let α := z.2.2.2
  let modulus := qAdd (nat (2 * (m + 1))) (qMul (qMul (nat 576) (qMul L L)) G)
  (rad, qDiv (qMul modulus (qMul B2 B2)) α)

noncomputable def localRadLipRegion : VerifiedRegion localRadLipFn := by
  let r1 := verified_action(rlS1)
  let r2 := verified_action(rlS2)
  let r3 := verified_action(rlS3)
  refine ((r1.thenDo r2).thenDo r3).congr ?_
  intro z
  dsimp only [rlS1, rlS2, rlS3, localRadLipFn, localRadFn, localLipFn]
  simp only [qDiv_eq]

theorem localRadLipRegion_cost (z : RadLipIn) : localRadLipRegion.plan.cost z = 3 := by
  simp only [localRadLipRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]

/-! ## 3. `gapStepFn` (`rho`, `slack`, `gap`, `drawClogArg`) -/

/-- `(U, Y, mass)` and `(eta, cRad, cLip, bRad)`. -/
abbrev GapIn := (ℕ × ℕ × ℕ) × (Q × Q × Q × Q)

def gapStepFn (z : GapIn) : Q × (Q × Q × Q) :=
  let U := z.1.1
  let Y := z.1.2.1
  let ms := z.1.2.2
  let eta := z.2.1
  let cRad := z.2.2.1
  let cLip := z.2.2.2.1
  let bRad := z.2.2.2.2
  let rho := NatFraction.div bRad (nat 2)
  let slack := NatFraction.div eta (qAdd (qAdd (nat 2) cLip) (nat ms))
  let dist := NatFraction.min cRad slack
  let gap := NatFraction.min (nat 1) (NatFraction.div (qMul dist dist) (nat (2 * (1 + Y))))
  (NatFraction.div (nat U) (NatFraction.div gap (nat 32)), (rho, slack, gap))

private def gapS1 (z : GapIn) : (ℕ × ℕ) × (Q × Q × Q) :=
  let U := z.1.1
  let Y := z.1.2.1
  let ms := z.1.2.2
  let eta := z.2.1
  let cRad := z.2.2.1
  let cLip := z.2.2.2.1
  let bRad := z.2.2.2.2
  let rho := qDiv bRad (nat 2)
  let slack := qDiv eta (qAdd (qAdd (nat 2) cLip) (nat ms))
  ((U, Y), (rho, slack, cRad))

private def gapS2 (z : (ℕ × ℕ) × (Q × Q × Q)) : (ℕ × ℕ) × (Q × Q × Q) :=
  let dist := qMin z.2.2.2 z.2.2.1
  (z.1, (z.2.1, z.2.2.1, dist))

private def gapS3 (z : (ℕ × ℕ) × (Q × Q × Q)) : ℕ × (Q × Q × Q) :=
  let Y := z.1.2
  let dist := z.2.2.2
  let g0 := qDiv (qMul dist dist) (nat (2 * (1 + Y)))
  (z.1.1, (z.2.1, z.2.2.1, g0))

private def gapS4 (z : ℕ × (Q × Q × Q)) : (ℕ × Q) × (Q × Q × Q) :=
  let gap := qMin (nat 1) z.2.2.2
  ((z.1, qDiv gap (nat 32)), (z.2.1, z.2.2.1, gap))

private def gapS5 (z : (ℕ × Q) × (Q × Q × Q)) : Q × (Q × Q × Q) :=
  (qDiv (nat z.1.1) z.1.2, z.2)

noncomputable def gapStepRegion : VerifiedRegion gapStepFn := by
  let r1 := verified_action(gapS1)
  let r2 := verified_action(gapS2)
  let r3 := verified_action(gapS3)
  let r4 := verified_action(gapS4)
  let r5 := verified_action(gapS5)
  refine ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).congr ?_
  intro z
  dsimp only [gapS1, gapS2, gapS3, gapS4, gapS5, gapStepFn]
  simp only [qDiv_eq, qMin_eq]

theorem gapStepRegion_cost (z : GapIn) : gapStepRegion.plan.cost z = 5 := by
  simp only [gapStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]

/-! ## 4. `tolDistOmFn` (`K, allowance, tolerance, distance, omega, priceTolerance`) -/

/-- `(cDraws, rt, R, Y, mass, k)` and `(mu, gap, bRad, bLip)`. -/
abbrev TolIn := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q)

def tolDistOmFn (z : TolIn) : ℕ × (Q × Q × Q × Q) :=
  let cDraws := z.1.1
  let rt := z.1.2.1
  let R := z.1.2.2.1
  let Y := z.1.2.2.2.1
  let ms := z.1.2.2.2.2.1
  let k := z.1.2.2.2.2.2
  let mu := z.2.1
  let gap := z.2.2.1
  let bRad := z.2.2.2.1
  let bLip := z.2.2.2.2
  let K := natCeil (NatFraction.div (nat rt) mu) * cDraws
  let all := NatFraction.div gap (nat (64 * (K + 1)))
  let err := NatFraction.div all (nat (1 + 4 * Y * (1 + (1 + Y) * ms)))
  let tol := NatFraction.div err (nat ((1 + R) * max 1 k))
  let dist := NatFraction.min bRad (NatFraction.div tol (qAdd (nat 1) bLip))
  let om := NatFraction.div dist (nat (2 * (1 + R) * k))
  let pt := NatFraction.min (nat 1) (NatFraction.div all (nat (4 * (Y + 1))))
  (K, (all, dist, om, pt))

private def tolS1 (z : TolIn) : (ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q) :=
  let cDraws := z.1.1
  let rt := z.1.2.1
  let R := z.1.2.2.1
  let Y := z.1.2.2.2.1
  let ms := z.1.2.2.2.2.1
  let k := z.1.2.2.2.2.2
  let q := qDiv (nat rt) z.2.1
  ((cDraws, R, Y, ms, k), (q, z.2.2.1, z.2.2.2.1, z.2.2.2.2))

private def tolS2 (z : (ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q)) :
    (ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q) :=
  let K := natCeil z.2.1 * z.1.1
  let all := qDiv z.2.2.1 (nat (64 * (K + 1)))
  ((K, z.1.2.1, z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2), (all, z.2.2.2.1, z.2.2.2.2))

private def tolS3 (z : (ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q)) :
    (ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q) :=
  let K := z.1.1
  let R := z.1.2.1
  let Y := z.1.2.2.1
  let ms := z.1.2.2.2.1
  let k := z.1.2.2.2.2
  let all := z.2.1
  let err := qDiv all (nat (1 + 4 * Y * (1 + (1 + Y) * ms)))
  let pt0 := qDiv all (nat (4 * (Y + 1)))
  ((K, R, k), (all, err, pt0, z.2.2.1, z.2.2.2))

private def tolS4 (z : (ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q)) :
    (ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q) :=
  let R := z.1.2.1
  let k := z.1.2.2
  let tol := qDiv z.2.2.1 (nat ((1 + R) * max 1 k))
  let pt := qMin (nat 1) z.2.2.2.1
  (z.1, (z.2.1, tol, pt, z.2.2.2.2.1, z.2.2.2.2.2))

private def tolS5 (z : (ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q)) :
    (ℕ × ℕ × ℕ) × (Q × Q × Q × Q) :=
  let d0 := qDiv z.2.2.1 (qAdd (nat 1) z.2.2.2.2.2)
  (z.1, (z.2.1, d0, z.2.2.2.1, z.2.2.2.2.1))

private def tolS6 (z : (ℕ × ℕ × ℕ) × (Q × Q × Q × Q)) :
    (ℕ × ℕ × ℕ) × (Q × Q × Q) :=
  let dist := qMin z.2.2.2.2 z.2.2.1
  (z.1, (z.2.1, dist, z.2.2.2.1))

private def tolS7 (z : (ℕ × ℕ × ℕ) × (Q × Q × Q)) : ℕ × (Q × Q × Q × Q) :=
  let K := z.1.1
  let R := z.1.2.1
  let k := z.1.2.2
  let all := z.2.1
  let dist := z.2.2.1
  let pt := z.2.2.2
  let om := qDiv dist (nat (2 * (1 + R) * k))
  (K, (all, dist, om, pt))

noncomputable def tolDistOmRegion : VerifiedRegion tolDistOmFn := by
  let r1 := verified_action(tolS1)
  let r2 := verified_action(tolS2)
  let r3 := verified_action(tolS3)
  let r4 := verified_action(tolS4)
  let r5 := verified_action(tolS5)
  let r6 := verified_action(tolS6)
  let r7 := verified_action(tolS7)
  refine ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).congr ?_
  intro z
  dsimp only [tolS1, tolS2, tolS3, tolS4, tolS5, tolS6, tolS7, tolDistOmFn]
  simp only [qDiv_eq, qMin_eq]

theorem tolDistOmRegion_cost (z : TolIn) : tolDistOmRegion.plan.cost z = 7 := by
  simp only [tolDistOmRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]

/-! ## 5. `sevenArgsFn` (preparing the 7 arguments for `sevenClogsRegion`) -/

/-- `(m, J, k, mass, pb, U, Y, blocks)` and `(slack, all, dist, pt)`. -/
abbrev SevenIn := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q)

def sevenArgsFn (z : SevenIn) : SevenArgs :=
  let m := z.1.1
  let J := z.1.2.1
  let k := z.1.2.2.1
  let ms := z.1.2.2.2.1
  let pb := z.1.2.2.2.2.1
  let U := z.1.2.2.2.2.2.1
  let Y := z.1.2.2.2.2.2.2.1
  let blocks := z.1.2.2.2.2.2.2.2
  let slack := z.2.1
  let all := z.2.2.1
  let dist := z.2.2.2.1
  let pt := z.2.2.2.2
  let u2 := (2048 * U) ^ 2
  let bitsArg := NatFraction.div (nat (4 * (k * ms + 2) * pb * u2)) all
  let storedArg := NatFraction.div (nat 2) dist
  let M := max (260 * U) blocks
  let half := NatFraction.div slack (nat 2)
  let sampleArg := NatFraction.div (nat ((1024 * M ^ 4 + 1) * (pb * (2 * u2)))) all
  let predictArg := NatFraction.div (nat (8192 * (1 + Y) * M ^ 5)) pt
  let priceArg := NatFraction.div (nat (6 * M)) half
  let primalArg := NatFraction.div (nat (10 * M)) half
  let corrTol := NatFraction.min (nat 1) (NatFraction.min (1, 4 * (16 * (2 * Y) ^ 2))
    (NatFraction.div pt (nat ((k * ms + 1) * (256 * Y ^ 3)))))
  let corrArg := NatFraction.div (nat (1 + 1024 * M ^ 4 + 2 * Y * (m + (m + J)))) corrTol
  (bitsArg, storedArg, ((sampleArg, predictArg), (priceArg, primalArg)), corrArg)

private def svS1 (z : SevenIn) :
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q) :=
  let m := z.1.1
  let J := z.1.2.1
  let k := z.1.2.2.1
  let ms := z.1.2.2.2.1
  let pb := z.1.2.2.2.2.1
  let U := z.1.2.2.2.2.2.1
  let Y := z.1.2.2.2.2.2.2.1
  let blocks := z.1.2.2.2.2.2.2.2
  let M := max (260 * U) blocks
  let u1 := 2048 * U
  let u2 := u1 * u1
  let km := k * ms
  let mJ := m + (m + J)
  ((M, u2, km, pb, Y, mJ, (2 * Y) * (2 * Y), Y * Y * Y, 0),
    (qDiv z.2.1 (nat 2), z.2.2.1, z.2.2.2.1, z.2.2.2.2))

private def svS2 (z : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q)) :
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q) :=
  let M := z.1.1
  let u2 := z.1.2.1
  let km := z.1.2.2.1
  let pb := z.1.2.2.2.1
  let Y := z.1.2.2.2.2.1
  let mJ := z.1.2.2.2.2.2.1
  let y2 := z.1.2.2.2.2.2.2.1
  let y3 := z.1.2.2.2.2.2.2.2.1
  let M2 := M * M
  let pt := z.2.2.2.2
  let d2 := qDiv pt (nat ((km + 1) * (256 * y3)))
  ((M, M2, u2, km, pb, Y, mJ, y2), (z.2.1, z.2.2.1, z.2.2.2.1, pt, d2))

private def svS3 (z : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q)) :
    (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q) :=
  let M := z.1.1
  let M2 := z.1.2.1
  let u2 := z.1.2.2.1
  let km := z.1.2.2.2.1
  let pb := z.1.2.2.2.2.1
  let Y := z.1.2.2.2.2.2.1
  let mJ := z.1.2.2.2.2.2.2.1
  let y2 := z.1.2.2.2.2.2.2.2
  let M4 := M2 * M2
  let t0 := qMin (1, 4 * (16 * y2)) z.2.2.2.2.2
  ((M, M4, u2, km, pb, Y, mJ), (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, t0))

private def svS4 (z : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q × Q)) : SevenArgs :=
  let M := z.1.1
  let M4 := z.1.2.1
  let u2 := z.1.2.2.1
  let km := z.1.2.2.2.1
  let pb := z.1.2.2.2.2.1
  let Y := z.1.2.2.2.2.2.1
  let mJ := z.1.2.2.2.2.2.2
  let half := z.2.1
  let all := z.2.2.1
  let dist := z.2.2.2.1
  let pt := z.2.2.2.2.1
  let corrTol := qMin (nat 1) z.2.2.2.2.2
  let bitsArg := qDiv (nat (4 * (km + 2) * pb * u2)) all
  let storedArg := qDiv (nat 2) dist
  let sampleArg := qDiv (nat ((1024 * M4 + 1) * (pb * (2 * u2)))) all
  let predictArg := qDiv (nat (8192 * (1 + Y) * (M4 * M))) pt
  let priceArg := qDiv (nat (6 * M)) half
  let primalArg := qDiv (nat (10 * M)) half
  let corrArg := qDiv (nat (1 + 1024 * M4 + 2 * Y * mJ)) corrTol
  (bitsArg, storedArg, ((sampleArg, predictArg), (priceArg, primalArg)), corrArg)

noncomputable def sevenArgsRegion : VerifiedRegion sevenArgsFn := by
  let r1 := verified_action(svS1)
  let r2 := verified_action(svS2)
  let r3 := verified_action(svS3)
  let r4 := verified_action(svS4)
  refine (((r1.thenDo r2).thenDo r3).thenDo r4).congr ?_
  intro z
  dsimp only [svS1, svS2, svS3, svS4, sevenArgsFn]
  have h2 : ∀ a : ℕ, a * a = a ^ 2 := fun a => by ring
  have h3 : ∀ a : ℕ, a ^ 2 * a = a ^ 3 := fun a => by ring
  have h4 : ∀ a : ℕ, (a ^ 2) ^ 2 = a ^ 4 := fun a => by ring
  have h5 : ∀ a : ℕ, a ^ 4 * a = a ^ 5 := fun a => by ring
  simp only [qDiv_eq, qMin_eq, h2, h3, h4, h5]

theorem sevenArgsRegion_cost (z : SevenIn) : sevenArgsRegion.plan.cost z = 4 := by
  simp only [sevenArgsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]

end BlockFlow.Word.Params.Steps
