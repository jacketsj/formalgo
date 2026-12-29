import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SDDMath
import Engine.Library.PublicPowerRegion
import MachineKit.FixedPolynomialRegion

set_option linter.all false

/-!
# Compiled Word-RAM SDD Linear Solver (`SDDRegion.lean`)

Compiles the near-linear `Õ((n + m + 1) · iters)` Word-RAM grounded-Laplacian SDD solver
over `circSolverRegion` (`BlockFlow.Word.Program.SolverRegion`) and verifies it directly
against `SDDMath` + `Formalgo.Algorithms.DirectedSpectralCuts.Math.SDDRefinement`:

1. **Reusable small-word primitives**: `zeroNatListRegion`, `sliceBitOffsetRegion`,
   `zipPairsRegion`, `emptyPairsRegion`, `countdown_charge_le_of_bound`.
2. **`sddPreprocessRegion (C_tape d_tape : ℕ)`** (`O(n + m + log R + 1)`):
   reads flat `Code.encode I.sections`, extracts vertex tables `(gNum, bPos, bNeg)`, scans
   `(gMaxNum, bMaxNum, wMaxNum)`, compacts positive-weight active edges `(actTail, actHead, actWNum)`,
   computes all integer step/grid scales `(Q_r, q_z, D_z, zCap, U, eps, M_box, uOverDM, uOverQr)`,
   and computes the per-step tape slice length `sliceLen` via `ceilLogRegion` + `powNatRegion`.
3. **`sddResidualKeepRegion`** (`O(n + m⁺ + 1)`): computes exact signed integer residual
   `r = (b - M z) · D_res` via exact nonnegative accumulation + cancellation and `rMax = ‖r‖_∞`,
   linearly retaining its input `(prep, zPos, zNeg)`.
4. **`sddEmitCircKeepRegion`** (`O(n + m⁺ + 1)`): snaps `r_grid`, sums demands, and emits
   `Code.encode (sddStepCircData ...).sections` via a single `OwnedTabulate`, linearly retaining
   `(prep, rMax)`.
5. **`sddStepRegion`** & **`sddSolverRegion (a : ℕ)`**:
   composes residual, emitter, offset bit-tape slice, `circSolverRegion (a + 2)`, and clamped
   dyadic-grid coordinate update inside a `VerifiedRegion.countdown` loop of `iters` steps,
   proving:
   - unconditional soundness (`(run (raw, xs)).1 = 1 → x.accepts (run (raw, xs))`),
   - binary flag,
   - unconditional `O((n + m + 1) * (iters + 1) * polylog R)` cost,
   - polynomial output `inputMetric`,
   - failure probability `≤ 1 / R^a` via adaptive disjoint-slice conditioning.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Library MachineKit.Control MachineKit.Control.Layout
open scoped Matrix
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow.Word.Program
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Params.Primitives

/-! ## 1. Reusable Small-Word Primitives & Cost/Envelope Helpers -/

/-- General `Countdown.charge` bound when every visited state has step cost `≤ B`. -/
private theorem countdown_charge_le_of_bound {A : Type} (flag : A → ℕ) (step : A → A)
    (price : A → ℕ) (B : ℕ) (P : A → Prop)
    (hstep : ∀ s, P s → flag s = 0 → P (step s))
    (hprice : ∀ s, P s → flag s = 0 → price s ≤ B) :
    ∀ (k : ℕ) (s : A), P s →
      Countdown.charge flag step price k s ≤ k * (B + 2) + 1 := by
  intro k
  induction k with
  | zero => intro s _; simp [Countdown.charge]
  | succ k ih =>
    intro s hs
    simp only [Countdown.charge]
    split_ifs with hf
    · have hp := hprice s hs hf
      have hr := ih (step s) (hstep s hs hf)
      rw [Nat.succ_mul]
      omega
    · omega

private theorem countdown_charge_le_const_one {A : Type} (flag : A → ℕ) (step : A → A)
    (k : ℕ) (s : A) :
    Countdown.charge flag step (fun _ => 1) k s ≤ 3 * k + 1 := by
  have h := countdown_charge_le_of_bound flag step (fun _ => 1) 1 (fun _ => True)
    (fun _ _ _ => trivial) (fun _ _ _ => le_rfl) k s trivial
  linarith

/-- Self-contained polynomial-to-logarithm domination lemma. -/
private theorem sdd_clog_le_mul_of_poly {R₁ R₂ C d : ℕ} (hR₁ : 2 ≤ R₁)
    (hpoly : R₂ ≤ C * (R₁ + 2) ^ d) :
    Nat.clog 2 R₂ + 1 ≤ (C + 2 * d + 3) * (Nat.clog 2 R₁ + 1) := by
  set ell := Nat.clog 2 R₁
  have hell : 1 ≤ ell := Nat.clog_pos (by decide) (by omega)
  have hR₁_le : R₁ ≤ 2 ^ ell := Nat.le_pow_clog (by decide) R₁
  have h2_le : 2 ≤ 2 ^ ell := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hell
  have hR12 : R₁ + 2 ≤ 2 ^ (ell + 1) := by rw [pow_succ]; omega
  have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hpow : R₂ ≤ 2 ^ (C + d * (ell + 1)) := by
    calc R₂ ≤ C * (R₁ + 2) ^ d := hpoly
      _ ≤ 2 ^ C * (2 ^ (ell + 1)) ^ d := Nat.mul_le_mul hC (Nat.pow_le_pow_left hR12 d)
      _ = 2 ^ (C + d * (ell + 1)) := by rw [← pow_mul, Nat.mul_comm (ell + 1) d, ← pow_add]
  have hclog : Nat.clog 2 R₂ ≤ C + d * (ell + 1) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow
  have hlin : C + d * (ell + 1) + 1 ≤ (C + 2 * d + 3) * (ell + 1) := by
    have : (C + 2 * d + 3) * (ell + 1) =
        C * ell + C + 2 * d * (ell + 1) + 3 * ell + 3 := by ring
    nlinarith
  omega

/-- Multiplicative linear envelope `m + m * i + 2 * i` for linear sum accumulation. -/
private def mulLinEnv : Envelope where
  eval m i := m + m * i + 2 * i
  mono hm hi := Nat.add_le_add (Nat.add_le_add hm (Nat.mul_le_mul hm hi))
    (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + f x * g x) (g := fun x => 2 * g x)

/-- Quadratic-in-`m`, linear-in-`i` envelope `m + 2 * m * m * i + 2 * i` for edge-sum updates. -/
private def quadLinEnv : Envelope where
  eval m i := m + 2 * m * m * i + 2 * i
  mono hm hi := Nat.add_le_add
    (Nat.add_le_add hm (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hm) hi))
    (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + 2 * f x * f x * g x) (g := fun x => 2 * g x)

private theorem fixedPowerKeep_cost (d x : ℕ) :
    (VerifiedRegion.fixedPowerKeep d).plan.cost x = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (VerifiedRegion.fixedPowerKeep d).plan.cost x + 1 = d + 1 + 1
    omega

private theorem fixedPower_cost (d x : ℕ) :
    (VerifiedRegion.fixedPower d).plan.cost x = d + 2 := by
  change (VerifiedRegion.fixedPowerKeep d).plan.cost x + 1 = d + 2
  rw [fixedPowerKeep_cost]

private theorem fixedScaleKeep_cost_le (c x : ℕ) :
    (VerifiedRegion.fixedScaleKeep c).plan.cost x ≤ c + 1 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [VerifiedRegion.fixedScaleKeep]
    split_ifs with h0 he
    · change 1 ≤ c + 1; omega
    · change (VerifiedRegion.fixedScaleKeep (c / 2)).plan.cost x + 1 ≤ c + 1
      have hlt : c / 2 < c := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hle := ih (c / 2) hlt
      omega
    · change (VerifiedRegion.fixedScaleKeep (c / 2)).plan.cost x + 1 ≤ c + 1
      have hlt : c / 2 < c := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hle := ih (c / 2) hlt
      omega

private theorem fixedScale_cost_le (c x : ℕ) :
    (VerifiedRegion.fixedScale c).plan.cost x ≤ c + 2 := by
  change (VerifiedRegion.fixedScaleKeep c).plan.cost x + 1 ≤ c + 2
  have := fixedScaleKeep_cost_le c x
  omega

/-! ### 1.1 `zeroNatListRegion` (`List.replicate len 0`) -/

private def zeroNatWord (_ : ℕ) (_ : ℕ) : ℕ := 0
private def zeroNatLen (n : ℕ) : ℕ := n
private def zeroNatKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × ℕ := (z, zeroNatWord z.1 z.2)

private noncomputable def zeroNatKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroNatWord z.1 z.2)) :=
  (verified_action(zeroNatKeepFn)).congr (fun _ => rfl)

private noncomputable def zeroNatKeepTree : InvariantProgram zeroNatKeepRegion.plan.kernel := .infer _
private noncomputable def zeroNatKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroNatWord z.1 z.2)) :=
  Classical.choice (zeroNatKeepRegion.code.outputBound (ht := zeroNatKeepRegion.growth)
    zeroNatKeepRegion.plan.correct)

private noncomputable def zeroNatTabPlan :
    Algorithm (fun n : ℕ => (n, (List.range (zeroNatLen n)).map (zeroNatWord n))) :=
  OwnedTabulate.plan zeroNatWord zeroNatKeepRegion.plan zeroNatLen

private instance : Growth zeroNatTabPlan.cost := by
  letI := zeroNatKeepRegion.growth
  change Growth (fun n : ℕ =>
    zeroNatLen n + 1 + OwnedTabulate.traverseWork zeroNatWord zeroNatKeepRegion.plan zeroNatLen n)
  unfold OwnedTabulate.traverseWork zeroNatLen
  infer_instance

private noncomputable def zeroNatTabTree : InvariantProgram zeroNatTabPlan.kernel :=
  OwnedTabulate.tree zeroNatWord zeroNatKeepRegion.plan zeroNatLen
    zeroNatKeepRegion.code zeroNatKeepTree zeroNatKeepBound

private noncomputable def zeroNatTabRegion :
    VerifiedRegion (fun n : ℕ => (n, (List.range (zeroNatLen n)).map (zeroNatWord n))) :=
  VerifiedRegion.ofPlan zeroNatTabPlan (compile_invariant_region(zeroNatTabTree))

/-- Compiled `O(n + 1)` region generating `List.replicate n 0`. -/
noncomputable def zeroNatListRegion : VerifiedRegion (fun n : ℕ => List.replicate n 0) :=
  (zeroNatTabRegion.thenDo (verified_action(fun z : ℕ × List ℕ => z.2))).congr (fun n => by
    change (List.range n).map (fun _ => 0) = List.replicate n 0
    rw [List.map_const', List.length_range])

theorem zeroNatListRegion_cost (n : ℕ) :
    zeroNatListRegion.plan.cost n = 6 * n + 5 := by
  have hc := ownedTabulate_action_cost zeroNatLen zeroNatWord zeroNatKeepRegion.plan (fun _ => rfl) n
  change zeroNatTabRegion.plan.cost n + 1 = 6 * n + 5
  have h1 : zeroNatTabRegion.plan.cost n = 6 * n + 4 := hc
  omega

/-! ### 1.2 `sliceBitOffset` & `sliceOffTabRegion` (offset bit-tape slicer) -/

/-- Offset bit-tape slice: entry `i < len` is `1` if `tape.getD (off + i) 0 = 1` else `0`. -/
def sliceBitOffset (p : (ℕ × ℕ) × List ℕ) : List ℕ :=
  (List.range p.1.2).map (fun i => if p.2.getD (p.1.1 + i) 0 = 1 then 1 else 0)

private def sliceOffWord (p : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if p.2.getD (p.1.1 + i) 0 = 1 then 1 else 0
private def sliceOffLen (p : (ℕ × ℕ) × List ℕ) : ℕ := p.1.2
private def sliceOffKeepFn (z : ((ℕ × ℕ) × List ℕ) × ℕ) : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ :=
  (z, sliceOffWord z.1 z.2)

private noncomputable def sliceOffKeepRegion :
    VerifiedRegion (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => (z, sliceOffWord z.1 z.2)) :=
  (verified_action(sliceOffKeepFn)).congr (fun _ => rfl)

private noncomputable def sliceOffKeepTree : InvariantProgram sliceOffKeepRegion.plan.kernel := .infer _
private noncomputable def sliceOffKeepBound :
    OutputBound (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => (z, sliceOffWord z.1 z.2)) :=
  Classical.choice (sliceOffKeepRegion.code.outputBound (ht := sliceOffKeepRegion.growth)
    sliceOffKeepRegion.plan.correct)

private noncomputable def sliceOffTabPlan :
    Algorithm (fun p : (ℕ × ℕ) × List ℕ => (p, (List.range (sliceOffLen p)).map (sliceOffWord p))) :=
  OwnedTabulate.plan sliceOffWord sliceOffKeepRegion.plan sliceOffLen

private instance : Growth sliceOffTabPlan.cost := by
  letI := sliceOffKeepRegion.growth
  change Growth (fun p : (ℕ × ℕ) × List ℕ =>
    sliceOffLen p + 1 + OwnedTabulate.traverseWork sliceOffWord sliceOffKeepRegion.plan sliceOffLen p)
  unfold OwnedTabulate.traverseWork sliceOffLen
  infer_instance

private noncomputable def sliceOffTabTree : InvariantProgram sliceOffTabPlan.kernel :=
  OwnedTabulate.tree sliceOffWord sliceOffKeepRegion.plan sliceOffLen
    sliceOffKeepRegion.code sliceOffKeepTree sliceOffKeepBound

private noncomputable def sliceOffTabRegion :
    VerifiedRegion (fun p : (ℕ × ℕ) × List ℕ => (p, (List.range (sliceOffLen p)).map (sliceOffWord p))) :=
  VerifiedRegion.ofPlan sliceOffTabPlan (compile_invariant_region(sliceOffTabTree))

theorem sliceBitOffset_length (off len : ℕ) (xs : List ℕ) :
    (sliceBitOffset ((off, len), xs)).length = len := by
  simp [sliceBitOffset]

theorem sliceBitOffset_of_bools (off len : ℕ) (bs : List Bool) (h : off + len ≤ bs.length) :
    sliceBitOffset ((off, len), bs.map fun b => if b then 1 else 0) =
      ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem
  · simp [sliceBitOffset]; omega
  · intro i hi1 _
    have hi : i < len := by simpa [sliceBitOffset] using hi1
    have hlt : off + i < bs.length := by omega
    simp only [sliceBitOffset, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
    cases bs[off + i] <;> simp

/-! ### 1.3 `zipPairsRegion` & `emptyPairsRegion` -/

def zipPairs (p : List ℕ × List ℕ) : List (ℕ × ℕ) :=
  (List.range p.1.length).map fun i => (p.1.getD i 0, p.2.getD i 0)

private def zipPairsWord (p : List ℕ × List ℕ) (i : ℕ) : ℕ × ℕ :=
  (p.1.getD i 0, p.2.getD i 0)
private def zipPairsLen (p : List ℕ × List ℕ) : ℕ := p.1.length
private def zipPairsKeepFn (z : (List ℕ × List ℕ) × ℕ) : ((List ℕ × List ℕ) × ℕ) × (ℕ × ℕ) :=
  (z, zipPairsWord z.1 z.2)

private noncomputable def zipPairsKeepRegion :
    VerifiedRegion (fun z : (List ℕ × List ℕ) × ℕ => (z, zipPairsWord z.1 z.2)) :=
  (verified_action(zipPairsKeepFn)).congr (fun _ => rfl)

private noncomputable def zipPairsKeepTree : InvariantProgram zipPairsKeepRegion.plan.kernel := .infer _
private noncomputable def zipPairsKeepBound :
    OutputBound (fun z : (List ℕ × List ℕ) × ℕ => (z, zipPairsWord z.1 z.2)) :=
  Classical.choice (zipPairsKeepRegion.code.outputBound (ht := zipPairsKeepRegion.growth)
    zipPairsKeepRegion.plan.correct)

private noncomputable def zipPairsTabPlan :
    Algorithm (fun p : List ℕ × List ℕ => (p, (List.range (zipPairsLen p)).map (zipPairsWord p))) :=
  OwnedTabulate.plan zipPairsWord zipPairsKeepRegion.plan zipPairsLen

private instance : Growth zipPairsTabPlan.cost := by
  letI := zipPairsKeepRegion.growth
  change Growth (fun p : List ℕ × List ℕ =>
    zipPairsLen p + 1 + OwnedTabulate.traverseWork zipPairsWord zipPairsKeepRegion.plan zipPairsLen p)
  unfold OwnedTabulate.traverseWork zipPairsLen
  infer_instance

private noncomputable def zipPairsTabTree : InvariantProgram zipPairsTabPlan.kernel :=
  OwnedTabulate.tree zipPairsWord zipPairsKeepRegion.plan zipPairsLen
    zipPairsKeepRegion.code zipPairsKeepTree zipPairsKeepBound

private noncomputable def zipPairsTabRegion :
    VerifiedRegion (fun p : List ℕ × List ℕ => (p, (List.range (zipPairsLen p)).map (zipPairsWord p))) :=
  VerifiedRegion.ofPlan zipPairsTabPlan (compile_invariant_region(zipPairsTabTree))

/-- Compiled `O(zPos.length + 1)` region zipping `(zPos, zNeg)` into `List (ℕ × ℕ)`. -/
noncomputable def zipPairsRegion : VerifiedRegion zipPairs :=
  (zipPairsTabRegion.thenDo (verified_action(fun z : (List ℕ × List ℕ) × List (ℕ × ℕ) => z.2))).congr
    (fun _ => rfl)

theorem zipPairsRegion_cost (p : List ℕ × List ℕ) :
    zipPairsRegion.plan.cost p = 6 * p.1.length + 5 := by
  have hc := ownedTabulate_action_cost zipPairsLen zipPairsWord zipPairsKeepRegion.plan (fun _ => rfl) p
  change zipPairsTabRegion.plan.cost p + 1 = _
  have h1 : zipPairsTabRegion.plan.cost p = 6 * p.1.length + 4 := hc
  omega

/-- Compiled `O(1)` region allocating an owned empty `List (ℕ × ℕ)`. -/
private noncomputable def emptyPairsRegion : VerifiedRegion (fun _ : ℕ => ([] : List (ℕ × ℕ))) :=
  ((((verified_action(fun _ : ℕ => (0, 0)))
    |>.thenDo (zeroNatListRegion.first ℕ))
    |>.thenDo (verified_action(fun z : List ℕ × ℕ => (z.2, z.1))))
    |>.thenDo (zeroNatListRegion.first (List ℕ))
    |>.thenDo zipPairsRegion).congr (fun _ => rfl)

private theorem emptyPairsRegion_cost (k : ℕ) : emptyPairsRegion.plan.cost k ≤ 20 := by
  have h0 := zeroNatListRegion_cost 0
  have hz := zipPairsRegion_cost ([], [])
  dsimp only [emptyPairsRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  change (((1 + zeroNatListRegion.plan.cost 0) + 1) + zeroNatListRegion.plan.cost 0) +
    zipPairsRegion.plan.cost ([], []) ≤ 20
  simp only [List.length_nil] at hz
  omega

/-! ## 2. Preprocessed SDD Record Types & `sddPreprocessRegion` (`O(n + m + log R + 1)`) -/

/-- `((n, m, mPos), (D_M, D_b, D_acc))`. -/
abbrev SDDHead := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
/-- `((iters, Q_r, q_z), (D_z, zCap, sliceLen))`. -/
abbrev SDDGrid := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
/-- `((U, eps, M_box), (uOverDM, uOverQr))`. -/
abbrev SDDStepPar := (ℕ × ℕ × ℕ) × (ℕ × ℕ)
/-- All precomputed scalar parameters for `sddSolverRegion`. -/
abbrev SDDPreScalars := SDDHead × SDDGrid × SDDStepPar
/-- `((gNum, bPos, bNeg), (actTail, actHead, actWNum))`. -/
abbrev SDDPreArrs := (List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)
/-- Complete preprocessed SDD representation. -/
abbrev SDDPreproc := SDDPreScalars × SDDPreArrs

/-- Exact specification relating `SDDPreproc` to a valid `SDDInstance I`. -/
structure SDDPreprocSpec (C_tape d_tape : ℕ) (I : SDDInstance) (p : SDDPreproc) : Prop where
  n_eq : p.1.1.1.1 = I.n
  m_eq : p.1.1.1.2.1 = I.m
  mPos_eq : p.1.1.1.2.2 = I.mPos
  DM_eq : p.1.1.2.1 = I.D_M
  Db_eq : p.1.1.2.2.1 = I.D_b
  Dacc_eq : p.1.1.2.2.2 = I.D_acc
  iters_eq : p.1.2.1.1.1 = I.iters
  Qr_eq : p.1.2.1.1.2.1 = I.Q_r
  qz_eq : p.1.2.1.1.2.2 = I.q_z
  Dz_eq : p.1.2.1.2.1 = I.D_z
  zCap_eq : p.1.2.1.2.2.1 = I.zCap
  sliceLen_eq : p.1.2.1.2.2.2 =
    C_tape * (450 * (I.n + I.mPos + 1)) * (Nat.clog 2 (12 * I.stepU) + 1) ^ d_tape
  U_eq : p.1.2.2.1.1 = I.stepU
  eps_eq : p.1.2.2.1.2.1 = I.stepEps
  MBox_eq : p.1.2.2.1.2.2 = I.stepMBox
  uOverDM_eq : p.1.2.2.2.1 = I.stepUOverDM
  uOverQr_eq : p.1.2.2.2.2 = I.stepUOverQr
  gLen : p.2.1.1.length = I.n
  bpLen : p.2.1.2.1.length = I.n
  bnLen : p.2.1.2.2.length = I.n
  gAt : ∀ v : Fin I.n, p.2.1.1.getD v.val 0 = I.gNum v
  bpAt : ∀ v : Fin I.n, p.2.1.2.1.getD v.val 0 = I.bPos v
  bnAt : ∀ v : Fin I.n, p.2.1.2.2.getD v.val 0 = I.bNeg v
  atAt : ∀ k : Fin I.mPos, p.2.2.1.getD k.val 0 = (I.actTail k).val
  ahAt : ∀ k : Fin I.mPos, p.2.2.2.1.getD k.val 0 = (I.actHead k).val
  awAt : ∀ k : Fin I.mPos, p.2.2.2.2.getD k.val 0 = I.actWNum k

-- Vertex array extractors via `OwnedTabulate` (field offset `off ∈ {1, 2, 3}`).
private def vColWord (off : ℕ) (raw : List ℕ) (v : ℕ) : ℕ := raw.getD (10 + 4 * v + off) 0
private def vColTabWord (off : ℕ) (z : ℕ × List ℕ) (v : ℕ) : ℕ := z.2.getD (10 + 4 * v + off) 0
private def vColTabLen (z : ℕ × List ℕ) : ℕ := z.1

private def vCol1KeepFn (z : (ℕ × List ℕ) × ℕ) : ((ℕ × List ℕ) × ℕ) × ℕ :=
  (z, vColTabWord 1 z.1 z.2)
private def vCol2KeepFn (z : (ℕ × List ℕ) × ℕ) : ((ℕ × List ℕ) × ℕ) × ℕ :=
  (z, vColTabWord 2 z.1 z.2)
private def vCol3KeepFn (z : (ℕ × List ℕ) × ℕ) : ((ℕ × List ℕ) × ℕ) × ℕ :=
  (z, vColTabWord 3 z.1 z.2)

private noncomputable def vCol1KeepReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z, vColTabWord 1 z.1 z.2)) :=
  (verified_action(vCol1KeepFn)).congr (fun _ => rfl)
private noncomputable def vCol2KeepReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z, vColTabWord 2 z.1 z.2)) :=
  (verified_action(vCol2KeepFn)).congr (fun _ => rfl)
private noncomputable def vCol3KeepReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z, vColTabWord 3 z.1 z.2)) :=
  (verified_action(vCol3KeepFn)).congr (fun _ => rfl)

private noncomputable def vCol1Tree : InvariantProgram vCol1KeepReg.plan.kernel := .infer _
private noncomputable def vCol2Tree : InvariantProgram vCol2KeepReg.plan.kernel := .infer _
private noncomputable def vCol3Tree : InvariantProgram vCol3KeepReg.plan.kernel := .infer _

private noncomputable def vCol1Bound :
    OutputBound (fun z : (ℕ × List ℕ) × ℕ => (z, vColTabWord 1 z.1 z.2)) :=
  Classical.choice (vCol1KeepReg.code.outputBound (ht := vCol1KeepReg.growth)
    vCol1KeepReg.plan.correct)
private noncomputable def vCol2Bound :
    OutputBound (fun z : (ℕ × List ℕ) × ℕ => (z, vColTabWord 2 z.1 z.2)) :=
  Classical.choice (vCol2KeepReg.code.outputBound (ht := vCol2KeepReg.growth)
    vCol2KeepReg.plan.correct)
private noncomputable def vCol3Bound :
    OutputBound (fun z : (ℕ × List ℕ) × ℕ => (z, vColTabWord 3 z.1 z.2)) :=
  Classical.choice (vCol3KeepReg.code.outputBound (ht := vCol3KeepReg.growth)
    vCol3KeepReg.plan.correct)

private noncomputable def vCol1Plan :
    Algorithm (fun z : ℕ × List ℕ => (z, (List.range (vColTabLen z)).map (vColTabWord 1 z))) :=
  OwnedTabulate.plan (vColTabWord 1) vCol1KeepReg.plan vColTabLen
private noncomputable def vCol2Plan :
    Algorithm (fun z : ℕ × List ℕ => (z, (List.range (vColTabLen z)).map (vColTabWord 2 z))) :=
  OwnedTabulate.plan (vColTabWord 2) vCol2KeepReg.plan vColTabLen
private noncomputable def vCol3Plan :
    Algorithm (fun z : ℕ × List ℕ => (z, (List.range (vColTabLen z)).map (vColTabWord 3 z))) :=
  OwnedTabulate.plan (vColTabWord 3) vCol3KeepReg.plan vColTabLen

private instance : Growth vCol1Plan.cost := by
  letI := vCol1KeepReg.growth
  change Growth (fun z : ℕ × List ℕ =>
    vColTabLen z + 1 + OwnedTabulate.traverseWork (vColTabWord 1) vCol1KeepReg.plan vColTabLen z)
  unfold OwnedTabulate.traverseWork vColTabLen; infer_instance
private instance : Growth vCol2Plan.cost := by
  letI := vCol2KeepReg.growth
  change Growth (fun z : ℕ × List ℕ =>
    vColTabLen z + 1 + OwnedTabulate.traverseWork (vColTabWord 2) vCol2KeepReg.plan vColTabLen z)
  unfold OwnedTabulate.traverseWork vColTabLen; infer_instance
private instance : Growth vCol3Plan.cost := by
  letI := vCol3KeepReg.growth
  change Growth (fun z : ℕ × List ℕ =>
    vColTabLen z + 1 + OwnedTabulate.traverseWork (vColTabWord 3) vCol3KeepReg.plan vColTabLen z)
  unfold OwnedTabulate.traverseWork vColTabLen; infer_instance

private noncomputable def vCol1TabReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range (vColTabLen z)).map (vColTabWord 1 z))) :=
  VerifiedRegion.ofPlan vCol1Plan (compile_invariant_region(
    OwnedTabulate.tree (vColTabWord 1) vCol1KeepReg.plan vColTabLen vCol1KeepReg.code
      vCol1Tree vCol1Bound))
private noncomputable def vCol2TabReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range (vColTabLen z)).map (vColTabWord 2 z))) :=
  VerifiedRegion.ofPlan vCol2Plan (compile_invariant_region(
    OwnedTabulate.tree (vColTabWord 2) vCol2KeepReg.plan vColTabLen vCol2KeepReg.code
      vCol2Tree vCol2Bound))
private noncomputable def vCol3TabReg :
    VerifiedRegion (fun z : ℕ × List ℕ => (z, (List.range (vColTabLen z)).map (vColTabWord 3 z))) :=
  VerifiedRegion.ofPlan vCol3Plan (compile_invariant_region(
    OwnedTabulate.tree (vColTabWord 3) vCol3KeepReg.plan vColTabLen vCol3KeepReg.code
      vCol3Tree vCol3Bound))

-- Scan 1: compute `(gMaxNum, bMaxNum)` over `n` vertices (retaining `(gL, bpL, bnL)` linearly!).
private abbrev VMaxState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
private def vMaxRem (s : VMaxState) : ℕ := s.1.1
private def vMaxDone (_ : VMaxState) : ℕ := 0
private def vMaxStep (s : VMaxState) : VMaxState :=
  let rem := s.1.1; let v := s.1.2.1; let gm := s.1.2.2.1; let bm := s.1.2.2.2
  let gv := s.2.1.getD v 0; let bp := s.2.2.1.getD v 0; let bn := s.2.2.2.getD v 0
  let gm' := if gm ≤ gv then gv else gm
  let b1 := if bm ≤ bp then bp else bm
  let bm' := if b1 ≤ bn then bn else b1
  ((rem - 1, v + 1, gm', bm'), s.2)

private noncomputable def vMaxStepReg : VerifiedRegion vMaxStep := verified_action(vMaxStep)
private noncomputable def vMaxProbe : CheckedProbe (Countdown.more vMaxRem vMaxDone) :=
  compile_checked_probe(Countdown.more vMaxRem vMaxDone)

private def vMaxBound : IterationBound (Kernel.call vMaxStep vMaxStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h1222, h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hgm, hbm, hg, hbp, hbn⟩ := hst
    have hgv : s.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hg hm)
    have hbpv : s.2.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hbp hm)
    have hbnv : s.2.2.2.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hbn hm)
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hgmv := SizeOK.nat_iff.mp hgm
    have hbmv := SizeOK.nat_iff.mp hbm
    refine ⟨hm, SizeOK.nat_iff.mpr (by unfold vMaxStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold vMaxStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold vMaxStep; dsimp only; split_ifs <;> omega),
      SizeOK.nat_iff.mpr (by unfold vMaxStep; dsimp only; split_ifs <;> omega),
      hg, hbp, hbn⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hgm, hbm, hg, hbp, hbn⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hgm.widen (by omega), hbm.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hg.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hbp.widen (by omega), hbn.widen (by omega)⟩⟩⟩

private instance : Growth vMaxRem := by unfold vMaxRem; infer_instance
private noncomputable def vMaxLoopReg :
    VerifiedRegion (Countdown.output vMaxRem vMaxDone vMaxStep) :=
  VerifiedRegion.countdown vMaxRem vMaxDone vMaxStep vMaxStepReg vMaxProbe (fun _ _ => rfl) vMaxBound

-- Scan 2: compute `wMaxNum`, `mPos`, and compacted active edges `(actTail, actHead, actWNum)`
-- (linearly retaining `raw` in `st.2.1`!).
private abbrev EScanState := (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
-- `((rem, e, cnt, wMax, n), (raw, actTail, actHead, actW))`
private def eScanRem (s : EScanState) : ℕ := s.1.1
private def eScanDone (_ : EScanState) : ℕ := 0
private def eScanStep (s : EScanState) : EScanState :=
  let rem := s.1.1; let e := s.1.2.1; let cnt := s.1.2.2.1; let wm := s.1.2.2.2.1; let n := s.1.2.2.2.2
  let raw := s.2.1; let atL := s.2.2.1; let ahL := s.2.2.2.1; let awL := s.2.2.2.2
  let o := 11 + 4 * n + 4 * e
  let u := raw.getD (o + 1) 0
  let v := raw.getD (o + 2) 0
  let w := raw.getD (o + 3) 0
  let wm' := if wm ≤ w then w else wm
  if 0 < w then
    ((rem - 1, e + 1, cnt + 1, wm', n), (raw, atL.set cnt u, ahL.set cnt v, awL.set cnt w))
  else
    ((rem - 1, e + 1, cnt, wm', n), (raw, atL, ahL, awL))

private noncomputable def eScanStepReg : VerifiedRegion eScanStep := verified_action(eScanStep)
private noncomputable def eScanProbe : CheckedProbe (Countdown.more eScanRem eScanDone) :=
  compile_checked_probe(Countdown.more eScanRem eScanDone)

private def eScanBound : IterationBound (Kernel.call eScanStep eScanStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, by simpa using h1221,
      h12221, h12222, h21, h221, h2221, h2222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, hcnt, hwm, hn, hraw, hat, hah, haw⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hcntv := SizeOK.nat_iff.mp hcnt
    have hwmv := SizeOK.nat_iff.mp hwm
    have hu : SizeOK m (s.2.1.getD (11 + 4 * s.1.2.2.2.2 + 4 * s.1.2.1 + 1) 0) := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.get hraw hm
    have hv : SizeOK m (s.2.1.getD (11 + 4 * s.1.2.2.2.2 + 4 * s.1.2.1 + 2) 0) := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.get hraw hm
    have hw : SizeOK m (s.2.1.getD (11 + 4 * s.1.2.2.2.2 + 4 * s.1.2.1 + 3) 0) := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.get hraw hm
    have hwv := SizeOK.nat_iff.mp hw
    unfold eScanStep; dsimp only
    by_cases hw0 : 0 < s.2.1.getD (11 + 4 * s.1.2.2.2.2 + 4 * s.1.2.1 + 3) 0
    · simp only [hw0, ↓reduceIte]
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by split_ifs <;> omega), hn, hraw,
        SizeOK.set hat hu, SizeOK.set hah hv, SizeOK.set haw hw⟩
    · simp only [hw0, ↓reduceIte]
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by split_ifs <;> omega), hn, hraw, hat, hah, haw⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, he, hcnt, hwm, hn, hraw, hat, hah, haw⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨he.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hcnt.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hwm.widen (by omega), hn.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hraw.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hat.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hah.widen (by omega), haw.widen (by omega)⟩⟩⟩⟩

private instance : Growth eScanRem := by unfold eScanRem; infer_instance
private noncomputable def eScanLoopReg :
    VerifiedRegion (Countdown.output eScanRem eScanDone eScanStep) :=
  VerifiedRegion.countdown eScanRem eScanDone eScanStep eScanStepReg eScanProbe
    (fun s _ => by unfold eScanStep eScanRem; dsimp only; split_ifs <;> rfl) eScanBound

private def natMax (a b : ℕ) : ℕ := if a ≤ b then b else a

private theorem natMax_eq (a b : ℕ) : natMax a b = max a b := by
  unfold natMax; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (Nat.le_of_not_ge h)).symm

private def computeScalars (n m mPos D_M D_b D_acc iters gMax wMax bMax : ℕ) :
    (SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) :=
  let W_max := natMax 1 (natMax gMax wMax)
  let Λ_num := gMax + 2 * m * wMax + 1
  let Q_r := 100 * n * Λ_num
  let q_z := 5 * D_acc * n * Λ_num
  let D_z := q_z * D_b
  let zCap := D_M * (2 * n * (bMax + 1) * D_M + 1) * D_z + 2
  let R_pub := 2 + n + m + D_M + D_b + D_acc + iters + gMax + wMax + bMax
  let M_box := natMax 12 (2 * (5 * n + mPos + 1) * W_max + 2)
  let U_mult := natMax (natMax M_box (32 * Λ_num))
    (natMax ((5 * n + mPos) * D_M) (natMax (2 * W_max) R_pub))
  let U := 16 * D_M * Q_r * U_mult
  let eps := D_M * Q_r * U_mult
  let uOverDM := 16 * Q_r * U_mult
  let uOverQr := 16 * D_M * U_mult
  (((n, m, mPos), (D_M, D_b, D_acc)),
   (iters, Q_r, q_z, D_z, zCap),
   ((U, eps, M_box), (uOverDM, uOverQr)))

/-- Pure preprocessing function `raw ↦ SDDPreproc`. -/
def sddPreprocess (C_tape d_tape : ℕ) (raw : List ℕ) : SDDPreproc :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let D_M := raw.getD 5 0
  let D_b := raw.getD 6 0
  let D_acc := raw.getD 7 0
  let iters := raw.getD 8 0
  let gL := (List.range n).map (vColWord 1 raw)
  let bpL := (List.range n).map (vColWord 2 raw)
  let bnL := (List.range n).map (vColWord 3 raw)
  let vst := Countdown.output vMaxRem vMaxDone vMaxStep ((n, 0, 0, 0), (gL, bpL, bnL))
  let gMax := vst.1.2.2.1
  let bMax := vst.1.2.2.2
  let zM := List.replicate m 0
  let est := Countdown.output eScanRem eScanDone eScanStep ((m, 0, 0, 0, n), (raw, zM, zM, zM))
  let mPos := est.1.2.2.1
  let wMax := est.1.2.2.2.1
  let sc := computeScalars n m mPos D_M D_b D_acc iters gMax wMax bMax
  let U := sc.2.2.1.1
  let ell := Nat.clog 2 (12 * U) + 1
  let sliceLen := C_tape * (450 * (n + mPos + 1)) * ell ^ d_tape
  ((sc.1, ((sc.2.1.1, sc.2.1.2.1, sc.2.1.2.2.1), (sc.2.1.2.2.2.1, sc.2.1.2.2.2.2, sliceLen)), sc.2.2),
   ((gL, bpL, bnL), (est.2.2.1, est.2.2.2.1, est.2.2.2.2)))

private theorem vMaxStep_preserves_lists (k : ℕ) (s : VMaxState) :
    (Countdown.run vMaxDone vMaxStep k s).2 = s.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, vMaxDone, ↓reduceIte]
    exact ih (vMaxStep s)

private theorem eScanStep_preserves_raw (k : ℕ) (s : EScanState) :
    (Countdown.run eScanDone eScanStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, eScanDone, ↓reduceIte]
    have h := ih (eScanStep s)
    have hr : (eScanStep s).2.1 = s.2.1 := by unfold eScanStep; dsimp only; split_ifs <;> rfl
    rw [h, hr]

private def preStep2 (z : ((ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ)) : VMaxState × List ℕ :=
  let raw := z.1.1.2; let bnL := z.1.2; let gL := z.2.1; let bpL := z.2.2
  (((z.1.1.1, 0, 0, 0), (gL, bpL, bnL)), raw)

private def preStep3 (z : VMaxState × List ℕ) :
    ℕ × (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) :=
  (z.2.getD 4 0, (z.1.1.2.2.1, z.1.1.2.2.2, z.2, z.1.2.1, z.1.2.2.1, z.1.2.2.2))

private def preStep4 (z : List ℕ × (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) :
    ℕ × (List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) :=
  (z.2.2.2.1.getD 4 0, (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2))

private def preStep5 (z : List ℕ × (List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) :
    ℕ × (List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) :=
  (z.2.2.2.2.1.getD 4 0,
   (z.2.1, z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))

private def preStep6 (z : List ℕ × (List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) :
    EScanState × (ℕ × ℕ × List ℕ × List ℕ × List ℕ) :=
  let raw := z.2.2.2.2.2.1
  let n := raw.getD 3 0; let m := raw.getD 4 0
  (((m, 0, 0, 0, n), (raw, z.2.1, z.2.2.1, z.1)),
   (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2))

private def preStep7 (z : EScanState × (ℕ × ℕ × List ℕ × List ℕ × List ℕ)) :
    ℕ × ((SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) × SDDPreArrs) :=
  let raw := z.1.2.1
  let n := raw.getD 3 0; let m := raw.getD 4 0
  let D_M := raw.getD 5 0; let D_b := raw.getD 6 0
  let D_acc := raw.getD 7 0; let iters := raw.getD 8 0
  let mPos := z.1.1.2.2.1; let wMax := z.1.1.2.2.2.1
  let gMax := z.2.1; let bMax := z.2.2.1
  let sc := computeScalars n m mPos D_M D_b D_acc iters gMax wMax bMax
  (12 * sc.2.2.1.1, (sc, ((z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2),
    (z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2))))

private def preStep8 (z : ℕ × ((SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) × SDDPreArrs)) :
    ℕ × ((SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) × SDDPreArrs) :=
  (z.1 + 1, z.2)

private def preStep9a
    (z : ℕ × ((SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) × SDDPreArrs)) :
    ℕ × ((SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) × SDDPreArrs) :=
  let sc := z.2.1
  let n := sc.1.1.1; let mPos := sc.1.1.2.2
  (450 * (n + mPos + 1) * z.1, z.2)

private def preStep9b
    (z : ℕ × ((SDDHead × (ℕ × ℕ × ℕ × ℕ × ℕ) × SDDStepPar) × SDDPreArrs)) : SDDPreproc :=
  let sc := z.2.1; let arrs := z.2.2
  ((sc.1, ((sc.2.1.1, sc.2.1.2.1, sc.2.1.2.2.1), (sc.2.1.2.2.2.1, sc.2.1.2.2.2.2, z.1)), sc.2.2),
   arrs)

/-- Compiled `O(n + m + log(12 U) + d_tape + C_tape + 1)` region computing `sddPreprocess`. -/
noncomputable def sddPreprocessRegion (C_tape d_tape : ℕ) :
    VerifiedRegion (sddPreprocess C_tape d_tape) :=
  (verified_action(fun raw : List ℕ => (raw.getD 3 0, raw))
      |>.thenDo vCol1TabReg
      |>.thenDo (vCol2TabReg.first (List ℕ))
      |>.thenDo (verified_action(fun z : ((ℕ × List ℕ) × List ℕ) × List ℕ =>
        (z.1.1, (z.2, z.1.2))))
      |>.thenDo (vCol3TabReg.first (List ℕ × List ℕ))
      |>.thenDo (verified_action(preStep2))
      |>.thenDo (vMaxLoopReg.first (List ℕ))
      |>.thenDo (verified_action(preStep3))
      |>.thenDo (zeroNatListRegion.first _)
      |>.thenDo (verified_action(preStep4))
      |>.thenDo (zeroNatListRegion.first _)
      |>.thenDo (verified_action(preStep5))
      |>.thenDo (zeroNatListRegion.first _)
      |>.thenDo (verified_action(preStep6))
      |>.thenDo (eScanLoopReg.first _)
      |>.thenDo (verified_action(preStep7))
      |>.thenDo (ceilLogRegion.first _)
      |>.thenDo (verified_action(preStep8))
      |>.thenDo ((VerifiedRegion.fixedPower d_tape).first _)
      |>.thenDo (verified_action(preStep9a))
      |>.thenDo ((VerifiedRegion.fixedScale C_tape).first _)
      |>.thenDo (verified_action(preStep9b)))
      |>.congr (fun raw => by
        dsimp only [sddPreprocess, preStep2, preStep3, preStep4, preStep5, preStep6, preStep7,
          preStep8, preStep9a, preStep9b, vColTabLen, Countdown.output, vMaxRem, eScanRem]
        have hvl := vMaxStep_preserves_lists (raw.getD 3 0)
          ((raw.getD 3 0, 0, 0, 0),
           ((List.range (raw.getD 3 0)).map (vColWord 1 raw),
            (List.range (raw.getD 3 0)).map (vColWord 2 raw),
            (List.range (raw.getD 3 0)).map (vColWord 3 raw)))
        have hel := eScanStep_preserves_raw (raw.getD 4 0)
          ((raw.getD 4 0, 0, 0, 0, raw.getD 3 0),
           (raw, List.replicate (raw.getD 4 0) 0,
            List.replicate (raw.getD 4 0) 0, List.replicate (raw.getD 4 0) 0))
        have hw1 : vColTabWord 1 (raw.getD 3 0, raw) = vColWord 1 raw := rfl
        have hw2 : vColTabWord 2 (raw.getD 3 0, raw) = vColWord 2 raw := rfl
        have hw3 : vColTabWord 3 (raw.getD 3 0, raw) = vColWord 3 raw := rfl
        have hcs1 : ∀ a b c d e f g h i j, (computeScalars a b c d e f g h i j).1.1.1 = a :=
          fun _ _ _ _ _ _ _ _ _ _ => rfl
        have hcs2 : ∀ a b c d e f g h i j, (computeScalars a b c d e f g h i j).1.1.2.2 = c :=
          fun _ _ _ _ _ _ _ _ _ _ => rfl
        rw [hw1, hw2, hw3, hel, hvl, ← Nat.mul_assoc]
        dsimp only
        rw [hcs1, hcs2])

private theorem vCol1TabReg_cost (z : ℕ × List ℕ) :
    vCol1TabReg.plan.cost z = 6 * z.1 + 4 :=
  ownedTabulate_action_cost vColTabLen (vColTabWord 1) vCol1KeepReg.plan (fun _ => rfl) z

private theorem vCol2TabReg_cost (z : ℕ × List ℕ) :
    vCol2TabReg.plan.cost z = 6 * z.1 + 4 :=
  ownedTabulate_action_cost vColTabLen (vColTabWord 2) vCol2KeepReg.plan (fun _ => rfl) z

private theorem vCol3TabReg_cost (z : ℕ × List ℕ) :
    vCol3TabReg.plan.cost z = 6 * z.1 + 4 :=
  ownedTabulate_action_cost vColTabLen (vColTabWord 3) vCol3KeepReg.plan (fun _ => rfl) z

private theorem vMaxLoopReg_cost (s : VMaxState) :
    vMaxLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one vMaxDone vMaxStep s.1.1 s

private theorem eScanLoopReg_cost (s : EScanState) :
    eScanLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one eScanDone eScanStep s.1.1 s

private theorem ceilLogRegion_cost (n : ℕ) :
    ceilLogRegion.plan.cost n = 2 * n.log2 + 6 := rfl

theorem sddPreprocessRegion_cost (C_tape d_tape : ℕ) (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let p := sddPreprocess C_tape d_tape raw
    (sddPreprocessRegion C_tape d_tape).plan.cost raw ≤
      24 * n + 24 * m + 2 * (12 * p.1.2.2.1.1).log2 + d_tape + C_tape + 90 := by
  intro n m p
  dsimp only [sddPreprocessRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  rw [vCol1TabReg_cost, vCol2TabReg_cost, vCol3TabReg_cost]
  have h4 := vMaxLoopReg_cost
    (preStep2 (((n, raw), (List.range n).map (vColTabWord 3 (n, raw))),
      ((List.range n).map (vColTabWord 1 (n, raw)),
       (List.range n).map (vColTabWord 2 (n, raw))))).1
  dsimp only [preStep2, vColTabLen] at h4 ⊢
  have hw1 : vColTabWord 1 (n, raw) = vColWord 1 raw := rfl
  have hw2 : vColTabWord 2 (n, raw) = vColWord 2 raw := rfl
  have hw3 : vColTabWord 3 (n, raw) = vColWord 3 raw := rfl
  rw [hw1, hw2, hw3] at h4 ⊢
  have hzm := zeroNatListRegion_cost m
  set vst := Countdown.output vMaxRem vMaxDone vMaxStep
    ((n, 0, 0, 0), ((List.range n).map (vColWord 1 raw), (List.range n).map (vColWord 2 raw),
      (List.range n).map (vColWord 3 raw)))
  have hvl : vst.2 = ((List.range n).map (vColWord 1 raw), (List.range n).map (vColWord 2 raw),
      (List.range n).map (vColWord 3 raw)) :=
    vMaxStep_preserves_lists n _
  have h5 := eScanLoopReg_cost ((m, 0, 0, 0, n),
    (raw, List.replicate m 0, List.replicate m 0, List.replicate m 0))
  dsimp only [preStep3, preStep4, preStep5, preStep6, preStep7, preStep8, preStep9a, preStep9b] at ⊢
  set est := Countdown.output eScanRem eScanDone eScanStep
    ((m, 0, 0, 0, n), (raw, List.replicate m 0, List.replicate m 0, List.replicate m 0))
  have hel : est.2.1 = raw := eScanStep_preserves_raw m _
  rw [hel]
  rw [ceilLogRegion_cost, fixedPower_cost]
  have hsc := fixedScale_cost_le C_tape
    (450 * ((computeScalars n m est.1.2.2.1 (raw.getD 5 0) (raw.getD 6 0) (raw.getD 7 0)
        (raw.getD 8 0) vst.1.2.2.1 est.1.2.2.2.1 vst.1.2.2.2).1.1.1 +
      (computeScalars n m est.1.2.2.1 (raw.getD 5 0) (raw.getD 6 0) (raw.getD 7 0)
        (raw.getD 8 0) vst.1.2.2.1 est.1.2.2.2.1 vst.1.2.2.2).1.1.2.2 + 1) *
      (Nat.clog 2 (12 * (computeScalars n m est.1.2.2.1 (raw.getD 5 0) (raw.getD 6 0)
        (raw.getD 7 0) (raw.getD 8 0) vst.1.2.2.1 est.1.2.2.2.1 vst.1.2.2.2).2.2.1.1) + 1) ^ d_tape)
  have hU_eq : (computeScalars n m est.1.2.2.1 (raw.getD 5 0) (raw.getD 6 0) (raw.getD 7 0)
      (raw.getD 8 0) vst.1.2.2.1 est.1.2.2.2.1 vst.1.2.2.2).2.2.1.1 = p.1.2.2.1.1 := rfl
  rw [hU_eq] at hsc ⊢
  dsimp only [n, m] at h4 h5 hzm hsc ⊢
  omega

private theorem vMax_spec (I : SDDInstance) (gL bpL bnL : List ℕ)
    (hg : ∀ v : Fin I.n, gL.getD v.val 0 = I.gNum v)
    (hbp : ∀ v : Fin I.n, bpL.getD v.val 0 = I.bPos v)
    (hbn : ∀ v : Fin I.n, bnL.getD v.val 0 = I.bNeg v) :
    ∀ (rem v gm bm : ℕ), v + rem = I.n →
      gm = (Finset.univ.filter fun u : Fin I.n => u.val < v).sup I.gNum →
      bm = (Finset.univ.filter fun u : Fin I.n => u.val < v).sup (fun u => max (I.bPos u) (I.bNeg u)) →
      let fin := Countdown.run vMaxDone vMaxStep rem ((rem, v, gm, bm), (gL, bpL, bnL))
      fin.1.2.2.1 = I.gMaxNum ∧ fin.1.2.2.2 = I.bMaxNum := by
  intro rem
  induction rem with
  | zero =>
    intro v gm bm hsum hgm hbm
    have hfilt : (Finset.univ.filter fun u : Fin I.n => u.val < v) = Finset.univ := by
      ext u; simp [u.isLt, show v = I.n by omega]
    rw [hfilt] at hgm hbm
    exact ⟨hgm, hbm⟩
  | succ rem ih =>
    intro v gm bm hsum hgm hbm
    simp only [Countdown.run, vMaxDone, ↓reduceIte, vMaxStep]
    have hvlt : v < I.n := by omega
    let fv : Fin I.n := ⟨v, hvlt⟩
    have hset : (Finset.univ.filter fun u : Fin I.n => u.val < v + 1) =
        insert fv (Finset.univ.filter fun u : Fin I.n => u.val < v) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h) <;> [exact Nat.lt_succ_self v; exact Nat.lt_succ_of_lt h]
    apply ih (v + 1) _ _ (by omega)
    · rw [hset, Finset.sup_insert, ← hgm, hg fv, Nat.max_comm]
      split_ifs with h <;> [exact (max_eq_right h).symm; exact (max_eq_left (by omega)).symm]
    · rw [hset, Finset.sup_insert, ← hbm, hbp fv, hbn fv]
      split_ifs <;> omega

private theorem eScan_spec (I : SDDInstance) :
    let raw := Formalgo.Code.encode (Value := ℕ) I.sections
    ∀ (rem e cnt wm : ℕ) (atL ahL awL : List ℕ),
      e + rem = I.m →
      atL.length = I.m → ahL.length = I.m → awL.length = I.m →
      let pref := ((List.finRange I.m).take e).filter fun e' => decide (0 < I.wNum e')
      cnt = pref.length →
      wm = (Finset.univ.filter fun e' : Fin I.m => e'.val < e).sup I.wNum →
      (∀ (j : ℕ) (hj : j < pref.length),
        atL.getD j 0 = (I.tail (pref[j]'hj)).val ∧
        ahL.getD j 0 = (I.head (pref[j]'hj)).val ∧
        awL.getD j 0 = I.wNum (pref[j]'hj)) →
      let fin := Countdown.run eScanDone eScanStep rem ((rem, e, cnt, wm, I.n), (raw, atL, ahL, awL))
      fin.1.2.2.1 = I.mPos ∧ fin.1.2.2.2.1 = I.wMaxNum ∧
      (∀ k : Fin I.mPos,
        fin.2.2.1.getD k.val 0 = (I.actTail k).val ∧
        fin.2.2.2.1.getD k.val 0 = (I.actHead k).val ∧
        fin.2.2.2.2.getD k.val 0 = I.actWNum k) := by
  intro raw rem
  induction rem with
  | zero =>
    intro e cnt wm atL ahL awL hsum _ _ _ pref hcnt hwm hat
    have he : e = I.m := by omega
    subst he
    have htake : (List.finRange I.m).take I.m = List.finRange I.m :=
      List.take_of_length_le (by simp)
    have hfilt : (Finset.univ.filter fun e' : Fin I.m => e'.val < I.m) = Finset.univ := by
      ext e'; simp
    dsimp only [pref] at hcnt hat
    rw [htake] at hcnt hat
    rw [hfilt] at hwm
    refine ⟨hcnt, hwm, fun k => hat k.val k.isLt⟩
  | succ rem ih =>
    intro e cnt wm atL ahL awL hsum hlat hlah hlaw pref hcnt hwm hat
    have helt : e < I.m := by omega
    let fe : Fin I.m := ⟨e, helt⟩
    have hedge := I.edge_getD fe
    dsimp only at hedge
    have htake_succ : (List.finRange I.m).take (e + 1) = (List.finRange I.m).take e ++ [fe] := by
      rw [List.take_succ_eq_append_getElem (by simp [helt])]
      simp [fe]
    have hset : (Finset.univ.filter fun e' : Fin I.m => e'.val < e + 1) =
        insert fe (Finset.univ.filter fun e' : Fin I.m => e'.val < e) := by
      ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h) <;> [exact Nat.lt_succ_self e; exact Nat.lt_succ_of_lt h]
    dsimp only [pref] at hcnt hat
    have hcnt_le : cnt ≤ e := by
      rw [hcnt]
      exact (List.length_filter_le _ _).trans (by simp)
    simp only [Countdown.run, eScanDone, ↓reduceIte, eScanStep]
    rw [hedge.1, hedge.2.1, hedge.2.2, Nat.add_sub_cancel]
    by_cases hwpos : 0 < I.wNum fe
    · rw [if_pos hwpos]
      apply ih (e + 1) (cnt + 1) _ _ _ _ (by omega)
        (by simp [hlat]) (by simp [hlah]) (by simp [hlaw])
      · rw [htake_succ, List.filter_append, List.filter_cons, decide_eq_true hwpos]
        simp [hcnt]
      · rw [hset, Finset.sup_insert, ← hwm, Nat.max_comm]
        split_ifs with h <;> [exact (max_eq_right h).symm; exact (max_eq_left (by omega)).symm]
      · intro j hj
        have hpref_eq : ((List.finRange I.m).take (e + 1)).filter (fun e' => decide (0 < I.wNum e')) =
            ((List.finRange I.m).take e).filter (fun e' => decide (0 < I.wNum e')) ++ [fe] := by
          rw [htake_succ, List.filter_append, List.filter_cons, decide_eq_true hwpos]; simp
        by_cases hjlt : j < cnt
        · have hj1 : j < (((List.finRange I.m).take e).filter fun e' => decide (0 < I.wNum e')).length := by
            omega
          have hget : (((List.finRange I.m).take (e + 1)).filter fun e' => decide (0 < I.wNum e'))[j]'hj =
              (((List.finRange I.m).take e).filter fun e' => decide (0 < I.wNum e'))[j]'hj1 := by
            simp only [hpref_eq, List.getElem_append_left hj1]
          rw [hget]
          have hne : j ≠ cnt := by omega
          have hs1 : (atL.set cnt (I.tail fe).val).getD j 0 = atL.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), ← List.getD_eq_getElem?_getD]
          have hs2 : (ahL.set cnt (I.head fe).val).getD j 0 = ahL.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), ← List.getD_eq_getElem?_getD]
          have hs3 : (awL.set cnt (I.wNum fe)).getD j 0 = awL.getD j 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), ← List.getD_eq_getElem?_getD]
          rw [hs1, hs2, hs3]
          exact hat j hj1
        · have hjeq : j = cnt := by
            rw [hpref_eq, List.length_append, List.length_singleton] at hj; omega
          subst j
          have hget : (((List.finRange I.m).take (e + 1)).filter fun e' => decide (0 < I.wNum e'))[cnt]'hj = fe := by
            simp only [hpref_eq]
            rw [List.getElem_append_right (by omega)]
            simp [hcnt]
          rw [hget]
          have hltm : cnt < I.m := by omega
          refine ⟨?_, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ (by simp [hlat, hltm]), List.getElem_set_self]
          · rw [List.getD_eq_getElem _ _ (by simp [hlah, hltm]), List.getElem_set_self]
          · rw [List.getD_eq_getElem _ _ (by simp [hlaw, hltm]), List.getElem_set_self]
    · rw [if_neg hwpos]
      apply ih (e + 1) cnt _ _ _ _ (by omega) hlat hlah hlaw
      · rw [htake_succ, List.filter_append, List.filter_cons, decide_eq_false hwpos]
        simp [hcnt]
      · rw [hset, Finset.sup_insert, ← hwm, Nat.max_comm]
        split_ifs with h <;> [exact (max_eq_right h).symm; exact (max_eq_left (by omega)).symm]
      · intro j hj
        have hpref_eq : ((List.finRange I.m).take (e + 1)).filter (fun e' => decide (0 < I.wNum e')) =
            ((List.finRange I.m).take e).filter (fun e' => decide (0 < I.wNum e')) := by
          rw [htake_succ, List.filter_append, List.filter_cons, decide_eq_false hwpos]; simp
        have hj1 : j < (((List.finRange I.m).take e).filter fun e' => decide (0 < I.wNum e')).length := by
          rwa [← hpref_eq]
        have hget : (((List.finRange I.m).take (e + 1)).filter fun e' => decide (0 < I.wNum e'))[j]'hj =
            (((List.finRange I.m).take e).filter fun e' => decide (0 < I.wNum e'))[j]'hj1 := by
          simp only [hpref_eq]
        rw [hget]
        exact hat j hj1

/-- Exact preprocessing correctness on `Code.encode I.sections`. -/
theorem sddPreprocess_spec (C_tape d_tape : ℕ) (I : SDDInstance) :
    SDDPreprocSpec C_tape d_tape I
      (sddPreprocess C_tape d_tape (Formalgo.Code.encode (Value := ℕ) I.sections)) := by
  set raw := Formalgo.Code.encode (Value := ℕ) I.sections
  have hhdr := I.header_getD
  dsimp only at hhdr
  have hgL : ∀ v : Fin I.n, ((List.range I.n).map (vColWord 1 raw)).getD v.val 0 = I.gNum v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    exact (I.vertex_getD v).1
  have hbpL : ∀ v : Fin I.n, ((List.range I.n).map (vColWord 2 raw)).getD v.val 0 = I.bPos v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    exact (I.vertex_getD v).2.1
  have hbnL : ∀ v : Fin I.n, ((List.range I.n).map (vColWord 3 raw)).getD v.val 0 = I.bNeg v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    exact (I.vertex_getD v).2.2
  have hvm := vMax_spec I _ _ _ hgL hbpL hbnL I.n 0 0 0 (by omega) (by simp) (by simp)
  have hem := eScan_spec I I.m 0 0 0 (List.replicate I.m 0) (List.replicate I.m 0) (List.replicate I.m 0)
    (by omega) (by simp) (by simp) (by simp) (by simp) (by simp) (fun j hj => by simp at hj)
  unfold sddPreprocess
  dsimp only [Countdown.output, vMaxRem, eScanRem]
  rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2]
  rw [hvm.1, hvm.2, hem.1, hem.2.1]
  have hsc : computeScalars I.n I.m I.mPos I.D_M I.D_b I.D_acc I.iters I.gMaxNum I.wMaxNum I.bMaxNum =
      (((I.n, I.m, I.mPos), (I.D_M, I.D_b, I.D_acc)),
       (I.iters, I.Q_r, I.q_z, I.D_z, I.zCap),
       ((I.stepU, I.stepEps, I.stepMBox), (I.stepUOverDM, I.stepUOverQr))) := by
    unfold computeScalars SDDInstance.stepU SDDInstance.stepEps SDDInstance.stepUOverDM
      SDDInstance.stepUOverQr SDDInstance.stepUMult SDDInstance.stepMBox
      SDDInstance.zCap SDDInstance.D_z SDDInstance.q_z SDDInstance.Q_r
      SDDInstance.Λ_num SDDInstance.W_max SDDInstance.R
    simp only [natMax_eq]
  rw [hsc]
  exact
    { n_eq := rfl, m_eq := rfl, mPos_eq := rfl, DM_eq := rfl, Db_eq := rfl, Dacc_eq := rfl
      iters_eq := rfl, Qr_eq := rfl, qz_eq := rfl, Dz_eq := rfl, zCap_eq := rfl, sliceLen_eq := rfl
      U_eq := rfl, eps_eq := rfl, MBox_eq := rfl, uOverDM_eq := rfl, uOverQr_eq := rfl
      gLen := by simp, bpLen := by simp, bnLen := by simp
      gAt := hgL, bpAt := hbpL, bnAt := hbnL
      atAt := fun k => (hem.2.2 k).1
      ahAt := fun k => (hem.2.2 k).2.1
      awAt := fun k => (hem.2.2 k).2.2 }

/-! ## 3. Exact Integer Residual `sddResidualKeepRegion` (`O(n + m⁺ + 1)`) -/

private abbrev ResInitIn := SDDPreproc × List ℕ × List ℕ
private def resInitPosWord (x : ResInitIn) (v : ℕ) : ℕ :=
  let D_M := x.1.1.1.2.1; let q_z := x.1.1.2.1.1.2.2
  let gL := x.1.2.1.1; let bpL := x.1.2.1.2.1; let zNeg := x.2.2
  bpL.getD v 0 * (D_M * q_z) + gL.getD v 0 * zNeg.getD v 0
private def resInitNegWord (x : ResInitIn) (v : ℕ) : ℕ :=
  let D_M := x.1.1.1.2.1; let q_z := x.1.1.2.1.1.2.2
  let gL := x.1.2.1.1; let bnL := x.1.2.1.2.2; let zPos := x.2.1
  bnL.getD v 0 * (D_M * q_z) + gL.getD v 0 * zPos.getD v 0
private def resInitLen (x : ResInitIn) : ℕ := x.1.1.1.1.1

private def resInitPosKeepFn (z : ResInitIn × ℕ) : (ResInitIn × ℕ) × ℕ := (z, resInitPosWord z.1 z.2)
private def resInitNegKeepFn (z : ResInitIn × ℕ) : (ResInitIn × ℕ) × ℕ := (z, resInitNegWord z.1 z.2)

private noncomputable def resInitPosKeepReg :
    VerifiedRegion (fun z : ResInitIn × ℕ => (z, resInitPosWord z.1 z.2)) :=
  (verified_action(resInitPosKeepFn)).congr (fun _ => rfl)
private noncomputable def resInitNegKeepReg :
    VerifiedRegion (fun z : ResInitIn × ℕ => (z, resInitNegWord z.1 z.2)) :=
  (verified_action(resInitNegKeepFn)).congr (fun _ => rfl)

private noncomputable def resInitPosTree : InvariantProgram resInitPosKeepReg.plan.kernel := .infer _
private noncomputable def resInitNegTree : InvariantProgram resInitNegKeepReg.plan.kernel := .infer _
private noncomputable def resInitPosBound : OutputBound (fun z : ResInitIn × ℕ => (z, resInitPosWord z.1 z.2)) :=
  Classical.choice (resInitPosKeepReg.code.outputBound (ht := resInitPosKeepReg.growth) resInitPosKeepReg.plan.correct)
private noncomputable def resInitNegBound : OutputBound (fun z : ResInitIn × ℕ => (z, resInitNegWord z.1 z.2)) :=
  Classical.choice (resInitNegKeepReg.code.outputBound (ht := resInitNegKeepReg.growth) resInitNegKeepReg.plan.correct)

private noncomputable def resInitPosPlan :
    Algorithm (fun x : ResInitIn => (x, (List.range (resInitLen x)).map (resInitPosWord x))) :=
  OwnedTabulate.plan resInitPosWord resInitPosKeepReg.plan resInitLen
private noncomputable def resInitNegPlan :
    Algorithm (fun x : ResInitIn => (x, (List.range (resInitLen x)).map (resInitNegWord x))) :=
  OwnedTabulate.plan resInitNegWord resInitNegKeepReg.plan resInitLen

private instance : Growth resInitPosPlan.cost := by
  letI := resInitPosKeepReg.growth
  change Growth (fun x : ResInitIn =>
    resInitLen x + 1 + OwnedTabulate.traverseWork resInitPosWord resInitPosKeepReg.plan resInitLen x)
  unfold OwnedTabulate.traverseWork resInitLen; infer_instance
private instance : Growth resInitNegPlan.cost := by
  letI := resInitNegKeepReg.growth
  change Growth (fun x : ResInitIn =>
    resInitLen x + 1 + OwnedTabulate.traverseWork resInitNegWord resInitNegKeepReg.plan resInitLen x)
  unfold OwnedTabulate.traverseWork resInitLen; infer_instance

private noncomputable def resInitPosTabReg :
    VerifiedRegion (fun x : ResInitIn => (x, (List.range (resInitLen x)).map (resInitPosWord x))) :=
  VerifiedRegion.ofPlan resInitPosPlan (compile_invariant_region(
    OwnedTabulate.tree resInitPosWord resInitPosKeepReg.plan resInitLen
      resInitPosKeepReg.code resInitPosTree resInitPosBound))
private noncomputable def resInitNegTabReg :
    VerifiedRegion (fun x : ResInitIn => (x, (List.range (resInitLen x)).map (resInitNegWord x))) :=
  VerifiedRegion.ofPlan resInitNegPlan (compile_invariant_region(
    OwnedTabulate.tree resInitNegWord resInitNegKeepReg.plan resInitLen
      resInitNegKeepReg.code resInitNegTree resInitNegBound))

private abbrev ResEdgeState :=
  (ℕ × ℕ) × (List ℕ × List ℕ) × ((List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ))
private def resEdgeRem (s : ResEdgeState) : ℕ := s.1.1
private def resEdgeDone (_ : ResEdgeState) : ℕ := 0
private def resEdgeStep (s : ResEdgeState) : ResEdgeState :=
  let rem := s.1.1; let k := s.1.2
  let rPos := s.2.1.1; let rNeg := s.2.1.2
  let zPos := s.2.2.1.1; let zNeg := s.2.2.1.2
  let atL := s.2.2.2.1; let ahL := s.2.2.2.2.1; let awL := s.2.2.2.2.2
  let u := atL.getD k 0; let v := ahL.getD k 0; let w := awL.getD k 0
  if u = v then
    ((rem - 1, k + 1), (rPos, rNeg), s.2.2)
  else
    let a := w * (zNeg.getD u 0 + zPos.getD v 0)
    let b := w * (zPos.getD u 0 + zNeg.getD v 0)
    let rPos' := (rPos.set u (rPos.getD u 0 + a)).set v (rPos.getD v 0 + b)
    let rNeg' := (rNeg.set u (rNeg.getD u 0 + b)).set v (rNeg.getD v 0 + a)
    ((rem - 1, k + 1), (rPos', rNeg'), s.2.2)

private theorem resEdgeStep_preserves_ro (k : ℕ) (s : ResEdgeState) :
    (Countdown.run resEdgeDone resEdgeStep k s).2.2 = s.2.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, resEdgeDone, ↓reduceIte]
    have h := ih (resEdgeStep s)
    have hr : (resEdgeStep s).2.2 = s.2.2 := by unfold resEdgeStep; dsimp only; split_ifs <;> rfl
    rw [h, hr]

private noncomputable def resEdgeStepReg : VerifiedRegion resEdgeStep := verified_action(resEdgeStep)
private noncomputable def resEdgeProbe : CheckedProbe (Countdown.more resEdgeRem resEdgeDone) :=
  compile_checked_probe(Countdown.more resEdgeRem resEdgeDone)

private def resEdgeBound : IterationBound (Kernel.call resEdgeStep resEdgeStepReg.plan.cost) where
  cap := quadLinEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2 ∧
      SizeOK (m + 2 * m * m * k) s.2.1.1 ∧ SizeOK (m + 2 * m * m * k) s.2.1.2 ∧
      SizeOK m s.2.2.1.1 ∧ SizeOK m s.2.2.1.2 ∧
      SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2211, h2212⟩ := SizeOK.pair_iff.mp h221
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h12, by simpa using h211, by simpa using h212,
      h2211, h2212, h2221, h22221, h22222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hk, hrp, hrn, hzp, hzn, hat, hah, haw⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hkv := SizeOK.nat_iff.mp hk
    have hbound : m + 2 * m * m * k + 2 * m * m = m + 2 * m * m * (k + 1) := by ring
    unfold resEdgeStep; dsimp only
    split_ifs with huv
    · exact ⟨hm, SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega),
        hrp.widen (by rw [← hbound]; omega), hrn.widen (by rw [← hbound]; omega),
        hzp, hzn, hat, hah, haw⟩
    · have hwlt : s.2.2.2.2.2.getD s.1.2 0 < m := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get haw hm)
      have hzpu : s.2.2.1.1.getD (s.2.2.2.1.getD s.1.2 0) 0 < m := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hzp hm)
      have hzpv : s.2.2.1.1.getD (s.2.2.2.2.1.getD s.1.2 0) 0 < m := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hzp hm)
      have hznu : s.2.2.1.2.getD (s.2.2.2.1.getD s.1.2 0) 0 < m := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hzn hm)
      have hznv : s.2.2.1.2.getD (s.2.2.2.2.1.getD s.1.2 0) 0 < m := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hzn hm)
      have hBpos : 0 < m + 2 * m * m * k := by omega
      have hrpu : s.2.1.1.getD (s.2.2.2.1.getD s.1.2 0) 0 < m + 2 * m * m * k := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrp hBpos)
      have hrpv : s.2.1.1.getD (s.2.2.2.2.1.getD s.1.2 0) 0 < m + 2 * m * m * k := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrp hBpos)
      have hrnu : s.2.1.2.getD (s.2.2.2.1.getD s.1.2 0) 0 < m + 2 * m * m * k := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrn hBpos)
      have hrnv : s.2.1.2.getD (s.2.2.2.2.1.getD s.1.2 0) 0 < m + 2 * m * m * k := by
        rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrn hBpos)
      have ha_le : s.2.2.2.2.2.getD s.1.2 0 *
          (s.2.2.1.2.getD (s.2.2.2.1.getD s.1.2 0) 0 + s.2.2.1.1.getD (s.2.2.2.2.1.getD s.1.2 0) 0) ≤
          2 * m * m := by nlinarith
      have hb_le : s.2.2.2.2.2.getD s.1.2 0 *
          (s.2.2.1.1.getD (s.2.2.2.1.getD s.1.2 0) 0 + s.2.2.1.2.getD (s.2.2.2.2.1.getD s.1.2 0) 0) ≤
          2 * m * m := by nlinarith
      have hle_b : m + 2 * m * m * k ≤ m + 2 * m * m * (k + 1) := by rw [← hbound]; omega
      have hrp' := hrp.widen hle_b
      have hrn' := hrn.widen hle_b
      refine ⟨hm, SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.set (SizeOK.set hrp' (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)))
          (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)),
        SizeOK.set (SizeOK.set hrn' (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)))
          (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)),
        hzp, hzn, hat, hah, haw⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hk, hrp, hrn, hzp, hzn, hat, hah, haw⟩ := hst
    change SizeOK (m + 2 * m * m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), hk.widen (by omega)⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hrp.widen (by omega), hrn.widen (by omega)⟩,
         SizeOK.pair_iff.mpr
          ⟨SizeOK.pair_iff.mpr ⟨hzp.widen (by omega), hzn.widen (by omega)⟩,
           SizeOK.pair_iff.mpr ⟨hat.widen (by omega),
             SizeOK.pair_iff.mpr ⟨hah.widen (by omega), haw.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth resEdgeRem := by unfold resEdgeRem; infer_instance
private noncomputable def resEdgeLoopReg :
    VerifiedRegion (Countdown.output resEdgeRem resEdgeDone resEdgeStep) :=
  VerifiedRegion.countdown resEdgeRem resEdgeDone resEdgeStep resEdgeStepReg resEdgeProbe
    (fun s _ => by unfold resEdgeStep resEdgeRem; dsimp only; split_ifs <;> rfl) resEdgeBound

private abbrev ResCancelState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def resCancelRem (s : ResCancelState) : ℕ := s.1.1
private def resCancelDone (_ : ResCancelState) : ℕ := 0
private def resCancelStep (s : ResCancelState) : ResCancelState :=
  let rem := s.1.1; let v := s.1.2.1; let rMax := s.1.2.2
  let rPos := s.2.1; let rNeg := s.2.2
  let a := rPos.getD v 0; let b := rNeg.getD v 0
  let c := if a ≤ b then a else b
  let a' := a - c; let b' := b - c
  let mag := a' + b'
  let rMax' := if rMax ≤ mag then mag else rMax
  ((rem - 1, v + 1, rMax'), (rPos.set v a', rNeg.set v b'))

private noncomputable def resCancelStepReg : VerifiedRegion resCancelStep := verified_action(resCancelStep)
private noncomputable def resCancelProbe : CheckedProbe (Countdown.more resCancelRem resCancelDone) :=
  compile_checked_probe(Countdown.more resCancelRem resCancelDone)

private def resCancelBound : IterationBound (Kernel.call resCancelStep resCancelStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h122, h21, h22⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hrm, hrp, hrn⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hrmv := SizeOK.nat_iff.mp hrm
    have ha : s.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrp hm)
    have hb : s.2.2.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrn hm)
    unfold resCancelStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by split_ifs <;> omega),
      SizeOK.set hrp (SizeOK.nat_iff.mpr (by split_ifs <;> omega)),
      SizeOK.set hrn (SizeOK.nat_iff.mpr (by split_ifs <;> omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hrm, hrp, hrn⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega), hrm.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hrp.widen (by omega), hrn.widen (by omega)⟩⟩

private instance : Growth resCancelRem := by unfold resCancelRem; infer_instance
private noncomputable def resCancelLoopReg :
    VerifiedRegion (Countdown.output resCancelRem resCancelDone resCancelStep) :=
  VerifiedRegion.countdown resCancelRem resCancelDone resCancelStep resCancelStepReg resCancelProbe
    (fun _ _ => rfl) resCancelBound

/-- Pure exact integer residual `(prep, zPos, zNeg) ↦ (rPos, rNeg, rMax)`. -/
def sddResidual (x : ResInitIn) : List ℕ × List ℕ × ℕ :=
  let n := x.1.1.1.1.1; let mPos := x.1.1.1.1.2.2
  let rPos0 := (List.range n).map (resInitPosWord x)
  let rNeg0 := (List.range n).map (resInitNegWord x)
  let st1 := Countdown.output resEdgeRem resEdgeDone resEdgeStep
    ((mPos, 0), (rPos0, rNeg0), (x.2, x.1.2.2))
  let st2 := Countdown.output resCancelRem resCancelDone resCancelStep
    ((n, 0, 0), st1.2.1)
  (st2.2.1, st2.2.2, st2.1.2.2)

/-- Compiled `O(n + m⁺ + 1)` linearly-retaining residual region `x ↦ (x, sddResidual x)`. -/
noncomputable def sddResidualKeepRegion :
    VerifiedRegion (fun x : ResInitIn => (x, sddResidual x)) :=
  ((((resInitPosTabReg
      |>.thenDo (resInitNegTabReg.first (List ℕ)))
      |>.thenDo (verified_action(fun z : (ResInitIn × List ℕ) × List ℕ =>
        let x := z.1.1; let rNeg0 := z.1.2; let rPos0 := z.2
        ((((x.1.1.1.1.2.2, 0), (rPos0, rNeg0), (x.2, x.1.2.2)) : ResEdgeState),
         (x.1.1, x.1.2.1)))))
      |>.thenDo (resEdgeLoopReg.first (SDDPreScalars × (List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_action(fun z : ResEdgeState × (SDDPreScalars × (List ℕ × List ℕ × List ℕ)) =>
        let sc := z.2.1; let vArr := z.2.2
        ((((sc.1.1.1, 0, 0), z.1.2.1) : ResCancelState),
         (((sc, (vArr, z.1.2.2.2)), z.1.2.2.1) : ResInitIn)))))
      |>.thenDo (resCancelLoopReg.first ResInitIn)
      |>.thenDo (verified_action(fun z : ResCancelState × ResInitIn =>
        (z.2, (z.1.2.1, z.1.2.2, z.1.1.2.2))))
      |>.congr (fun x => by
        dsimp only [sddResidual, resInitLen, Countdown.output, resEdgeRem, resCancelRem]
        have hro := resEdgeStep_preserves_ro x.1.1.1.1.2.2
          ((x.1.1.1.1.2.2, 0),
           ((List.range x.1.1.1.1.1).map (resInitPosWord x),
            (List.range x.1.1.1.1.1).map (resInitNegWord x)),
           (x.2, x.1.2.2))
        rw [hro])

private theorem resInitPosTabReg_cost (x : ResInitIn) :
    resInitPosTabReg.plan.cost x = 6 * x.1.1.1.1.1 + 4 :=
  ownedTabulate_action_cost resInitLen resInitPosWord resInitPosKeepReg.plan (fun _ => rfl) x

private theorem resInitNegTabReg_cost (x : ResInitIn) :
    resInitNegTabReg.plan.cost x = 6 * x.1.1.1.1.1 + 4 :=
  ownedTabulate_action_cost resInitLen resInitNegWord resInitNegKeepReg.plan (fun _ => rfl) x

private theorem resEdgeLoopReg_cost (s : ResEdgeState) :
    resEdgeLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one resEdgeDone resEdgeStep s.1.1 s

private theorem resCancelLoopReg_cost (s : ResCancelState) :
    resCancelLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one resCancelDone resCancelStep s.1.1 s

theorem sddResidualKeepRegion_cost (x : ResInitIn) :
    sddResidualKeepRegion.plan.cost x ≤ 15 * x.1.1.1.1.1 + 3 * x.1.1.1.1.2.2 + 25 := by
  dsimp only [sddResidualKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  rw [resInitPosTabReg_cost, resInitNegTabReg_cost]
  have h3 := resEdgeLoopReg_cost ((x.1.1.1.1.2.2, 0),
    ((List.range (resInitLen x)).map (resInitPosWord x),
     (List.range (resInitLen x)).map (resInitNegWord x)), (x.2, x.1.2.2))
  have h4 := resCancelLoopReg_cost ((x.1.1.1.1.1, 0, 0),
    (Countdown.output resEdgeRem resEdgeDone resEdgeStep
      ((x.1.1.1.1.2.2, 0), ((List.range (resInitLen x)).map (resInitPosWord x),
        (List.range (resInitLen x)).map (resInitNegWord x)), (x.2, x.1.2.2))).2.1)
  dsimp only at h3 h4
  omega

/-- Exact specification of `sddResidual` on a preprocessed valid `SDDInstance`. -/
theorem sddResidual_spec {C_tape d_tape : ℕ} (I : SDDInstance) (h : I.Valid)
    {prep : SDDPreproc} (hp : SDDPreprocSpec C_tape d_tape I prep)
    (zPos zNeg : List ℕ) :
    let out := sddResidual (prep, zPos, zNeg)
    let rPos : Fin I.n → ℕ := fun v => out.1.getD v.val 0
    let rNeg : Fin I.n → ℕ := fun v => out.2.1.getD v.val 0
    let rMax : ℕ := out.2.2
    let z : Fin I.n → ℝ := fun v => ((zPos.getD v.val 0 : ℝ) - zNeg.getD v.val 0) / I.D_z
    out.1.length = I.n ∧ out.2.1.length = I.n ∧
    (∀ v : Fin I.n, ((rPos v : ℝ) - rNeg v) / I.D_res = (I.bReal - I.matrix *ᵥ z) v) ∧
    (∀ v : Fin I.n, rPos v = 0 ∨ rNeg v = 0) ∧
    (∀ v : Fin I.n, rPos v + rNeg v ≤ rMax) ∧
    (0 < rMax → ∃ v : Fin I.n, rPos v + rNeg v = rMax) := by
  intro out rPos rNeg rMax z
  have hDM : (0 : ℝ) < I.D_M := by exact_mod_cast h.D_M_pos
  have hDb : (0 : ℝ) < I.D_b := by exact_mod_cast h.D_b_pos
  have hDz : (0 : ℝ) < I.D_z := by exact_mod_cast h.D_z_pos
  have hDres : (0 : ℝ) < I.D_res := by exact_mod_cast h.D_res_pos
  have hedge_inv : ∀ (rem k : ℕ) (rp rn : List ℕ),
      k + rem = I.mPos → rp.length = I.n → rn.length = I.n →
      let fin := Countdown.run resEdgeDone resEdgeStep rem
        ((rem, k), (rp, rn), ((zPos, zNeg), prep.2.2))
      fin.2.1.1.length = I.n ∧ fin.2.1.2.length = I.n ∧
      ∀ i : Fin I.n,
        ((fin.2.1.1.getD i.val 0 : ℝ) - fin.2.1.2.getD i.val 0) =
          ((rp.getD i.val 0 : ℝ) - rn.getD i.val 0) -
          ∑ e ∈ Finset.univ.filter (fun e : Fin I.mPos => k ≤ e.val),
            (I.actWNum e : ℝ) *
              ((if I.actTail e = i then (1 : ℝ) else 0) - (if I.actHead e = i then (1 : ℝ) else 0)) *
              (((zPos.getD (I.actTail e).val 0 : ℝ) - zNeg.getD (I.actTail e).val 0) -
               ((zPos.getD (I.actHead e).val 0 : ℝ) - zNeg.getD (I.actHead e).val 0)) := by
    intro rem
    induction rem with
    | zero =>
      intro k rp rn hsum hlp hln
      have hfilt : (Finset.univ.filter fun e : Fin I.mPos => k ≤ e.val) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := e.isLt; omega
      simp [Countdown.run, hlp, hln, hfilt]
    | succ rem ih =>
      intro k rp rn hsum hlp hln
      have hklt : k < I.mPos := by omega
      let ek : Fin I.mPos := ⟨k, hklt⟩
      have hset : (Finset.univ.filter fun e : Fin I.mPos => k ≤ e.val) =
          insert ek (Finset.univ.filter fun e : Fin I.mPos => k + 1 ≤ e.val) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          rcases Nat.eq_or_lt_of_le hle with h | h
          · exact Or.inl (Fin.ext h.symm)
          · exact Or.inr h
        · rintro (rfl | h) <;> [exact le_rfl; exact Nat.le_of_succ_le h]
      have hnotmem : ek ∉ Finset.univ.filter (fun e : Fin I.mPos => k + 1 ≤ e.val) := by
        simp [ek]
      simp only [Countdown.run, resEdgeDone, ↓reduceIte, resEdgeStep]
      have hatk := hp.atAt ek
      have hahk := hp.ahAt ek
      have hawk := hp.awAt ek
      rw [hatk, hahk, hawk, Nat.add_sub_cancel]
      split_ifs with huv
      · have hfin := ih (k + 1) rp rn (by omega) hlp hln
        refine ⟨hfin.1, hfin.2.1, fun i => ?_⟩
        rw [hfin.2.2 i, hset, Finset.sum_insert hnotmem]
        have heq : I.actTail ek = I.actHead ek := Fin.ext huv
        rw [heq]; ring
      · set u := I.actTail ek; set v := I.actHead ek
        set a := I.actWNum ek * (zNeg.getD u.val 0 + zPos.getD v.val 0)
        set b := I.actWNum ek * (zPos.getD u.val 0 + zNeg.getD v.val 0)
        let rp' := (rp.set u.val (rp.getD u.val 0 + a)).set v.val (rp.getD v.val 0 + b)
        let rn' := (rn.set u.val (rn.getD u.val 0 + b)).set v.val (rn.getD v.val 0 + a)
        have hfin := ih (k + 1) rp' rn' (by omega) (by simp [rp', hlp]) (by simp [rn', hln])
        refine ⟨hfin.1, hfin.2.1, fun i => ?_⟩
        rw [hfin.2.2 i, hset, Finset.sum_insert hnotmem]
        have hne_uv : u ≠ v := fun hEq => huv (congrArg Fin.val hEq)
        have hupd :
            ((((rp.set u.val (rp.getD u.val 0 + a)).set v.val (rp.getD v.val 0 + b)).getD i.val 0 : ℝ) -
             (((rn.set u.val (rn.getD u.val 0 + b)).set v.val (rn.getD v.val 0 + a)).getD i.val 0 : ℝ)) =
            ((rp.getD i.val 0 : ℝ) - rn.getD i.val 0) -
            (I.actWNum ek : ℝ) *
              ((if u = i then (1 : ℝ) else 0) - (if v = i then (1 : ℝ) else 0)) *
              (((zPos.getD u.val 0 : ℝ) - zNeg.getD u.val 0) -
               ((zPos.getD v.val 0 : ℝ) - zNeg.getD v.val 0)) := by
          have hget_set : ∀ (L : List ℕ) (idx val j : ℕ), L.length = I.n → idx < I.n →
              (L.set idx val).getD j 0 = if idx = j then val else L.getD j 0 := by
            intro L idx val j hL hidx
            by_cases hEq : idx = j
            · subst hEq
              rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hL, hidx]), List.getElem_set_self]
            · rw [if_neg hEq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hEq,
                ← List.getD_eq_getElem?_getD]
          rw [hget_set _ v.val _ i.val (by simp [hlp]) v.isLt,
              hget_set _ u.val _ i.val hlp u.isLt,
              hget_set _ v.val _ i.val (by simp [hln]) v.isLt,
              hget_set _ u.val _ i.val hln u.isLt]
          by_cases hvi : v = i
          · subst hvi
            have huiv : u.val ≠ v.val := fun h => hne_uv (Fin.ext h)
            simp only [if_pos rfl, if_neg huiv, if_neg hne_uv]
            dsimp only [a, b]; push_cast; ring
          · have hviv : v.val ≠ i.val := fun h => hvi (Fin.ext h)
            by_cases hui : u = i
            · subst hui
              simp only [if_neg hviv, if_pos rfl, if_neg hvi]
              dsimp only [a, b]; push_cast; ring
            · have huiv : u.val ≠ i.val := fun h => hui (Fin.ext h)
              simp only [if_neg hviv, if_neg huiv, if_neg hvi, if_neg hui]; ring
        rw [hupd]; ring
  have hcan_inv : ∀ (rem v rM : ℕ) (rp rn : List ℕ),
      v + rem = I.n → rp.length = I.n → rn.length = I.n →
      (∀ u : Fin I.n, u.val < v → rp.getD u.val 0 = 0 ∨ rn.getD u.val 0 = 0) →
      (∀ u : Fin I.n, u.val < v → rp.getD u.val 0 + rn.getD u.val 0 ≤ rM) →
      (0 < rM → ∃ u : Fin I.n, u.val < v ∧ rp.getD u.val 0 + rn.getD u.val 0 = rM) →
      let fin := Countdown.run resCancelDone resCancelStep rem ((rem, v, rM), (rp, rn))
      fin.2.1.length = I.n ∧ fin.2.2.length = I.n ∧
      (∀ u : Fin I.n, ((fin.2.1.getD u.val 0 : ℝ) - fin.2.2.getD u.val 0) =
        ((rp.getD u.val 0 : ℝ) - rn.getD u.val 0)) ∧
      (∀ u : Fin I.n, fin.2.1.getD u.val 0 = 0 ∨ fin.2.2.getD u.val 0 = 0) ∧
      (∀ u : Fin I.n, fin.2.1.getD u.val 0 + fin.2.2.getD u.val 0 ≤ fin.1.2.2) ∧
      (0 < fin.1.2.2 → ∃ u : Fin I.n, fin.2.1.getD u.val 0 + fin.2.2.getD u.val 0 = fin.1.2.2) := by
    intro rem
    induction rem with
    | zero =>
      intro v rM rp rn hsum hlp hln hdisj hle hatt
      have hv : v = I.n := by omega
      subst hv
      exact ⟨hlp, hln, fun _ => rfl, fun u => hdisj u u.isLt, fun u => hle u u.isLt,
        fun hr => let ⟨u, _, hu⟩ := hatt hr; ⟨u, hu⟩⟩
    | succ rem ih =>
      intro v rM rp rn hsum hlp hln hdisj hle hatt
      have hvlt : v < I.n := by omega
      simp only [Countdown.run, resCancelDone, ↓reduceIte, resCancelStep]
      set a := rp.getD v 0; set b := rn.getD v 0
      set c := if a ≤ b then a else b
      set a' := a - c; set b' := b - c
      set mag := a' + b'
      set rM' := if rM ≤ mag then mag else rM
      have hget_set : ∀ (L : List ℕ) (val j : ℕ), L.length = I.n →
          (L.set v val).getD j 0 = if v = j then val else L.getD j 0 := by
        intro L val j hL
        by_cases hEq : v = j
        · subst hEq
          rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hL, hvlt]), List.getElem_set_self]
        · rw [if_neg hEq, List.getD_eq_getElem?_getD, List.getElem?_set_ne hEq,
            ← List.getD_eq_getElem?_getD]
      have hrec := ih (v + 1) rM' (rp.set v a') (rn.set v b') (by omega)
        (by simp [hlp]) (by simp [hln])
        (fun u hu => by
          rw [hget_set rp a' u.val hlp, hget_set rn b' u.val hln]
          split_ifs with heq
          · dsimp only [a', b', c]; split_ifs <;> omega
          · exact hdisj u (by omega))
        (fun u hu => by
          rw [hget_set rp a' u.val hlp, hget_set rn b' u.val hln]
          split_ifs with heq
          · dsimp only [rM', mag]; split_ifs <;> omega
          · have := hle u (by omega); dsimp only [rM']; split_ifs <;> omega)
        (fun hr' => by
          by_cases hcmp : rM ≤ mag
          · refine ⟨⟨v, hvlt⟩, Nat.lt_succ_self v, ?_⟩
            rw [hget_set rp a' v hlp, hget_set rn b' v hln, if_pos rfl, if_pos rfl]
            dsimp only [rM', mag] at *; rw [if_pos hcmp]
          · have hrM_pos : 0 < rM := by dsimp only [rM'] at hr'; rw [if_neg hcmp] at hr'; exact hr'
            obtain ⟨u, hult, hueq⟩ := hatt hrM_pos
            refine ⟨u, Nat.lt_succ_of_lt hult, ?_⟩
            rw [hget_set rp a' u.val hlp, hget_set rn b' u.val hln,
              if_neg (by omega), if_neg (by omega)]
            dsimp only [rM']; rw [if_neg hcmp]; exact hueq)
      rw [Nat.add_sub_cancel]
      refine ⟨hrec.1, hrec.2.1, fun u => ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
      rw [hrec.2.2.1 u, hget_set rp a' u.val hlp, hget_set rn b' u.val hln]
      split_ifs with heq
      · subst heq
        have hc1 : c ≤ a := by dsimp only [c]; split_ifs <;> omega
        have hc2 : c ≤ b := by dsimp only [c]; split_ifs <;> omega
        dsimp only [a', b']; rw [Nat.cast_sub hc1, Nat.cast_sub hc2]; ring
      · rfl
  dsimp only [out, rPos, rNeg, rMax, sddResidual, Countdown.output, resEdgeRem, resCancelRem]
  rw [hp.n_eq, hp.mPos_eq]
  have he := hedge_inv I.mPos 0
    ((List.range I.n).map (resInitPosWord (prep, zPos, zNeg)))
    ((List.range I.n).map (resInitNegWord (prep, zPos, zNeg)))
    (by omega) (by simp) (by simp)
  have hc := hcan_inv I.n 0 0 _ _ (by omega) he.1 he.2.1
    (fun _ hu => by omega) (fun _ hu => by omega) (fun hr => by omega)
  refine ⟨hc.1, hc.2.1, fun i => ?_, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  rw [hc.2.2.1 i, he.2.2 i]
  have hfilt : (Finset.univ.filter fun e : Fin I.mPos => 0 ≤ e.val) = Finset.univ := by
    ext e; simp
  rw [hfilt]
  have hrp0 : ((List.range I.n).map (resInitPosWord (prep, zPos, zNeg))).getD i.val 0 =
      I.bPos i * (I.D_M * I.q_z) + I.gNum i * zNeg.getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    unfold resInitPosWord; dsimp only; rw [hp.DM_eq, hp.qz_eq, hp.gAt i, hp.bpAt i]
  have hrn0 : ((List.range I.n).map (resInitNegWord (prep, zPos, zNeg))).getD i.val 0 =
      I.bNeg i * (I.D_M * I.q_z) + I.gNum i * zPos.getD i.val 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    unfold resInitNegWord; dsimp only; rw [hp.DM_eq, hp.qz_eq, hp.gAt i, hp.bnAt i]
  rw [hrp0, hrn0]
  have hMz : (I.matrix *ᵥ z) i =
      I.gReal i * z i + ∑ e : Fin I.mPos, I.actWReal e *
        ((if I.actTail e = i then (1 : ℝ) else 0) - (if I.actHead e = i then (1 : ℝ) else 0)) *
        (z (I.actTail e) - z (I.actHead e)) := by
    rw [I.matrix_eq_active]
    unfold groundedLaplacian
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    congr 1
    simp only [Matrix.mulVec, dotProduct, laplacianMatrix, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    have h2 : ∑ j : Fin I.n,
        I.actWReal e *
          ((if I.actTail e = i then (1 : ℝ) else 0) - (if I.actHead e = i then (1 : ℝ) else 0)) *
          ((if I.actTail e = j then (1 : ℝ) else 0) - (if I.actHead e = j then (1 : ℝ) else 0)) * z j =
        I.actWReal e *
          ((if I.actTail e = i then (1 : ℝ) else 0) - (if I.actHead e = i then (1 : ℝ) else 0)) *
          ∑ j : Fin I.n,
            ((if I.actTail e = j then (1 : ℝ) else 0) - (if I.actHead e = j then (1 : ℝ) else 0)) * z j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h2]; congr 1
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]; simp
  rw [Pi.sub_apply, hMz]
  dsimp only [z]
  unfold SDDInstance.bReal SDDInstance.gReal SDDInstance.actWReal SDDInstance.D_res SDDInstance.D_z
  push_cast
  have hqz : (I.q_z : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.q_z_pos
  have hsum_div :
      (∑ e : Fin I.mPos, (I.actWNum e : ℝ) *
        ((if I.actTail e = i then (1 : ℝ) else 0) - (if I.actHead e = i then (1 : ℝ) else 0)) *
        (((zPos.getD (I.actTail e).val 0 : ℝ) - zNeg.getD (I.actTail e).val 0) -
         ((zPos.getD (I.actHead e).val 0 : ℝ) - zNeg.getD (I.actHead e).val 0))) /
      ((I.D_M : ℝ) * ((I.q_z : ℝ) * I.D_b)) =
      ∑ e : Fin I.mPos, ((I.actWNum e : ℝ) / I.D_M) *
        ((if I.actTail e = i then (1 : ℝ) else 0) - (if I.actHead e = i then (1 : ℝ) else 0)) *
        (((zPos.getD (I.actTail e).val 0 : ℝ) - zNeg.getD (I.actTail e).val 0) / ((I.q_z : ℝ) * I.D_b) -
         ((zPos.getD (I.actHead e).val 0 : ℝ) - zNeg.getD (I.actHead e).val 0) / ((I.q_z : ℝ) * I.D_b)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro e _
    field_simp [ne_of_gt hDM, hqz, ne_of_gt hDb]
  rw [sub_div, hsum_div]
  have hmain :
      (((I.bPos i : ℝ) * ((I.D_M : ℝ) * I.q_z) + (I.gNum i : ℝ) * zNeg.getD i.val 0) -
       ((I.bNeg i : ℝ) * ((I.D_M : ℝ) * I.q_z) + (I.gNum i : ℝ) * zPos.getD i.val 0)) /
      ((I.D_M : ℝ) * ((I.q_z : ℝ) * I.D_b)) =
      ((I.bPos i : ℝ) - I.bNeg i) / I.D_b -
      ((I.gNum i : ℝ) / I.D_M) * (((zPos.getD i.val 0 : ℝ) - zNeg.getD i.val 0) / ((I.q_z : ℝ) * I.D_b)) := by
    field_simp [ne_of_gt hDM, hqz, ne_of_gt hDb]; ring
  linarith

/-! ## 4. One-Step `CircData` Emitter `sddEmitCircKeepRegion` (`O(n + m⁺ + 1)`) -/

private abbrev GridSnapIn := SDDPreproc × List ℕ × List ℕ × ℕ
private def gridSnapPosWord (x : GridSnapIn) (v : ℕ) : ℕ :=
  (x.2.1.getD v 0 * x.1.1.2.1.1.2.1) / x.2.2.2
private def gridSnapNegWord (x : GridSnapIn) (v : ℕ) : ℕ :=
  (x.2.2.1.getD v 0 * x.1.1.2.1.1.2.1) / x.2.2.2
private def gridSnapLen (x : GridSnapIn) : ℕ := x.1.1.1.1.1

private def gridSnapPosKeepFn (z : GridSnapIn × ℕ) : (GridSnapIn × ℕ) × ℕ := (z, gridSnapPosWord z.1 z.2)
private def gridSnapNegKeepFn (z : GridSnapIn × ℕ) : (GridSnapIn × ℕ) × ℕ := (z, gridSnapNegWord z.1 z.2)

private noncomputable def gridSnapPosKeepReg :
    VerifiedRegion (fun z : GridSnapIn × ℕ => (z, gridSnapPosWord z.1 z.2)) :=
  (verified_action(gridSnapPosKeepFn)).congr (fun _ => rfl)
private noncomputable def gridSnapNegKeepReg :
    VerifiedRegion (fun z : GridSnapIn × ℕ => (z, gridSnapNegWord z.1 z.2)) :=
  (verified_action(gridSnapNegKeepFn)).congr (fun _ => rfl)

private noncomputable def gridSnapPosTree : InvariantProgram gridSnapPosKeepReg.plan.kernel := .infer _
private noncomputable def gridSnapNegTree : InvariantProgram gridSnapNegKeepReg.plan.kernel := .infer _
private noncomputable def gridSnapPosBound : OutputBound (fun z : GridSnapIn × ℕ => (z, gridSnapPosWord z.1 z.2)) :=
  Classical.choice (gridSnapPosKeepReg.code.outputBound (ht := gridSnapPosKeepReg.growth) gridSnapPosKeepReg.plan.correct)
private noncomputable def gridSnapNegBound : OutputBound (fun z : GridSnapIn × ℕ => (z, gridSnapNegWord z.1 z.2)) :=
  Classical.choice (gridSnapNegKeepReg.code.outputBound (ht := gridSnapNegKeepReg.growth) gridSnapNegKeepReg.plan.correct)

private noncomputable def gridSnapPosPlan :
    Algorithm (fun x : GridSnapIn => (x, (List.range (gridSnapLen x)).map (gridSnapPosWord x))) :=
  OwnedTabulate.plan gridSnapPosWord gridSnapPosKeepReg.plan gridSnapLen
private noncomputable def gridSnapNegPlan :
    Algorithm (fun x : GridSnapIn => (x, (List.range (gridSnapLen x)).map (gridSnapNegWord x))) :=
  OwnedTabulate.plan gridSnapNegWord gridSnapNegKeepReg.plan gridSnapLen

private instance : Growth gridSnapPosPlan.cost := by
  letI := gridSnapPosKeepReg.growth
  change Growth (fun x : GridSnapIn =>
    gridSnapLen x + 1 + OwnedTabulate.traverseWork gridSnapPosWord gridSnapPosKeepReg.plan gridSnapLen x)
  unfold OwnedTabulate.traverseWork gridSnapLen; infer_instance
private instance : Growth gridSnapNegPlan.cost := by
  letI := gridSnapNegKeepReg.growth
  change Growth (fun x : GridSnapIn =>
    gridSnapLen x + 1 + OwnedTabulate.traverseWork gridSnapNegWord gridSnapNegKeepReg.plan gridSnapLen x)
  unfold OwnedTabulate.traverseWork gridSnapLen; infer_instance

private noncomputable def gridSnapPosTabReg :
    VerifiedRegion (fun x : GridSnapIn => (x, (List.range (gridSnapLen x)).map (gridSnapPosWord x))) :=
  VerifiedRegion.ofPlan gridSnapPosPlan (compile_invariant_region(
    OwnedTabulate.tree gridSnapPosWord gridSnapPosKeepReg.plan gridSnapLen
      gridSnapPosKeepReg.code gridSnapPosTree gridSnapPosBound))
private noncomputable def gridSnapNegTabReg :
    VerifiedRegion (fun x : GridSnapIn => (x, (List.range (gridSnapLen x)).map (gridSnapNegWord x))) :=
  VerifiedRegion.ofPlan gridSnapNegPlan (compile_invariant_region(
    OwnedTabulate.tree gridSnapNegWord gridSnapNegKeepReg.plan gridSnapLen
      gridSnapNegKeepReg.code gridSnapNegTree gridSnapNegBound))

private abbrev GridSumState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
private def gridSumRem (s : GridSumState) : ℕ := s.1.1
private def gridSumDone (_ : GridSumState) : ℕ := 0
private def gridSumStep (s : GridSumState) : GridSumState :=
  let rem := s.1.1; let v := s.1.2.1; let sp := s.1.2.2.1; let sn := s.1.2.2.2
  ((rem - 1, v + 1, sp + s.2.1.getD v 0, sn + s.2.2.getD v 0), s.2)

private theorem gridSumStep_preserves_lists (k : ℕ) (s : GridSumState) :
    (Countdown.run gridSumDone gridSumStep k s).2 = s.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, gridSumDone, ↓reduceIte]
    exact ih (gridSumStep s)

private noncomputable def gridSumStepReg : VerifiedRegion gridSumStep := verified_action(gridSumStep)
private noncomputable def gridSumProbe : CheckedProbe (Countdown.more gridSumRem gridSumDone) :=
  compile_checked_probe(Countdown.more gridSumRem gridSumDone)

private def gridSumBound : IterationBound (Kernel.call gridSumStep gridSumStepReg.plan.cost) where
  cap := mulLinEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK (m + m * k) s.1.2.2.1 ∧ SizeOK (m + m * k) s.1.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, by simpa using h1221,
      by simpa using h1222, h21, h22⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hsp, hsn, hrp, hrn⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hspv := SizeOK.nat_iff.mp hsp
    have hsnv := SizeOK.nat_iff.mp hsn
    have ha : s.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrp hm)
    have hb : s.2.2.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hrn hm)
    have hmul : m + m * (k + 1) = m + m * k + m := by ring
    refine ⟨hm, SizeOK.nat_iff.mpr (by unfold gridSumStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold gridSumStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold gridSumStep; dsimp only; rw [hmul]; omega),
      SizeOK.nat_iff.mpr (by unfold gridSumStep; dsimp only; rw [hmul]; omega), hrp, hrn⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hsp, hsn, hrp, hrn⟩ := hst
    change SizeOK (m + m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hsp.widen (by omega), hsn.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hrp.widen (by omega), hrn.widen (by omega)⟩⟩

private instance : Growth gridSumRem := by unfold gridSumRem; infer_instance
private noncomputable def gridSumLoopReg :
    VerifiedRegion (Countdown.output gridSumRem gridSumDone gridSumStep) :=
  VerifiedRegion.countdown gridSumRem gridSumDone gridSumStep gridSumStepReg gridSumProbe
    (fun _ _ => rfl) gridSumBound

private abbrev EmitTabIn := (ℕ × ℕ) × SDDPreproc × (List ℕ × List ℕ)
private def emitTabLen (x : EmitTabIn) : ℕ :=
  sddCircLen x.2.1.1.1.1.1 x.2.1.1.1.1.2.2
private def emitTabWord (x : EmitTabIn) (idx : ℕ) : ℕ :=
  let sp := x.1.1; let sn := x.1.2
  let prep := x.2.1
  let n := prep.1.1.1.1; let mPos := prep.1.1.1.2.2
  let U := prep.1.2.2.1.1; let eps := prep.1.2.2.1.2.1; let M_box := prep.1.2.2.1.2.2
  let uOverDM := prep.1.2.2.2.1; let uOverQr := prep.1.2.2.2.2
  let gL := prep.2.1.1
  let atL := prep.2.2.1; let ahL := prep.2.2.2.1; let awL := prep.2.2.2.2
  sddCircWord n mPos U eps M_box uOverDM uOverQr sp sn gL atL ahL awL x.2.2.1 x.2.2.2 idx

private def emitTabKeepFn (z : EmitTabIn × ℕ) : (EmitTabIn × ℕ) × ℕ := (z, emitTabWord z.1 z.2)
private noncomputable def emitTabKeepReg :
    VerifiedRegion (fun z : EmitTabIn × ℕ => (z, emitTabWord z.1 z.2)) :=
  (verified_action(emitTabKeepFn)).congr (fun _ => rfl)
private noncomputable def emitTabTree : InvariantProgram emitTabKeepReg.plan.kernel := .infer _
private noncomputable def emitTabBound : OutputBound (fun z : EmitTabIn × ℕ => (z, emitTabWord z.1 z.2)) :=
  Classical.choice (emitTabKeepReg.code.outputBound (ht := emitTabKeepReg.growth) emitTabKeepReg.plan.correct)

private noncomputable def emitTabPlan :
    Algorithm (fun x : EmitTabIn => (x, (List.range (emitTabLen x)).map (emitTabWord x))) :=
  OwnedTabulate.plan emitTabWord emitTabKeepReg.plan emitTabLen

private instance : Growth emitTabPlan.cost := by
  letI := emitTabKeepReg.growth
  change Growth (fun x : EmitTabIn =>
    emitTabLen x + 1 + OwnedTabulate.traverseWork emitTabWord emitTabKeepReg.plan emitTabLen x)
  unfold OwnedTabulate.traverseWork emitTabLen sddCircLen; infer_instance

private noncomputable def emitTabReg :
    VerifiedRegion (fun x : EmitTabIn => (x, (List.range (emitTabLen x)).map (emitTabWord x))) :=
  VerifiedRegion.ofPlan emitTabPlan (compile_invariant_region(
    OwnedTabulate.tree emitTabWord emitTabKeepReg.plan emitTabLen
      emitTabKeepReg.code emitTabTree emitTabBound))

/-- Pure emitter `(prep, rPos, rNeg, rMax) ↦ circRaw : List ℕ`. -/
def sddEmitCirc (x : GridSnapIn) : List ℕ :=
  let n := x.1.1.1.1.1
  let rgPos := (List.range n).map (gridSnapPosWord x)
  let rgNeg := (List.range n).map (gridSnapNegWord x)
  let gs := Countdown.output gridSumRem gridSumDone gridSumStep ((n, 0, 0, 0), (rgPos, rgNeg))
  let inp : EmitTabIn := ((gs.1.2.2.1, gs.1.2.2.2), x.1, (rgPos, rgNeg))
  (List.range (emitTabLen inp)).map (emitTabWord inp)

/-- Compiled `O(n + m⁺ + 1)` emitter linearly retaining `(prep, rMax)`. -/
noncomputable def sddEmitCircKeepRegion :
    VerifiedRegion (fun x : GridSnapIn => (sddEmitCirc x, (x.1, x.2.2.2))) :=
  ((((gridSnapPosTabReg
      |>.thenDo (gridSnapNegTabReg.first (List ℕ)))
      |>.thenDo (verified_action(fun z : (GridSnapIn × List ℕ) × List ℕ =>
        let x := z.1.1; let rgNeg := z.1.2; let rgPos := z.2
        ((((x.1.1.1.1.1, 0, 0, 0), (rgPos, rgNeg)) : GridSumState), (x.1, x.2.2.2)))))
      |>.thenDo (gridSumLoopReg.first (SDDPreproc × ℕ)))
      |>.thenDo (verified_action(fun z : GridSumState × (SDDPreproc × ℕ) =>
        ((((z.1.1.2.2.1, z.1.1.2.2.2), z.2.1, z.1.2) : EmitTabIn), z.2.2))))
      |>.thenDo (emitTabReg.first ℕ)
      |>.thenDo (verified_action(fun z : (EmitTabIn × List ℕ) × ℕ => (z.1.2, (z.1.1.2.1, z.2))))
      |>.congr (fun x => by
        dsimp only [sddEmitCirc, gridSnapLen, Countdown.output, gridSumRem]
        have hgl := gridSumStep_preserves_lists x.1.1.1.1.1
          ((x.1.1.1.1.1, 0, 0, 0),
           ((List.range x.1.1.1.1.1).map (gridSnapPosWord x),
            (List.range x.1.1.1.1.1).map (gridSnapNegWord x)))
        rw [hgl])

private theorem gridSnapPosTabReg_cost (x : GridSnapIn) :
    gridSnapPosTabReg.plan.cost x = 6 * x.1.1.1.1.1 + 4 :=
  ownedTabulate_action_cost gridSnapLen gridSnapPosWord gridSnapPosKeepReg.plan (fun _ => rfl) x

private theorem gridSnapNegTabReg_cost (x : GridSnapIn) :
    gridSnapNegTabReg.plan.cost x = 6 * x.1.1.1.1.1 + 4 :=
  ownedTabulate_action_cost gridSnapLen gridSnapNegWord gridSnapNegKeepReg.plan (fun _ => rfl) x

private theorem gridSumLoopReg_cost (s : GridSumState) :
    gridSumLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one gridSumDone gridSumStep s.1.1 s

private theorem emitTabReg_cost (x : EmitTabIn) :
    emitTabReg.plan.cost x = 6 * sddCircLen x.2.1.1.1.1.1 x.2.1.1.1.1.2.2 + 4 :=
  ownedTabulate_action_cost emitTabLen emitTabWord emitTabKeepReg.plan (fun _ => rfl) x

theorem sddEmitCircKeepRegion_cost (x : GridSnapIn) :
    sddEmitCircKeepRegion.plan.cost x ≤ 450 * (x.1.1.1.1.1 + x.1.1.1.1.2.2 + 1) := by
  dsimp only [sddEmitCircKeepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  rw [gridSnapPosTabReg_cost, gridSnapNegTabReg_cost, emitTabReg_cost]
  have h3 := gridSumLoopReg_cost ((x.1.1.1.1.1, 0, 0, 0),
    ((List.range (gridSnapLen x)).map (gridSnapPosWord x),
     (List.range (gridSnapLen x)).map (gridSnapNegWord x)))
  dsimp only at h3 ⊢
  unfold sddCircLen
  dsimp only
  omega

private theorem gridSum_spec {n : ℕ} (f g : Fin n → ℕ) (fL gL : List ℕ)
    (hf : ∀ v : Fin n, fL.getD v.val 0 = f v) (hg : ∀ v : Fin n, gL.getD v.val 0 = g v) :
    ∀ (rem v sp sn : ℕ), v + rem = n →
      sp = ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < v), f u →
      sn = ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < v), g u →
      let fin := Countdown.run gridSumDone gridSumStep rem ((rem, v, sp, sn), (fL, gL))
      fin.1.2.2.1 = ∑ u : Fin n, f u ∧ fin.1.2.2.2 = ∑ u : Fin n, g u := by
  intro rem
  induction rem with
  | zero =>
    intro v sp sn hsum hsp hsn
    have hv : v = n := by omega
    rw [hv] at hsp hsn
    have hfilt : (Finset.univ.filter fun u : Fin n => u.val < n) = Finset.univ := by
      ext u; simp
    rw [hfilt] at hsp hsn
    exact ⟨hsp, hsn⟩
  | succ rem ih =>
    intro v sp sn hsum hsp hsn
    have hvlt : v < n := by omega
    let fv : Fin n := ⟨v, hvlt⟩
    have hset : (Finset.univ.filter fun u : Fin n => u.val < v + 1) =
        insert fv (Finset.univ.filter fun u : Fin n => u.val < v) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h) <;> [exact Nat.lt_succ_self v; exact Nat.lt_succ_of_lt h]
    have hnot : fv ∉ Finset.univ.filter (fun u : Fin n => u.val < v) := by simp [fv]
    simp only [Countdown.run, gridSumDone, ↓reduceIte, gridSumStep]
    apply ih (v + 1) _ _ (by omega)
    · rw [hset, Finset.sum_insert hnot, ← hsp, hf fv]; omega
    · rw [hset, Finset.sum_insert hnot, ← hsn, hg fv]; omega

theorem sddEmitCirc_eq_encode {C_tape d_tape : ℕ} (I : SDDInstance) (h : I.Valid)
    {prep : SDDPreproc} (hp : SDDPreprocSpec C_tape d_tape I prep)
    (rPosList rNegList : List ℕ) (rMax : ℕ)
    (hr : I.ValidGridResidual (fun v => (rPosList.getD v.val 0 * I.Q_r) / rMax)
      (fun v => (rNegList.getD v.val 0 * I.Q_r) / rMax)) :
    sddEmitCirc (prep, rPosList, rNegList, rMax) =
      Formalgo.Code.encode (Value := ℕ)
        (I.stepCircData h (fun v => (rPosList.getD v.val 0 * I.Q_r) / rMax)
          (fun v => (rNegList.getD v.val 0 * I.Q_r) / rMax)).sections := by
  let rgPos : Fin I.n → ℕ := fun v => (rPosList.getD v.val 0 * I.Q_r) / rMax
  let rgNeg : Fin I.n → ℕ := fun v => (rNegList.getD v.val 0 * I.Q_r) / rMax
  let rgPosL := (List.range I.n).map (gridSnapPosWord (prep, rPosList, rNegList, rMax))
  let rgNegL := (List.range I.n).map (gridSnapNegWord (prep, rPosList, rNegList, rMax))
  have hrpL : ∀ v : Fin I.n, rgPosL.getD v.val 0 = rgPos v := fun v => by
    dsimp only [rgPosL, rgPos]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold gridSnapPosWord
    rw [hp.Qr_eq]
  have hrnL : ∀ v : Fin I.n, rgNegL.getD v.val 0 = rgNeg v := fun v => by
    dsimp only [rgNegL, rgNeg]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold gridSnapNegWord
    rw [hp.Qr_eq]
  have hsum := gridSum_spec rgPos rgNeg rgPosL rgNegL hrpL hrnL I.n 0 0 0 (by omega) (by simp) (by simp)
  unfold sddEmitCirc
  dsimp only [emitTabLen, Countdown.output, gridSumRem]
  have hmap : ∀ (inp : EmitTabIn),
      (List.range (sddCircLen inp.2.1.1.1.1.1 inp.2.1.1.1.1.2.2)).map (emitTabWord inp) =
      (List.range (sddCircLen inp.2.1.1.1.1.1 inp.2.1.1.1.1.2.2)).map
        (sddCircWord inp.2.1.1.1.1.1 inp.2.1.1.1.1.2.2 inp.2.1.1.2.2.1.1 inp.2.1.1.2.2.1.2.1
          inp.2.1.1.2.2.1.2.2 inp.2.1.1.2.2.2.1 inp.2.1.1.2.2.2.2 inp.1.1 inp.1.2
          inp.2.1.2.1.1 inp.2.1.2.2.1 inp.2.1.2.2.2.1 inp.2.1.2.2.2.2 inp.2.2.1 inp.2.2.2) :=
    fun _ => rfl
  rw [hmap]
  dsimp only
  rw [hp.n_eq, hp.mPos_eq, hp.U_eq, hp.eps_eq, hp.MBox_eq, hp.uOverDM_eq, hp.uOverQr_eq]
  exact sddEmitCirc_eq I h hr prep.2.1.1 prep.2.2.1 prep.2.2.2.1 prep.2.2.2.2 rgPosL rgNegL
    hp.gAt hp.atAt hp.ahAt hp.awAt hrpL hrnL _ _ hsum.1 hsum.2

/-! ## 5. Single-Step Update `sddStepRegion`, Outer Loop, & `sddSolverRegion (a : ℕ)` -/

private abbrev ZUpdArg := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List (ℕ × ℕ))
private def zUpdLen (x : ZUpdArg) : ℕ := x.2.1.length
private def zUpdPosWord (x : ZUpdArg) (v : ℕ) : ℕ :=
  let rMax := x.1.1; let D_M := x.1.2.1; let D_p := x.1.2.2.1; let zCap := x.1.2.2.2
  let zPos := x.2.1; let zNeg := x.2.2.1; let yP := x.2.2.2
  let n := zPos.length
  let pStar := yP.getD n (0, 0)
  let pv := yP.getD v (0, 0)
  let posD := pv.1 + pStar.2
  let negD := pv.2 + pStar.1
  let den := D_M * D_p
  let dPos := if negD ≤ posD then (rMax * (posD - negD)) / den else 0
  let dNeg := if posD < negD then (rMax * (negD - posD)) / den else 0
  let rawPos := zPos.getD v 0 + dPos
  let rawNeg := zNeg.getD v 0 + dNeg
  let cancel := if rawPos ≤ rawNeg then rawPos else rawNeg
  let val := rawPos - cancel
  if zCap ≤ val then zCap else val

private def zUpdNegWord (x : ZUpdArg) (v : ℕ) : ℕ :=
  let rMax := x.1.1; let D_M := x.1.2.1; let D_p := x.1.2.2.1; let zCap := x.1.2.2.2
  let zPos := x.2.1; let zNeg := x.2.2.1; let yP := x.2.2.2
  let n := zPos.length
  let pStar := yP.getD n (0, 0)
  let pv := yP.getD v (0, 0)
  let posD := pv.1 + pStar.2
  let negD := pv.2 + pStar.1
  let den := D_M * D_p
  let dPos := if negD ≤ posD then (rMax * (posD - negD)) / den else 0
  let dNeg := if posD < negD then (rMax * (negD - posD)) / den else 0
  let rawPos := zPos.getD v 0 + dPos
  let rawNeg := zNeg.getD v 0 + dNeg
  let cancel := if rawPos ≤ rawNeg then rawPos else rawNeg
  let val := rawNeg - cancel
  if zCap ≤ val then zCap else val

private theorem zUpdPosWord_eq (x : ZUpdArg) (v : ℕ) :
    let pStar := x.2.2.2.getD x.2.1.length (0, 0)
    let pv := x.2.2.2.getD v (0, 0)
    zUpdPosWord x v = (snapCoordUpdate (x.2.1.getD v 0) (x.2.2.1.getD v 0) x.1.1
      (pv.1 + pStar.2) (pv.2 + pStar.1) (x.1.2.1 * x.1.2.2.1) x.1.2.2.2).1 := by
  unfold zUpdPosWord snapCoordUpdate; dsimp only; split_ifs <;> omega

private theorem zUpdNegWord_eq (x : ZUpdArg) (v : ℕ) :
    let pStar := x.2.2.2.getD x.2.1.length (0, 0)
    let pv := x.2.2.2.getD v (0, 0)
    zUpdNegWord x v = (snapCoordUpdate (x.2.1.getD v 0) (x.2.2.1.getD v 0) x.1.1
      (pv.1 + pStar.2) (pv.2 + pStar.1) (x.1.2.1 * x.1.2.2.1) x.1.2.2.2).2 := by
  unfold zUpdNegWord snapCoordUpdate; dsimp only; split_ifs <;> omega

private theorem zUpdPosWord_le (x : ZUpdArg) (v : ℕ) : zUpdPosWord x v ≤ x.1.2.2.2 := by
  rw [zUpdPosWord_eq]; exact (snapCoordUpdate_le_cap _ _ _ _ _ _ _).1

private theorem zUpdNegWord_le (x : ZUpdArg) (v : ℕ) : zUpdNegWord x v ≤ x.1.2.2.2 := by
  rw [zUpdNegWord_eq]; exact (snapCoordUpdate_le_cap _ _ _ _ _ _ _).2

private def zUpdPosKeepFn (z : ZUpdArg × ℕ) : (ZUpdArg × ℕ) × ℕ := (z, zUpdPosWord z.1 z.2)
private def zUpdNegKeepFn (z : ZUpdArg × ℕ) : (ZUpdArg × ℕ) × ℕ := (z, zUpdNegWord z.1 z.2)

private noncomputable def zUpdPosKeepReg :
    VerifiedRegion (fun z : ZUpdArg × ℕ => (z, zUpdPosWord z.1 z.2)) :=
  (verified_action(zUpdPosKeepFn)).congr (fun _ => rfl)
private noncomputable def zUpdNegKeepReg :
    VerifiedRegion (fun z : ZUpdArg × ℕ => (z, zUpdNegWord z.1 z.2)) :=
  (verified_action(zUpdNegKeepFn)).congr (fun _ => rfl)

private noncomputable def zUpdPosTree : InvariantProgram zUpdPosKeepReg.plan.kernel := .infer _
private noncomputable def zUpdNegTree : InvariantProgram zUpdNegKeepReg.plan.kernel := .infer _
private noncomputable def zUpdPosBound : OutputBound (fun z : ZUpdArg × ℕ => (z, zUpdPosWord z.1 z.2)) :=
  Classical.choice (zUpdPosKeepReg.code.outputBound (ht := zUpdPosKeepReg.growth) zUpdPosKeepReg.plan.correct)
private noncomputable def zUpdNegBound : OutputBound (fun z : ZUpdArg × ℕ => (z, zUpdNegWord z.1 z.2)) :=
  Classical.choice (zUpdNegKeepReg.code.outputBound (ht := zUpdNegKeepReg.growth) zUpdNegKeepReg.plan.correct)

private noncomputable def zUpdPosPlan :
    Algorithm (fun x : ZUpdArg => (x, (List.range (zUpdLen x)).map (zUpdPosWord x))) :=
  OwnedTabulate.plan zUpdPosWord zUpdPosKeepReg.plan zUpdLen
private noncomputable def zUpdNegPlan :
    Algorithm (fun x : ZUpdArg => (x, (List.range (zUpdLen x)).map (zUpdNegWord x))) :=
  OwnedTabulate.plan zUpdNegWord zUpdNegKeepReg.plan zUpdLen

private instance : Growth zUpdPosPlan.cost := by
  letI := zUpdPosKeepReg.growth
  change Growth (fun x : ZUpdArg =>
    zUpdLen x + 1 + OwnedTabulate.traverseWork zUpdPosWord zUpdPosKeepReg.plan zUpdLen x)
  unfold OwnedTabulate.traverseWork zUpdLen; infer_instance
private instance : Growth zUpdNegPlan.cost := by
  letI := zUpdNegKeepReg.growth
  change Growth (fun x : ZUpdArg =>
    zUpdLen x + 1 + OwnedTabulate.traverseWork zUpdNegWord zUpdNegKeepReg.plan zUpdLen x)
  unfold OwnedTabulate.traverseWork zUpdLen; infer_instance

private noncomputable def zUpdPosTabReg :
    VerifiedRegion (fun x : ZUpdArg => (x, (List.range (zUpdLen x)).map (zUpdPosWord x))) :=
  VerifiedRegion.ofPlan zUpdPosPlan (compile_invariant_region(
    OwnedTabulate.tree zUpdPosWord zUpdPosKeepReg.plan zUpdLen
      zUpdPosKeepReg.code zUpdPosTree zUpdPosBound))
private noncomputable def zUpdNegTabReg :
    VerifiedRegion (fun x : ZUpdArg => (x, (List.range (zUpdLen x)).map (zUpdNegWord x))) :=
  VerifiedRegion.ofPlan zUpdNegPlan (compile_invariant_region(
    OwnedTabulate.tree zUpdNegWord zUpdNegKeepReg.plan zUpdLen
      zUpdNegKeepReg.code zUpdNegTree zUpdNegBound))

/-- Outer iterative-refinement loop state:
`((rem, stepIdx, failFlag), (zPos, zNeg), (prep, tape))`. -/
abbrev SDDLoopState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SDDPreproc × List ℕ)

private def sddLoopRem (s : SDDLoopState) : ℕ := s.1.1
private def sddLoopFlag (s : SDDLoopState) : ℕ := s.1.2.2

/-- Pure single iterative-refinement step parametrized by `circRun : List ℕ × List ℕ → Output`. -/
def sddStepFn (circRun : List ℕ × List ℕ → Output) (s : SDDLoopState) : SDDLoopState :=
  let rem := s.1.1; let stepIdx := s.1.2.1; let failFlag := s.1.2.2
  let zPos := s.2.1.1; let zNeg := s.2.1.2
  let prep := s.2.2.1; let tape := s.2.2.2
  let res := sddResidual (prep, zPos, zNeg)
  let rPos := res.1; let rNeg := res.2.1; let rMax := res.2.2
  if rMax = 0 then
    ((rem - 1, stepIdx + 1, failFlag), (zPos, zNeg), (prep, tape))
  else
    let circRaw := sddEmitCirc (prep, rPos, rNeg, rMax)
    let sliceLen := prep.1.2.1.2.2.2
    let slice := sliceBitOffset ((stepIdx * sliceLen, sliceLen), tape)
    let y := circRun (circRaw, slice)
    if y.1 = 1 ∧ 0 < y.2.1 then
      let arg : ZUpdArg := ((rMax, prep.1.1.2.1, y.2.1, prep.1.2.1.2.2.1), (zPos, zNeg, y.2.2.2))
      let zPos' := (List.range (zUpdLen arg)).map (zUpdPosWord arg)
      let zNeg' := (List.range (zUpdLen arg)).map (zUpdNegWord arg)
      ((rem - 1, stepIdx + 1, 0), (zPos', zNeg'), (prep, tape))
    else
      ((rem - 1, stepIdx + 1, 1), (zPos, zNeg), (prep, tape))

private abbrev StepResIn := (List ℕ × List ℕ × ℕ) × SDDLoopState
private def rMaxZeroTest (z : StepResIn) : Prop := z.1.2.2 = 0
private instance : DecidablePred rMaxZeroTest := fun z => inferInstanceAs (Decidable (z.1.2.2 = 0))
private noncomputable def rMaxZeroProbe : CheckedProbe rMaxZeroTest :=
  compile_checked_probe(rMaxZeroTest)

private abbrev StepOutIn := Output × (ℕ × SDDLoopState)
private def circOkTest (z : StepOutIn) : Prop := z.1.1 = 1 ∧ 0 < z.1.2.1
private instance : DecidablePred circOkTest :=
  fun z => inferInstanceAs (Decidable (z.1.1 = 1 ∧ 0 < z.1.2.1))
private noncomputable def circOkProbe : CheckedProbe circOkTest :=
  compile_checked_probe(circOkTest)

/-- Strictly linear compiled single iterative-refinement step region over `R_circ`. -/
noncomputable def sddStepRegion {circRun : List ℕ × List ℕ → Output}
    (R_circ : VerifiedRegion circRun) : VerifiedRegion (sddStepFn circRun) :=
  let rZero : VerifiedRegion (fun z : StepResIn =>
      (((z.2.1.1 - 1, z.2.1.2.1 + 1, z.2.1.2.2), z.2.2) : SDDLoopState)) :=
    verified_action(fun z : StepResIn =>
      (((z.2.1.1 - 1, z.2.1.2.1 + 1, z.2.1.2.2), z.2.2) : SDDLoopState))
  let rAcc : VerifiedRegion (fun z : StepOutIn =>
      let y := z.1; let rMax := z.2.1; let s := z.2.2
      let arg : ZUpdArg :=
        ((rMax, s.2.2.1.1.1.2.1, y.2.1, s.2.2.1.1.2.1.2.2.1), (s.2.1.1, s.2.1.2, y.2.2.2))
      (((s.1.1 - 1, s.1.2.1 + 1, 0),
        ((List.range (zUpdLen arg)).map (zUpdPosWord arg),
         (List.range (zUpdLen arg)).map (zUpdNegWord arg)), s.2.2) : SDDLoopState)) :=
    ((((verified_action(fun z : StepOutIn =>
        let y := z.1; let rMax := z.2.1; let s := z.2.2
        ((((rMax, s.2.2.1.1.1.2.1, y.2.1, s.2.2.1.1.2.1.2.2.1), (s.2.1.1, s.2.1.2, y.2.2.2)) : ZUpdArg),
         (s.1, s.2.2))))
      |>.thenDo (zUpdPosTabReg.first ((ℕ × ℕ × ℕ) × (SDDPreproc × List ℕ))))
      |>.thenDo (verified_action(fun z : (ZUpdArg × List ℕ) × ((ℕ × ℕ × ℕ) × (SDDPreproc × List ℕ)) =>
        (z.1.1, (z.1.2, z.2)))))
      |>.thenDo (zUpdNegTabReg.first (List ℕ × ((ℕ × ℕ × ℕ) × (SDDPreproc × List ℕ))))
      |>.thenDo (verified_action(fun z : (ZUpdArg × List ℕ) × (List ℕ × ((ℕ × ℕ × ℕ) × (SDDPreproc × List ℕ))) =>
        let hdr := z.2.2.1
        (((hdr.1 - 1, hdr.2.1 + 1, 0), (z.2.1, z.1.2), z.2.2.2) : SDDLoopState)))).congr (fun _ => rfl)
  let rRej : VerifiedRegion (fun z : StepOutIn =>
      let s := z.2.2
      (((s.1.1 - 1, s.1.2.1 + 1, 1), s.2) : SDDLoopState)) :=
    verified_action(fun z : StepOutIn =>
      let s := z.2.2
      (((s.1.1 - 1, s.1.2.1 + 1, 1), s.2) : SDDLoopState))
  let rPost : VerifiedRegion (fun z : StepOutIn =>
      if circOkTest z then
        let y := z.1; let rMax := z.2.1; let s := z.2.2
        let arg : ZUpdArg :=
          ((rMax, s.2.2.1.1.1.2.1, y.2.1, s.2.2.1.1.2.1.2.2.1), (s.2.1.1, s.2.1.2, y.2.2.2))
        (((s.1.1 - 1, s.1.2.1 + 1, 0),
          ((List.range (zUpdLen arg)).map (zUpdPosWord arg),
           (List.range (zUpdLen arg)).map (zUpdNegWord arg)), s.2.2) : SDDLoopState)
      else
        let s := z.2.2
        (((s.1.1 - 1, s.1.2.1 + 1, 1), s.2) : SDDLoopState)) :=
    VerifiedRegion.branch circOkTest circOkProbe rAcc rRej
  let rPos : VerifiedRegion (fun z : StepResIn =>
      let rPos := z.1.1; let rNeg := z.1.2.1; let rMax := z.1.2.2; let s := z.2
      let circRaw := sddEmitCirc (s.2.2.1, rPos, rNeg, rMax)
      let sliceLen := s.2.2.1.1.2.1.2.2.2
      let slice := sliceBitOffset ((s.1.2.1 * sliceLen, sliceLen), s.2.2.2)
      let y := circRun (circRaw, slice)
      if y.1 = 1 ∧ 0 < y.2.1 then
        let arg : ZUpdArg :=
          ((rMax, s.2.2.1.1.1.2.1, y.2.1, s.2.2.1.1.2.1.2.2.1), (s.2.1.1, s.2.1.2, y.2.2.2))
        (((s.1.1 - 1, s.1.2.1 + 1, 0),
          ((List.range (zUpdLen arg)).map (zUpdPosWord arg),
           (List.range (zUpdLen arg)).map (zUpdNegWord arg)), s.2.2) : SDDLoopState)
      else
        (((s.1.1 - 1, s.1.2.1 + 1, 1), s.2) : SDDLoopState)) :=
    (verified_action(fun z : StepResIn =>
        (((z.2.2.2.1, z.1.1, z.1.2.1, z.1.2.2) : GridSnapIn), (z.2.1, z.2.2.1, z.2.2.2.2)))
      |>.thenDo (sddEmitCircKeepRegion.first ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List ℕ))
      |>.thenDo (verified_action(fun z : (List ℕ × (SDDPreproc × ℕ)) ×
          ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × List ℕ) =>
        let circRaw := z.1.1; let prep := z.1.2.1; let rMax := z.1.2.2
        let hdr := z.2.1; let zs := z.2.2.1; let tape := z.2.2.2
        let sliceLen := prep.1.2.1.2.2.2
        ((((hdr.2.1 * sliceLen, sliceLen), tape) : (ℕ × ℕ) × List ℕ),
         (circRaw, (rMax, hdr, zs, prep)))))
      |>.thenDo (sliceOffTabRegion.first
        (List ℕ × (ℕ × (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × SDDPreproc)))
      |>.thenDo (verified_action(fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (List ℕ × (ℕ × (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × SDDPreproc)) =>
        let tape := z.1.1.2; let slice := z.1.2
        let circRaw := z.2.1; let rMax := z.2.2.1
        let hdr := z.2.2.2.1; let zs := z.2.2.2.2.1; let prep := z.2.2.2.2.2
        ((circRaw, slice), (rMax, ((hdr, zs, (prep, tape)) : SDDLoopState)))))
      |>.thenDo (R_circ.first (ℕ × SDDLoopState))
      |>.thenDo rPost).congr (fun _ => rfl)
  (((verified_action(fun s : SDDLoopState =>
      (((s.2.2.1, s.2.1.1, s.2.1.2) : ResInitIn), (s.1, s.2.2.2))))
    |>.thenDo (sddResidualKeepRegion.first ((ℕ × ℕ × ℕ) × List ℕ)))
    |>.thenDo (verified_action(fun z : (ResInitIn × (List ℕ × List ℕ × ℕ)) × ((ℕ × ℕ × ℕ) × List ℕ) =>
      ((z.1.2, ((z.2.1, z.1.1.2, (z.1.1.1, z.2.2)) : SDDLoopState)) : StepResIn)))
    |>.thenDo (VerifiedRegion.branch rMaxZeroTest rMaxZeroProbe rZero rPos)).congr (fun _ => rfl)

private theorem sliceOffTabRegion_cost (z : (ℕ × ℕ) × List ℕ) :
    sliceOffTabRegion.plan.cost z = 6 * z.1.2 + 4 :=
  ownedTabulate_action_cost sliceOffLen sliceOffWord sliceOffKeepRegion.plan (fun _ => rfl) z

private theorem zUpdPosTabReg_cost (arg : ZUpdArg) :
    zUpdPosTabReg.plan.cost arg = 6 * arg.2.1.length + 4 :=
  ownedTabulate_action_cost zUpdLen zUpdPosWord zUpdPosKeepReg.plan (fun _ => rfl) arg

private theorem zUpdNegTabReg_cost (arg : ZUpdArg) :
    zUpdNegTabReg.plan.cost arg = 6 * arg.2.1.length + 4 :=
  ownedTabulate_action_cost zUpdLen zUpdNegWord zUpdNegKeepReg.plan (fun _ => rfl) arg

theorem sddStepRegion_cost {circRun : List ℕ × List ℕ → Output}
    (R_circ : VerifiedRegion circRun) (s : SDDLoopState) :
    let prep := s.2.2.1
    let n := prep.1.1.1.1
    let mPos := prep.1.1.1.2.2
    let sliceLen := prep.1.2.1.2.2.2
    let res := sddResidual (prep, s.2.1.1, s.2.1.2)
    (sddStepRegion R_circ).plan.cost s ≤
      (if res.2.2 = 0 then 15 * n + 3 * mPos + 40
       else 500 * (n + mPos + 1) + 6 * sliceLen + 12 * s.2.1.1.length + 60 +
         R_circ.plan.cost
           (sddEmitCirc (prep, res.1, res.2.1, res.2.2),
            sliceBitOffset ((s.1.2.1 * sliceLen, sliceLen), s.2.2.2))) := by
  intro prep n mPos sliceLen res
  have hres := sddResidualKeepRegion_cost (prep, s.2.1.1, s.2.1.2)
  dsimp only [sddStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.branch_cost,
    VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost, VerifiedRegion.action_cost,
    rMaxZeroTest, circOkTest]
  dsimp only [prep, n, mPos, sliceLen, res] at hres ⊢
  by_cases h0 : (sddResidual (s.2.2.1, s.2.1.1, s.2.1.2)).2.2 = 0
  · simp only [h0, ↓reduceIte]
    omega
  · simp only [h0, ↓reduceIte]
    have hem := sddEmitCircKeepRegion_cost (s.2.2.1,
      (sddResidual (s.2.2.1, s.2.1.1, s.2.1.2)).1,
      (sddResidual (s.2.2.1, s.2.1.1, s.2.1.2)).2.1,
      (sddResidual (s.2.2.1, s.2.1.1, s.2.1.2)).2.2)
    have hsb : ∀ a, (List.range (sliceOffLen a)).map (sliceOffWord a) = sliceBitOffset a :=
      fun _ => rfl
    rw [sliceOffTabRegion_cost, hsb]
    dsimp only at hem ⊢
    split_ifs
    · rw [zUpdPosTabReg_cost, zUpdNegTabReg_cost]
      dsimp only
      omega
    · omega

private def sddLoopBound {circRun : List ℕ × List ℕ → Output}
    (R_circ : VerifiedRegion circRun) :
    IterationBound (Kernel.call (sddStepFn circRun) (sddStepRegion R_circ).plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2 ∧
      SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, by simpa using h122, h211, h212, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hfl, hzp, hzn, hprep, htape⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hflv := SizeOK.nat_iff.mp hfl
    have hzcap : s.2.2.1.1.2.1.2.2.1 < m := by
      have h1 := (SizeOK.pair_iff.mp hprep).1
      have h2 := (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp h1).2).1
      have h3 := (SizeOK.pair_iff.mp h2).2
      have h4 := (SizeOK.pair_iff.mp h3).2
      exact SizeOK.nat_iff.mp (SizeOK.pair_iff.mp h4).1
    have hzplen : s.2.1.1.length < m := (SizeOK.list_iff.mp hzp).1
    unfold sddStepFn; dsimp only
    split_ifs
    · exact ⟨hm, SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega), hzp, hzn, hprep, htape⟩
    · refine ⟨hm, SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega), ?_, ?_, hprep, htape⟩
      · apply SizeOK.list_iff.mpr
        refine ⟨by simp [zUpdLen, hzplen], ?_⟩
        intro w hw
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
        exact lt_of_le_of_lt (zUpdPosWord_le _ v) hzcap
      · apply SizeOK.list_iff.mpr
        refine ⟨by simp [zUpdLen, hzplen], ?_⟩
        intro w hw
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
        exact lt_of_le_of_lt (zUpdNegWord_le _ v) hzcap
    · exact ⟨hm, SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega),
        SizeOK.nat_iff.mpr (by dsimp only; omega), hzp, hzn, hprep, htape⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hidx, hfl, hzp, hzn, hprep, htape⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hidx.widen (by omega), hfl.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hzp.widen (by omega), hzn.widen (by omega)⟩,
         SizeOK.pair_iff.mpr ⟨hprep.widen (by omega), htape.widen (by omega)⟩⟩⟩

private instance : Growth sddLoopRem := by unfold sddLoopRem; infer_instance
private noncomputable def sddLoopProbe : CheckedProbe (Countdown.more sddLoopRem sddLoopFlag) :=
  compile_checked_probe(Countdown.more sddLoopRem sddLoopFlag)

/-- Compiled outer iterative-refinement loop (`VerifiedRegion.countdown`). -/
noncomputable def sddIterLoopRegion {circRun : List ℕ × List ℕ → Output}
    (R_circ : VerifiedRegion circRun) :
    VerifiedRegion (Countdown.output sddLoopRem sddLoopFlag (sddStepFn circRun)) :=
  VerifiedRegion.countdown sddLoopRem sddLoopFlag (sddStepFn circRun)
    (sddStepRegion R_circ) sddLoopProbe
    (fun s _ => by unfold sddStepFn sddLoopRem; dsimp only; split_ifs <;> rfl)
    (sddLoopBound R_circ)

/-- Complete pure SDD solver function `(raw, xs) ↦ Output`. -/
def sddRunFn (C_tape d_tape : ℕ) (circRun : List ℕ × List ℕ → Output)
    (z : List ℕ × List ℕ) : Output :=
  let prep := sddPreprocess C_tape d_tape z.1
  let n := prep.1.1.1.1
  let iters := prep.1.2.1.1.1
  let z0 := List.replicate n 0
  let fin := Countdown.output sddLoopRem sddLoopFlag (sddStepFn circRun)
    ((iters, 0, 0), (z0, z0), (prep, z.2))
  if fin.1.2.2 = 0 then
    (1, fin.2.2.1.1.2.1.2.1, [], zipPairs fin.2.1)
  else
    (0, 1, [], [])

private def packOkTest (s : SDDLoopState) : Prop := s.1.2.2 = 0
private instance : DecidablePred packOkTest := fun s => inferInstanceAs (Decidable (s.1.2.2 = 0))
private noncomputable def packOkProbe : CheckedProbe packOkTest :=
  compile_checked_probe(packOkTest)

/-- Compiled full SDD solver `VerifiedRegion` wrapping `sddRunFn`. -/
noncomputable def sddFullRegion (C_tape d_tape : ℕ) {circRun : List ℕ × List ℕ → Output}
    (R_circ : VerifiedRegion circRun) :
    VerifiedRegion (sddRunFn C_tape d_tape circRun) :=
  let rPackOk : VerifiedRegion (fun s : SDDLoopState =>
      ((1, s.2.2.1.1.2.1.2.1, [], zipPairs s.2.1) : Output)) :=
    (verified_moving_action(fun s : SDDLoopState => (s.2.1, s.2.2.1.1.2.1.2.1))
      |>.thenDo (zipPairsRegion.first ℕ)
      |>.thenDo (verified_action(fun z : List (ℕ × ℕ) × ℕ => (0, (z.2, z.1))))
      |>.thenDo (emptyPairsRegion.first (ℕ × List (ℕ × ℕ)))
      |>.thenDo (verified_action(fun z : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ)) =>
        ((1, z.2.1, z.1, z.2.2) : Output)))).congr (fun _ => rfl)
  let rPackFail : VerifiedRegion (fun _ : SDDLoopState => ((0, 1, [], []) : Output)) :=
    (verified_moving_action(fun _ : SDDLoopState => (0 : ℕ))
      |>.thenDo emptyPairsRegion
      |>.thenDo (verified_action(fun l : List (ℕ × ℕ) => (0, l)))
      |>.thenDo (emptyPairsRegion.first (List (ℕ × ℕ)))
      |>.thenDo (verified_action(fun z : List (ℕ × ℕ) × List (ℕ × ℕ) =>
        ((0, 1, z.2, z.1) : Output)))).congr (fun _ => rfl)
  ((((((sddPreprocessRegion C_tape d_tape).first (List ℕ)
      |>.thenDo (verified_action(fun z : SDDPreproc × List ℕ => (z.1.1.1.1.1, z))))
      |>.thenDo (zeroNatListRegion.first (SDDPreproc × List ℕ)))
      |>.thenDo (verified_action(fun z : List ℕ × (SDDPreproc × List ℕ) =>
        (z.2.1.1.1.1.1, (z.1, z.2)))))
      |>.thenDo (zeroNatListRegion.first (List ℕ × (SDDPreproc × List ℕ))))
      |>.thenDo (verified_action(fun z : List ℕ × (List ℕ × (SDDPreproc × List ℕ)) =>
        let prep := z.2.2.1; let tape := z.2.2.2
        (((prep.1.2.1.1.1, 0, 0), (z.2.1, z.1), (prep, tape)) : SDDLoopState)))
      |>.thenDo (sddIterLoopRegion R_circ)
      |>.thenDo (VerifiedRegion.branch packOkTest packOkProbe rPackOk rPackFail)).congr (fun _ => rfl)

/-! ## 6. Loop Invariants, Soundness, Cost, Metric, and Adaptive Risk Proofs -/

private theorem sddStepFn_preserves_meta (circRun : List ℕ × List ℕ → Output) (s : SDDLoopState) :
    (sddStepFn circRun s).1.1 = s.1.1 - 1 ∧
    (sddStepFn circRun s).1.2.1 = s.1.2.1 + 1 ∧
    (sddStepFn circRun s).2.1.1.length = s.2.1.1.length ∧
    (sddStepFn circRun s).2.1.2.length = s.2.1.1.length ∨
      ((sddStepFn circRun s).1.1 = s.1.1 - 1 ∧
       (sddStepFn circRun s).1.2.1 = s.1.2.1 + 1 ∧
       (sddStepFn circRun s).2.1.1.length = s.2.1.1.length ∧
       (sddStepFn circRun s).2.1.2.length = s.2.1.2.length) := by
  unfold sddStepFn; dsimp only; split_ifs
  · right; exact ⟨rfl, rfl, rfl, rfl⟩
  · left; exact ⟨rfl, rfl, by simp [zUpdLen], by simp [zUpdLen]⟩
  · right; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem sddStepFn_preserves_env (circRun : List ℕ × List ℕ → Output) (s : SDDLoopState) :
    (sddStepFn circRun s).2.2 = s.2.2 ∧
    ((sddStepFn circRun s).2.1.1.length = s.2.1.1.length) ∧
    (s.2.1.2.length = s.2.1.1.length → (sddStepFn circRun s).2.1.2.length = s.2.1.1.length) ∧
    (∀ w ∈ (sddStepFn circRun s).2.1.1,
      w ≤ s.2.2.1.1.2.1.2.2.1 ∨ w ∈ s.2.1.1) ∧
    (∀ w ∈ (sddStepFn circRun s).2.1.2,
      w ≤ s.2.2.1.1.2.1.2.2.1 ∨ w ∈ s.2.1.2) := by
  unfold sddStepFn; dsimp only; split_ifs
  · exact ⟨rfl, rfl, fun h => h, fun _ hw => Or.inr hw, fun _ hw => Or.inr hw⟩
  · refine ⟨rfl, by simp [zUpdLen], fun _ => by simp [zUpdLen], ?_, ?_⟩
    · intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact Or.inl (zUpdPosWord_le _ v)
    · intro w hw; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw; exact Or.inl (zUpdNegWord_le _ v)
  · exact ⟨rfl, rfl, fun h => h, fun _ hw => Or.inr hw, fun _ hw => Or.inr hw⟩

private theorem sddLoop_run_invariants (circRun : List ℕ × List ℕ → Output) (k : ℕ) (s : SDDLoopState)
    (hlen : s.2.1.2.length = s.2.1.1.length)
    (hcap1 : ∀ w ∈ s.2.1.1, w ≤ s.2.2.1.1.2.1.2.2.1)
    (hcap2 : ∀ w ∈ s.2.1.2, w ≤ s.2.2.1.1.2.1.2.2.1) :
    let fin := Countdown.run sddLoopFlag (sddStepFn circRun) k s
    fin.2.2 = s.2.2 ∧
    fin.2.1.1.length = s.2.1.1.length ∧
    fin.2.1.2.length = s.2.1.1.length ∧
    (∀ w ∈ fin.2.1.1, w ≤ s.2.2.1.1.2.1.2.2.1) ∧
    (∀ w ∈ fin.2.1.2, w ≤ s.2.2.1.1.2.1.2.2.1) := by
  induction k generalizing s with
  | zero => exact ⟨rfl, rfl, hlen, hcap1, hcap2⟩
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have hp := sddStepFn_preserves_env circRun s
      have hrec := ih (sddStepFn circRun s)
        (by rw [hp.2.1, hp.2.2.1 hlen])
        (fun w hw => by
          rw [hp.1]
          rcases hp.2.2.2.1 w hw with h | h
          · exact h
          · exact hcap1 w h)
        (fun w hw => by
          rw [hp.1]
          rcases hp.2.2.2.2 w hw with h | h
          · exact h
          · exact hcap2 w h)
      refine ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.1.trans hp.2.1, ?_, ?_⟩
      · intro w hw; have := hrec.2.2.2.1 w hw; rwa [hp.1] at this
      · intro w hw; have := hrec.2.2.2.2 w hw; rwa [hp.1] at this
    · exact ⟨rfl, rfl, hlen, hcap1, hcap2⟩

/-- Iterate `sddStepFn` unconditionally `t` times from initial state `s0`. -/
private def sddIterState (circRun : List ℕ × List ℕ → Output) (s0 : SDDLoopState) : ℕ → SDDLoopState
  | 0 => s0
  | t + 1 => sddStepFn circRun (sddIterState circRun s0 t)

/-- If `Countdown.run` finishes with `failFlag = 0`, then EVERY intermediate state `t ≤ k` had
`failFlag = 0` and equals `sddIterState circRun s0 t`. -/
private theorem sddLoop_no_fail_iff (circRun : List ℕ × List ℕ → Output) :
    ∀ (k : ℕ) (s : SDDLoopState),
      (Countdown.run sddLoopFlag (sddStepFn circRun) k s).1.2.2 = 0 →
      (∀ t ≤ k, (sddIterState circRun s t).1.2.2 = 0) ∧
      Countdown.run sddLoopFlag (sddStepFn circRun) k s = sddIterState circRun s k := by
  intro k
  induction k with
  | zero =>
    intro s h0
    refine ⟨fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact h0, rfl⟩
  | succ k ih =>
    intro s h0
    simp only [Countdown.run, sddLoopFlag] at h0 ⊢
    by_cases hf : s.1.2.2 = 0
    · rw [if_pos hf] at h0 ⊢
      obtain ⟨hall, heq⟩ := ih (sddStepFn circRun s) h0
      have hshift : ∀ t, sddIterState circRun (sddStepFn circRun s) t =
          sddIterState circRun s (t + 1) := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht => simp only [sddIterState, iht]
      refine ⟨fun t ht => ?_, by rw [heq, hshift]⟩
      cases t with
      | zero => exact hf
      | succ t => rw [← hshift t]; exact hall t (by omega)
    · rw [if_neg hf] at h0
      exact absurd h0 hf

/-- Dependence of `sddIterState` on the tape: state `t` depends ONLY on `tape.take (t * sliceLen)`
when `tape = bs.map (fun b => if b then 1 else 0)`. -/
private theorem sddIterState_tape_prefix (circRun : List ℕ × List ℕ → Output)
    (prep : SDDPreproc) (n iters : ℕ) (bs1 bs2 : List Bool) :
    let sliceLen := prep.1.2.1.2.2.2
    let z0 := List.replicate n 0
    let s1 : SDDLoopState := ((iters, 0, 0), (z0, z0), (prep, bs1.map fun b => if b then 1 else 0))
    let s2 : SDDLoopState := ((iters, 0, 0), (z0, z0), (prep, bs2.map fun b => if b then 1 else 0))
    ∀ t : ℕ, t * sliceLen ≤ bs1.length → t * sliceLen ≤ bs2.length →
      bs1.take (t * sliceLen) = bs2.take (t * sliceLen) →
      (sddIterState circRun s1 t).1 = (sddIterState circRun s2 t).1 ∧
      (sddIterState circRun s1 t).2.1 = (sddIterState circRun s2 t).2.1 ∧
      (sddIterState circRun s1 t).1.2.1 = t ∧
      (sddIterState circRun s1 t).2.2.1 = prep ∧
      (sddIterState circRun s1 t).2.2.2 = bs1.map (fun b => if b then 1 else 0) ∧
      (sddIterState circRun s2 t).2.2.1 = prep ∧
      (sddIterState circRun s2 t).2.2.2 = bs2.map (fun b => if b then 1 else 0) := by
  intro sliceLen z0 s1 s2 t
  induction t with
  | zero =>
    intro _ _ _
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    intro hb1 hb2 htake
    have hmul : (t + 1) * sliceLen = t * sliceLen + sliceLen := by ring
    have hpre : bs1.take (t * sliceLen) = bs2.take (t * sliceLen) := by
      have h1 : bs1.take (t * sliceLen) = (bs1.take ((t + 1) * sliceLen)).take (t * sliceLen) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have h2 : bs2.take (t * sliceLen) = (bs2.take ((t + 1) * sliceLen)).take (t * sliceLen) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [h1, h2, htake]
    obtain ⟨h1, h2, hidx, hp1, ht1, hp2, ht2⟩ := ih (by omega) (by omega) hpre
    have hslice_eq :
        ((bs1.drop (t * sliceLen)).take sliceLen) = ((bs2.drop (t * sliceLen)).take sliceLen) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        have hi : i < sliceLen := (by simpa using hi1 : i < sliceLen ∧ i < bs1.length - t * sliceLen).1
        simp only [List.getElem_take, List.getElem_drop]
        have hlt1 : t * sliceLen + i < (bs1.take ((t + 1) * sliceLen)).length := by
          simp; omega
        have hlt2 : t * sliceLen + i < (bs2.take ((t + 1) * sliceLen)).length := by
          simp; omega
        have hget := congrArg (fun l => l[t * sliceLen + i]?) htake
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.some.injEq,
          List.getElem_take, List.getElem_take] at hget
        exact hget
    have hst1 := sddStepFn_preserves_env circRun (sddIterState circRun s1 t)
    have hst2 := sddStepFn_preserves_env circRun (sddIterState circRun s2 t)
    have hidx_next : (sddIterState circRun s1 (t + 1)).1.2.1 = t + 1 := by
      simp only [sddIterState, sddStepFn]
      split_ifs <;> simp [hidx]
    have hle1 : t * prep.1.2.1.2.2.2 + prep.1.2.1.2.2.2 ≤ bs1.length := by
      change t * sliceLen + sliceLen ≤ bs1.length; omega
    have hle2 : t * prep.1.2.1.2.2.2 + prep.1.2.1.2.2.2 ≤ bs2.length := by
      change t * sliceLen + sliceLen ≤ bs2.length; omega
    refine ⟨?_, ?_, hidx_next, by rw [sddIterState, hst1.1, hp1],
      by rw [sddIterState, hst1.1, ht1], by rw [sddIterState, hst2.1, hp2],
      by rw [sddIterState, hst2.1, ht2]⟩
    · simp only [sddIterState, sddStepFn]
      rw [h1, h2, hp1, hp2, ht1, ht2]
      have hidx2 : (sddIterState circRun s2 t).1.2.1 = t := by rw [← h1]; exact hidx
      rw [hidx2, sliceBitOffset_of_bools _ _ bs1 hle1,
        sliceBitOffset_of_bools _ _ bs2 hle2, hslice_eq]
      split_ifs <;> rfl
    · simp only [sddIterState, sddStepFn]
      rw [h1, h2, hp1, hp2, ht1, ht2]
      have hidx2 : (sddIterState circRun s2 t).1.2.1 = t := by rw [← h1]; exact hidx
      rw [hidx2, sliceBitOffset_of_bools _ _ bs1 hle1,
        sliceBitOffset_of_bools _ _ bs2 hle2, hslice_eq]
      split_ifs <;> rfl

private theorem validGridResidual_of_sddResidual {C_tape d_tape : ℕ}
    (I : SDDInstance) (hV : I.Valid) {prep : SDDPreproc}
    (hprep : SDDPreprocSpec C_tape d_tape I prep) (zPos zNeg : List ℕ) :
    let res := sddResidual (prep, zPos, zNeg)
    I.ValidGridResidual (fun v => (res.1.getD v.val 0 * I.Q_r) / res.2.2)
      (fun v => (res.2.1.getD v.val 0 * I.Q_r) / res.2.2) := by
  intro res
  have hres := sddResidual_spec I hV hprep zPos zNeg
  refine ⟨fun v => Nat.div_le_of_le_mul ?_, fun v => Nat.div_le_of_le_mul ?_, fun v => ?_⟩
  · have hle : res.1.getD v.val 0 + res.2.1.getD v.val 0 ≤ res.2.2 := hres.2.2.2.2.1 v
    have h1 : res.1.getD v.val 0 ≤ res.2.2 := by omega
    exact Nat.mul_le_mul_right I.Q_r h1
  · have hle : res.1.getD v.val 0 + res.2.1.getD v.val 0 ≤ res.2.2 := hres.2.2.2.2.1 v
    have h1 : res.2.1.getD v.val 0 ≤ res.2.2 := by omega
    exact Nat.mul_le_mul_right I.Q_r h1
  · rcases hres.2.2.2.1 v with h0 | h0
    · left
      have h0' : res.1.getD v.val 0 = 0 := h0
      change (res.1.getD v.val 0 * I.Q_r) / res.2.2 = 0
      rw [h0', Nat.zero_mul, Nat.zero_div]
    · right
      have h0' : res.2.1.getD v.val 0 = 0 := h0
      change (res.2.1.getD v.val 0 * I.Q_r) / res.2.2 = 0
      rw [h0', Nat.zero_mul, Nat.zero_div]

private theorem sddSolver_sound {C_tC d_tC : ℕ} {circRun : List ℕ × List ℕ → Output}
    (hCircSound : ∀ (c : CircInput) (sl : List ℕ),
      (circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c), sl)).1 = 1 →
      c.accepts (circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c), sl)))
    (x : SDDInput) (xs : List ℕ)
    (hflag1 : (sddRunFn C_tC d_tC circRun
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)).1 = 1) :
    x.accepts (sddRunFn C_tC d_tC circRun
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs)) := by
  set I := x.1
  have hV : I.Valid := x.2
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set prep := sddPreprocess C_tC d_tC raw
  have hprep : SDDPreprocSpec C_tC d_tC I prep := sddPreprocess_spec C_tC d_tC I
  unfold sddRunFn at hflag1 ⊢
  dsimp only [Countdown.output, sddLoopRem] at hflag1 ⊢
  set z0 := List.replicate prep.1.1.1.1 0
  set s0 : SDDLoopState := ((prep.1.2.1.1.1, 0, 0), (z0, z0), (prep, xs))
  set fin := Countdown.run sddLoopFlag (sddStepFn circRun) prep.1.2.1.1.1 s0
  have hff : fin.1.2.2 = 0 := by
    by_contra hne
    rw [if_neg hne] at hflag1
    exact absurd hflag1 (by decide)
  rw [if_pos hff]
  have hinv := sddLoop_run_invariants circRun prep.1.2.1.1.1 s0 rfl
    (fun w hw => by simp [s0, z0] at hw; rw [hw.2]; exact Nat.zero_le _)
    (fun w hw => by simp [s0, z0] at hw; rw [hw.2]; exact Nat.zero_le _)
  obtain ⟨hall_ok, hfin_eq⟩ := sddLoop_no_fail_iff circRun prep.1.2.1.1.1 s0 hff
  let st : ℕ → SDDLoopState := sddIterState circRun s0
  let zSeq : ℕ → Fin I.n → ℝ := fun t v =>
    (((st t).2.1.1.getD v.val 0 : ℝ) - (st t).2.1.2.getD v.val 0) / I.D_z
  have hst_len : ∀ t, (st t).2.1.1.length = I.n ∧ (st t).2.1.2.length = I.n ∧
      (st t).2.2.1 = prep := by
    intro t
    induction t with
    | zero => exact ⟨by simp [st, sddIterState, s0, z0, hprep.n_eq],
        by simp [st, sddIterState, s0, z0, hprep.n_eq], rfl⟩
    | succ t iht =>
      have hp := sddStepFn_preserves_env circRun (st t)
      exact ⟨by dsimp only [st]; rw [sddIterState, hp.2.1, iht.1],
        by dsimp only [st]; rw [sddIterState, hp.2.2.1 (iht.2.1.trans iht.1.symm), iht.1],
        by dsimp only [st]; rw [sddIterState, hp.1, iht.2.2]⟩
  have hδ_nn : (0 : ℝ) ≤ I.deltaVec / 5 := by
    unfold SDDInstance.deltaVec; positivity
  have hcontract_all : ∀ k ≤ I.iters,
      (∀ t < k,
        energyNorm I.matrix (zSeq (t + 1) - I.zStar) ≤
          (3 / 5 : ℝ) * energyNorm I.matrix (zSeq t - I.zStar) + I.deltaVec / 5) ∧
      energyNorm I.matrix (zSeq k - I.zStar) ≤
        energyNorm I.matrix (0 - I.zStar) + I.deltaVec / 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun t ht => by omega, ?_⟩
      have hz0_eq : zSeq 0 = 0 := by
        ext v; simp [zSeq, st, sddIterState, s0, z0]
      rw [hz0_eq]
      linarith
    | succ k ih =>
      intro hk_le
      obtain ⟨hprev_c, hprev_b⟩ := ih (by omega)
      have hstep_k : energyNorm I.matrix (zSeq (k + 1) - I.zStar) ≤
          (3 / 5 : ℝ) * energyNorm I.matrix (zSeq k - I.zStar) + I.deltaVec / 5 := by
        have hok_k1 : (st (k + 1)).1.2.2 = 0 := hall_ok (k + 1) (by rw [hprep.iters_eq]; exact hk_le)
        have hlen_k := hst_len k
        set res := sddResidual (prep, (st k).2.1.1, (st k).2.1.2)
        have hres_s := sddResidual_spec I hV hprep (st k).2.1.1 (st k).2.1.2
        dsimp only at hres_s
        by_cases hr0 : res.2.2 = 0
        · have hz_eq : zSeq (k + 1) = zSeq k := by
            ext v
            simp only [zSeq, st, sddIterState, sddStepFn, hlen_k.2.2]
            change _ = _
            rw [if_pos hr0]
          have hres0 : ∀ v : Fin I.n, (I.bReal - I.matrix *ᵥ zSeq k) v = 0 := by
            intro v
            have hle : res.1.getD v.val 0 + res.2.1.getD v.val 0 ≤ res.2.2 := hres_s.2.2.2.2.1 v
            have hp0 : res.1.getD v.val 0 = 0 := by omega
            have hn0 : res.2.1.getD v.val 0 = 0 := by omega
            have heq := hres_s.2.2.1 v
            change ((res.1.getD v.val 0 : ℝ) - res.2.1.getD v.val 0) / I.D_res = _ at heq
            rw [hp0, hn0] at heq
            simp only [Nat.cast_zero, sub_self, zero_div] at heq
            exact heq.symm
          have hMz : I.matrix *ᵥ zSeq k = I.bReal := by
            ext v; have := hres0 v; simp only [Pi.sub_apply] at this; linarith
          have hzStar_eq : zSeq k = I.zStar := by
            have hunit : IsUnit I.matrix.det :=
              (Matrix.isUnit_iff_isUnit_det _).mp hV.matrix_posDef.isUnit
            calc zSeq k = I.matrix⁻¹ *ᵥ (I.matrix *ᵥ zSeq k) := by
                  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
              _ = I.matrix⁻¹ *ᵥ I.bReal := by rw [hMz]
          rw [hz_eq, hzStar_eq, sub_self]
          have h0 : energyNorm I.matrix (0 : Fin I.n → ℝ) = 0 := by simp [energyNorm, energySq]
          rw [h0]; linarith
        · have hrMax_pos : 0 < res.2.2 := Nat.pos_of_ne_zero hr0
          have hrg_v := validGridResidual_of_sddResidual I hV hprep (st k).2.1.1 (st k).2.1.2
          set cIn := I.stepCircInput hV hrg_v
          have hemit := sddEmitCirc_eq_encode I hV hprep res.1 res.2.1 res.2.2 hrg_v
          set slice := sliceBitOffset
            (((st k).1.2.1 * prep.1.2.1.2.2.2, prep.1.2.1.2.2.2), (st k).2.2.2)
          set y := circRun (sddEmitCirc (prep, res.1, res.2.1, res.2.2), slice)
          have hy_ok : y.1 = 1 ∧ 0 < y.2.1 := by
            by_contra hnot
            have hfail : (st (k + 1)).1.2.2 = 1 := by
              simp only [st, sddIterState, sddStepFn, hlen_k.2.2]
              rw [if_neg hr0, if_neg hnot]
            rw [hfail] at hok_k1
            exact absurd hok_k1 (by decide)
          have hacc : cIn.accepts y := by
            have hraw_eq : sddEmitCirc (prep, res.1, res.2.1, res.2.2) =
                Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) := hemit
            have hy_eq : y = circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn),
                slice) := by dsimp only [y]; rw [hraw_eq]
            rw [hy_eq] at hy_ok ⊢
            exact hCircSound cIn slice hy_ok.1
          have href := sddStep_one_step_refinement I hV
            (fun v => (st k).2.1.1.getD v.val 0) (fun v => (st k).2.1.2.getD v.val 0)
            hprev_b (fun v => res.1.getD v.val 0) (fun v => res.2.1.getD v.val 0) res.2.2 hrMax_pos
            hres_s.2.2.1 hres_s.2.2.2.1 hres_s.2.2.2.2.1 (hres_s.2.2.2.2.2 hrMax_pos) y hacc
          have hzNext_eq : zSeq (k + 1) = fun v =>
              let pStar := y.2.2.2.getD I.n (0, 0)
              let pv := y.2.2.2.getD v.val (0, 0)
              let pr := snapCoordUpdate ((st k).2.1.1.getD v.val 0) ((st k).2.1.2.getD v.val 0)
                res.2.2 (pv.1 + pStar.2) (pv.2 + pStar.1) (I.D_M * y.2.1) I.zCap
              ((pr.1 : ℝ) - pr.2) / I.D_z := by
            ext v
            simp only [zSeq, st, sddIterState, sddStepFn, hlen_k.2.2]
            rw [if_neg hr0, if_pos hy_ok]
            dsimp only [zUpdLen]
            rw [hlen_k.1, List.getD_eq_getElem _ _ (by simp [v.isLt]),
              List.getD_eq_getElem _ _ (by simp [v.isLt])]
            simp only [List.getElem_map, List.getElem_range]
            rw [zUpdPosWord_eq, zUpdNegWord_eq, hlen_k.1, hprep.DM_eq, hprep.zCap_eq]
          rw [hzNext_eq]
          exact href
      refine ⟨fun t ht => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact hprev_c t hlt
        · exact hstep_k
      · have hgeom : energyNorm I.matrix (zSeq (k + 1) - I.zStar) ≤
            (3 / 5 : ℝ) ^ (k + 1) * energyNorm I.matrix (0 - I.zStar) +
              (5 / 2 : ℝ) * (I.deltaVec / 5) := by
          let zE : ℕ → Fin I.n → ℝ := fun t => if t ≤ k + 1 then zSeq t else I.zStar
          have h0 : zE 0 = 0 := by ext v; simp [zE, zSeq, st, sddIterState, s0, z0]
          have hst_all : ∀ t, energyNorm I.matrix (zE (t + 1) - I.zStar) ≤
              (3 / 5 : ℝ) * energyNorm I.matrix (zE t - I.zStar) + I.deltaVec / 5 := by
            intro t
            by_cases ht : t < k + 1
            · have hle1 : t + 1 ≤ k + 1 := ht
              have hle0 : t ≤ k + 1 := le_of_lt ht
              dsimp only [zE]
              rw [if_pos hle1, if_pos hle0]
              rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
              · exact hprev_c t hlt
              · exact hstep_k
            · dsimp only [zE]
              rw [if_neg (show ¬ t + 1 ≤ k + 1 by omega), sub_self]
              have hz00 : energyNorm I.matrix (0 : Fin I.n → ℝ) = 0 := by simp [energyNorm, energySq]
              rw [hz00]; linarith [energyNorm_nonneg I.matrix ((if t ≤ k + 1 then zSeq t else I.zStar) - I.zStar)]
          have hg := sdd_refinement_geometric hδ_nn hst_all (k + 1)
          simpa [zE, h0] using hg
        have hpow1 : (3 / 5 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hE0_nn := energyNorm_nonneg I.matrix (0 - I.zStar)
        have hmul : (3 / 5 : ℝ) ^ (k + 1) * energyNorm I.matrix (0 - I.zStar) ≤
            energyNorm I.matrix (0 - I.zStar) := mul_le_of_le_one_left hE0_nn hpow1
        linarith only [hgeom, hmul]
  have hconv := sddIterLoop_spec I hV zSeq
    (by ext v; simp [zSeq, st, sddIterState, s0, z0])
    (hcontract_all I.iters le_rfl).1
  have hprice_eq : (Output.price (n := I.n) (1, fin.2.2.1.1.2.1.2.1, [], zipPairs fin.2.1)) =
      zSeq I.iters := by
    ext v
    simp only [Output.price, readNumber, zipPairs]
    have hlen_fin : fin.2.1.1.length = I.n := by
      rw [hinv.2.1]; simp [s0, z0, hprep.n_eq]
    rw [List.getD_eq_getElem _ _ (by simp [hlen_fin, v.isLt]), List.getElem_map, List.getElem_range]
    rw [hinv.1]
    dsimp only [s0]
    rw [hprep.Dz_eq]
    have hf_st : fin = st I.iters := by
      dsimp only [fin, st]; rw [hfin_eq, hprep.iters_eq]
    rw [hf_st]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv.1]; dsimp only [s0]; rw [hprep.Dz_eq]; exact hV.D_z_pos
  · rw [hinv.1]; dsimp only [s0]; rw [hprep.Dz_eq]; exact hV.D_z_le_poly
  · simp only [zipPairs, List.length_map, List.length_range]
    rw [hinv.2.1]; simp [s0, z0, hprep.n_eq]; rfl
  · rw [hprice_eq]; exact hconv

private theorem sddSolver_cost {C_tC d_tC C_cC d_cC : ℕ}
    {circRun : List ℕ × List ℕ → Output} (R_circ : VerifiedRegion circRun)
    (hCircCost : ∀ (c : CircInput) (sl : List ℕ),
      R_circ.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c), sl) ≤
        C_cC * (PublicInput.size c + sl.length + 1) * (logScale c) ^ d_cC)
    (x : SDDInput) (xs : List ℕ) :
    let C_log : ℕ := 24000000 + 2 * 6 + 3
    let d_cost : ℕ := max (d_tC + d_cC) 1
    let C_step : ℕ := 450 * C_cC * (C_tC * C_log ^ d_tC + 2) * C_log ^ d_cC +
      3000 * C_tC * C_log ^ d_tC + 1000
    let C_cost : ℕ := C_step + 200 * C_log + C_tC + 2 * d_tC + 350
    (sddFullRegion C_tC d_tC R_circ).plan.cost
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro C_log d_cost C_step C_cost
  set I := x.1
  have hV : I.Valid := x.2
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set prep := sddPreprocess C_tC d_tC raw
  have hprep : SDDPreprocSpec C_tC d_tC I prep := sddPreprocess_spec C_tC d_tC I
  have hR2 : 2 ≤ I.R := hV.R_ge_two
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hU_poly : 12 * I.stepU ≤ 24000000 * (I.R + 2) ^ 6 := by
    have h1 := hV.stepU_poly
    have h2 : I.R ^ 6 ≤ (I.R + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    nlinarith
  have hclog_U : Nat.clog 2 (12 * I.stepU) + 1 ≤ C_log * logScale x :=
    sdd_clog_le_mul_of_poly hR2 hU_poly
  have hmPos_le : I.mPos ≤ I.m := I.mPos_le
  have hslice_le : prep.1.2.1.2.2.2 ≤
      (450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by
    rw [hprep.sliceLen_eq]
    have h1 : I.n + I.mPos + 1 ≤ I.n + I.m + 1 := by omega
    have h2 : (Nat.clog 2 (12 * I.stepU) + 1) ^ d_tC ≤ C_log ^ d_tC * (logScale x) ^ d_tC := by
      calc _ ≤ (C_log * logScale x) ^ d_tC := Nat.pow_le_pow_left hclog_U d_tC
        _ = C_log ^ d_tC * (logScale x) ^ d_tC := mul_pow _ _ _
    calc C_tC * (450 * (I.n + I.mPos + 1)) * (Nat.clog 2 (12 * I.stepU) + 1) ^ d_tC
        ≤ C_tC * (450 * (I.n + I.m + 1)) * (C_log ^ d_tC * (logScale x) ^ d_tC) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)) h2
      _ = (450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by ring
  have hpre_c := sddPreprocessRegion_cost C_tC d_tC raw
  dsimp only at hpre_c
  have hhdr := I.header_getD
  have hr3 : raw.getD 3 0 = I.n := hhdr.1
  have hr4 : raw.getD 4 0 = I.m := hhdr.2.1
  rw [hr3, hr4] at hpre_c
  have hz0_c := zeroNatListRegion_cost I.n
  set z0 := List.replicate I.n 0
  set s0 : SDDLoopState := ((I.iters, 0, 0), (z0, z0), (prep, xs))
  let B_step : ℕ := C_step * (I.n + I.m + 1) * (logScale x) ^ d_cost
  have hstep_bound : ∀ s : SDDLoopState,
      s.2.2.1 = prep ∧ s.2.1.1.length = I.n →
      (sddStepRegion R_circ).plan.cost s ≤ B_step := by
    intro s ⟨hsp, hslen⟩
    have hsc := sddStepRegion_cost R_circ s
    dsimp only at hsc
    rw [hsp, hprep.n_eq, hprep.mPos_eq, hslen] at hsc
    set res := sddResidual (prep, s.2.1.1, s.2.1.2)
    have hlog_ge : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
    by_cases hr0 : res.2.2 = 0
    · rw [if_pos hr0] at hsc
      have h1 : 15 * I.n + 3 * I.mPos + 40 ≤ B_step := by
        dsimp only [B_step, C_step]
        have hle1 : 15 * I.n + 3 * I.mPos + 40 ≤ 1000 * (I.n + I.m + 1) := by omega
        have hle2 : 1000 * (I.n + I.m + 1) ≤ C_step * (I.n + I.m + 1) :=
          Nat.mul_le_mul_right _ (by dsimp only [C_step]; omega)
        exact (hle1.trans hle2).trans (Nat.le_mul_of_pos_right _ hlog_ge)
      exact hsc.trans h1
    · rw [if_neg hr0] at hsc
      have hrg_v := validGridResidual_of_sddResidual I hV hprep s.2.1.1 s.2.1.2
      set cIn := I.stepCircInput hV hrg_v
      have hemit := sddEmitCirc_eq_encode I hV hprep res.1 res.2.1 res.2.2 hrg_v
      set sl := sliceBitOffset ((s.1.2.1 * prep.1.2.1.2.2.2, prep.1.2.1.2.2.2), s.2.2.2)
      have hcirc_c := hCircCost cIn sl
      have hemit' : sddEmitCirc (prep, res.1, res.2.1, res.2.2) =
          Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) := hemit
      rw [← hemit'] at hcirc_c
      have hsl_len : sl.length = prep.1.2.1.2.2.2 := sliceBitOffset_length _ _ _
      have hsz_c : PublicInput.size cIn ≤ 450 * (I.n + I.mPos + 1) :=
        I.stepCircInput_size_le hV hrg_v
      have hlog_c : logScale cIn ≤ C_log * logScale x := by
        have h1 : logScale cIn ≤ Nat.clog 2 (12 * I.stepU) + 1 :=
          Nat.add_le_add_right (Nat.clog_mono_right 2 (I.stepCircInput_R_le hV hrg_v)) 1
        exact h1.trans hclog_U
      have hlp_c : (logScale cIn) ^ d_cC ≤ C_log ^ d_cC * (logScale x) ^ d_cC := by
        calc _ ≤ (C_log * logScale x) ^ d_cC := Nat.pow_le_pow_left hlog_c d_cC
          _ = C_log ^ d_cC * (logScale x) ^ d_cC := mul_pow _ _ _
      have hlog_t_ge : 1 ≤ (logScale x) ^ d_tC := Nat.one_le_pow _ _ hlog1
      have hsum_sl : PublicInput.size cIn + sl.length + 1 ≤
          (450 * (C_tC * C_log ^ d_tC + 2)) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by
        rw [hsl_len]
        have hsz2 : PublicInput.size cIn + 1 ≤ (900 * (I.n + I.m + 1)) * (logScale x) ^ d_tC := by
          have : PublicInput.size cIn + 1 ≤ 900 * (I.n + I.m + 1) := by omega
          exact this.trans (Nat.le_mul_of_pos_right _ hlog_t_ge)
        calc PublicInput.size cIn + prep.1.2.1.2.2.2 + 1
            = (PublicInput.size cIn + 1) + prep.1.2.1.2.2.2 := by omega
          _ ≤ (900 * (I.n + I.m + 1)) * (logScale x) ^ d_tC +
              (450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC :=
                Nat.add_le_add hsz2 hslice_le
          _ = (450 * (C_tC * C_log ^ d_tC + 2)) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by ring
      have hcirc_bound :
          R_circ.plan.cost (sddEmitCirc (prep, res.1, res.2.1, res.2.2), sl) ≤
            (450 * C_cC * (C_tC * C_log ^ d_tC + 2) * C_log ^ d_cC) *
              (I.n + I.m + 1) * (logScale x) ^ d_cost := by
        have hpow_le : (logScale x) ^ (d_tC + d_cC) ≤ (logScale x) ^ d_cost :=
          Nat.pow_le_pow_right hlog1 (le_max_left _ _)
        calc R_circ.plan.cost _
            ≤ C_cC * (PublicInput.size cIn + sl.length + 1) * (logScale cIn) ^ d_cC := hcirc_c
          _ ≤ C_cC * ((450 * (C_tC * C_log ^ d_tC + 2)) * (I.n + I.m + 1) * (logScale x) ^ d_tC) *
              (C_log ^ d_cC * (logScale x) ^ d_cC) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum_sl) hlp_c
          _ = (450 * C_cC * (C_tC * C_log ^ d_tC + 2) * C_log ^ d_cC) *
              (I.n + I.m + 1) * (logScale x) ^ (d_tC + d_cC) := by rw [pow_add]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ hpow_le
      have hpow_t : (logScale x) ^ d_tC ≤ (logScale x) ^ d_cost :=
        Nat.pow_le_pow_right hlog1 (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
      have hsl6 : 6 * prep.1.2.1.2.2.2 ≤
          (3000 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_cost := by
        calc 6 * prep.1.2.1.2.2.2
            ≤ 6 * ((450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC) :=
              Nat.mul_le_mul_left 6 hslice_le
          _ = (2700 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by ring
          _ ≤ (3000 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_cost :=
              Nat.mul_le_mul
                (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2700 ≤ 3000))))
                hpow_t
      have hlin : 500 * (I.n + I.mPos + 1) + 12 * I.n + 60 ≤
          1000 * (I.n + I.m + 1) * (logScale x) ^ d_cost := by
        have : 500 * (I.n + I.mPos + 1) + 12 * I.n + 60 ≤ 1000 * (I.n + I.m + 1) := by omega
        exact this.trans (Nat.le_mul_of_pos_right _ hlog_ge)
      have hdist : B_step =
          (450 * C_cC * (C_tC * C_log ^ d_tC + 2) * C_log ^ d_cC) *
            (I.n + I.m + 1) * (logScale x) ^ d_cost +
          (3000 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_cost +
          1000 * (I.n + I.m + 1) * (logScale x) ^ d_cost := by
        dsimp only [B_step, C_step]; ring
      omega
  have hloop_c :
      Countdown.charge sddLoopFlag (sddStepFn circRun) (sddStepRegion R_circ).plan.cost
        I.iters s0 ≤ I.iters * (B_step + 2) + 1 :=
    countdown_charge_le_of_bound sddLoopFlag (sddStepFn circRun) (sddStepRegion R_circ).plan.cost
      B_step (fun s => s.2.2.1 = prep ∧ s.2.1.1.length = I.n)
      (fun s ⟨hp1, hl1⟩ _ => by
        have hpe := sddStepFn_preserves_env circRun s
        exact ⟨by rw [hpe.1, hp1], by rw [hpe.2.1, hl1]⟩)
      (fun s hs _ => hstep_bound s hs) I.iters s0 ⟨rfl, by simp [s0, z0]⟩
  have hfin_len : (Countdown.run sddLoopFlag (sddStepFn circRun) I.iters s0).2.1.1.length = I.n := by
    have hi := sddLoop_run_invariants circRun I.iters s0 rfl
      (fun w hw => by simp [s0, z0] at hw; rw [hw.2]; exact Nat.zero_le _)
      (fun w hw => by simp [s0, z0] at hw; rw [hw.2]; exact Nat.zero_le _)
    simpa [s0, z0] using hi.2.1
  have hlogU_le : (12 * prep.1.2.2.1.1).log2 ≤ C_log * logScale x := by
    rw [hprep.U_eq]
    have h1 : (12 * I.stepU).log2 ≤ Nat.clog 2 (12 * I.stepU) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_le_clog 2 _
    omega
  have hpack_c : ∀ fin : SDDLoopState, fin.2.1.1.length = I.n →
      (if fin.1.2.2 = 0 then
        ((1 + zipPairsRegion.plan.cost fin.2.1) + 1) + emptyPairsRegion.plan.cost 0 + 1
       else
        ((1 + emptyPairsRegion.plan.cost 0) + 1) + emptyPairsRegion.plan.cost 0 + 1) ≤
      6 * I.n + 50 := by
    intro fin hfl
    have hzp := zipPairsRegion_cost fin.2.1
    have he0 := emptyPairsRegion_cost 0
    split_ifs <;> omega
  have hlog_ge1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
  have hlog_ge_l : logScale x ≤ (logScale x) ^ d_cost := by
    simpa only [pow_one] using Nat.pow_le_pow_right hlog1 (le_max_right (d_tC + d_cC) 1)
  dsimp only [sddFullRegion, VerifiedRegion.congr, VerifiedRegion.branch, VerifiedRegion.thenDo,
    VerifiedRegion.first, VerifiedRegion.action, Algorithm.congr, Algorithm.branchMetered,
    Algorithm.thenDo, Algorithm.first, Algorithm.act, sddIterLoopRegion, VerifiedRegion.countdown,
    Countdown.metered, sddLoopRem, packOkTest]
  change (((((((sddPreprocessRegion C_tC d_tC).plan.cost raw + 1) +
    zeroNatListRegion.plan.cost prep.1.1.1.1) + 1) +
    zeroNatListRegion.plan.cost prep.1.1.1.1) + 1) +
    Countdown.charge sddLoopFlag (sddStepFn circRun) (sddStepRegion R_circ).plan.cost
      prep.1.2.1.1.1
      ((prep.1.2.1.1.1, 0, 0),
        (List.replicate prep.1.1.1.1 0, List.replicate prep.1.1.1.1 0), (prep, xs))) + _ ≤ _
  rw [hprep.n_eq, hprep.iters_eq]
  have hpk := hpack_c (Countdown.run sddLoopFlag (sddStepFn circRun) I.iters s0) hfin_len
  have hsz_x : PublicInput.size x = (I.n + I.m + 1) * (I.iters + 1) := rfl
  have hloop_tot : I.iters * (B_step + 2) + 1 ≤
      (C_step + 3) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    have h1 : I.iters * B_step ≤ C_step * PublicInput.size x * (logScale x) ^ d_cost := by
      dsimp only [B_step]
      rw [hsz_x]
      have : I.iters ≤ I.iters + 1 := Nat.le_succ _
      calc I.iters * (C_step * (I.n + I.m + 1) * (logScale x) ^ d_cost)
          = C_step * ((I.n + I.m + 1) * I.iters) * (logScale x) ^ d_cost := by ring
        _ ≤ C_step * ((I.n + I.m + 1) * (I.iters + 1)) * (logScale x) ^ d_cost :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this))
    have h2 : 2 * I.iters + 1 ≤ 3 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have : I.iters + 1 ≤ PublicInput.size x := by
        rw [hsz_x]; exact Nat.le_mul_of_pos_left _ (by omega)
      have h3 : 2 * I.iters + 1 ≤ 3 * (PublicInput.size x + xs.length + 1) := by omega
      exact h3.trans (Nat.le_mul_of_pos_right _ hlog_ge1)
    have h3 : C_step * PublicInput.size x * (logScale x) ^ d_cost ≤
        C_step * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hdist : (C_step + 3) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
        C_step * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
        3 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
    rw [Nat.mul_add]
    omega
  have hrest : 24 * I.n + 24 * I.m + 2 * (12 * prep.1.2.2.1.1).log2 + d_tC + C_tC + 90 +
      2 * (6 * I.n + 5) + (6 * I.n + 50) + 10 ≤
      (200 * C_log + C_tC + 2 * d_tC + 347) * (PublicInput.size x + xs.length + 1) *
        (logScale x) ^ d_cost := by
    have hnm : I.n + I.m + 1 ≤ PublicInput.size x := by
      rw [hsz_x]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h1 : 42 * I.n + 24 * I.m + d_tC + C_tC + 160 ≤
        (C_tC + 2 * d_tC + 200) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have hsz1 : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
      have ha : 42 * I.n + 24 * I.m + 160 ≤ 200 * (PublicInput.size x + xs.length + 1) := by omega
      have hb : d_tC + C_tC ≤ (C_tC + 2 * d_tC) * (PublicInput.size x + xs.length + 1) := by
        calc d_tC + C_tC ≤ (C_tC + 2 * d_tC) * 1 := by omega
          _ ≤ (C_tC + 2 * d_tC) * (PublicInput.size x + xs.length + 1) :=
              Nat.mul_le_mul_left _ hsz1
      have hsum1 : 42 * I.n + 24 * I.m + d_tC + C_tC + 160 ≤
          (C_tC + 2 * d_tC + 200) * (PublicInput.size x + xs.length + 1) := by
        rw [Nat.add_mul]
        omega
      exact hsum1.trans (Nat.le_mul_of_pos_right _ hlog_ge1)
    have h2 : 2 * (12 * prep.1.2.2.1.1).log2 ≤
        (200 * C_log) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have hle1 : 2 * (12 * prep.1.2.2.1.1).log2 ≤ (200 * C_log) * logScale x := by
        calc 2 * (12 * prep.1.2.2.1.1).log2
            ≤ 2 * (C_log * logScale x) := Nat.mul_le_mul_left 2 hlogU_le
          _ = (2 * C_log) * logScale x := by ring
          _ ≤ (200 * C_log) * logScale x := Nat.mul_le_mul_right _ (by omega)
      have hle2 : (200 * C_log) * logScale x ≤
          (200 * C_log) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
        have h1' : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
        calc (200 * C_log) * logScale x
            = (200 * C_log) * 1 * logScale x := by ring
          _ ≤ (200 * C_log) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1') hlog_ge_l
      exact hle1.trans hle2
    have hdist : (200 * C_log + C_tC + 2 * d_tC + 347) * (PublicInput.size x + xs.length + 1) *
        (logScale x) ^ d_cost =
        (200 * C_log) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
        (C_tC + 2 * d_tC + 347) * (PublicInput.size x + xs.length + 1) *
          (logScale x) ^ d_cost := by ring
    have hmon : (C_tC + 2 * d_tC + 200) * (PublicInput.size x + xs.length + 1) *
        (logScale x) ^ d_cost ≤
        (C_tC + 2 * d_tC + 347) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  have hdist_tot : C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
      (C_step + 3) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      (200 * C_log + C_tC + 2 * d_tC + 347) * (PublicInput.size x + xs.length + 1) *
        (logScale x) ^ d_cost := by
    dsimp only [C_cost]; ring
  dsimp only [Countdown.output, sddLoopRem]
  dsimp only [s0, z0, prep] at hloop_c hpk hlogU_le hrest ⊢
  by_cases h0 : (Countdown.run sddLoopFlag (sddStepFn circRun) I.iters
      ((I.iters, 0, 0), (List.replicate I.n 0, List.replicate I.n 0),
        sddPreprocess C_tC d_tC raw, xs)).1.2.2 = 0
  · simp only [h0, ↓reduceIte] at hpk ⊢; omega
  · simp only [h0, ↓reduceIte] at hpk ⊢; omega

private theorem sddSolver_metric {C_tC d_tC : ℕ} (circRun : List ℕ × List ℕ → Output)
    (x : SDDInput) (xs : List ℕ) :
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    inputMetric (sddRunFn C_tC d_tC circRun (raw, xs)) ≤
      10000 * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ 12 := by
  intro raw
  set I := x.1
  have hV : I.Valid := x.2
  set prep := sddPreprocess C_tC d_tC raw
  have hprep : SDDPreprocSpec C_tC d_tC I prep := sddPreprocess_spec C_tC d_tC I
  have hR2 : 2 ≤ I.R := hV.R_ge_two
  unfold sddRunFn
  dsimp only [Countdown.output, sddLoopRem]
  set z0 := List.replicate prep.1.1.1.1 0
  set s0 : SDDLoopState := ((prep.1.2.1.1.1, 0, 0), (z0, z0), (prep, xs))
  set fin := Countdown.run sddLoopFlag (sddStepFn circRun) prep.1.2.1.1.1 s0
  set M := inputMetric raw + inputMetric xs + I.R + 2
  have hR_le_M : I.R ≤ M := by dsimp only [M]; omega
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  change inputMetric _ ≤ 10000 * M ^ 12
  by_cases hff : fin.1.2.2 = 0
  · rw [if_pos hff]
    have hinv := sddLoop_run_invariants circRun prep.1.2.1.1.1 s0 rfl
      (fun w hw => by simp [s0, z0] at hw; rw [hw.2]; exact Nat.zero_le _)
      (fun w hw => by simp [s0, z0] at hw; rw [hw.2]; exact Nat.zero_le _)
    have hDz_le : I.D_z ≤ 20 * I.R ^ 5 := hV.D_z_le_poly
    have hzCap_le : I.zCap ≤ 200 * I.R ^ 10 := by
      have hn : I.n ≤ I.R := by unfold SDDInstance.R; omega
      have hDM : I.D_M ≤ I.R := by unfold SDDInstance.R; omega
      have hbm : I.bMaxNum + 1 ≤ I.R := by unfold SDDInstance.R; omega
      have hinner : 2 * I.n * (I.bMaxNum + 1) * I.D_M + 1 ≤ 3 * I.R ^ 3 := by
        have h1 : 2 * I.n * (I.bMaxNum + 1) * I.D_M ≤ 2 * I.R ^ 3 := by
          calc 2 * I.n * (I.bMaxNum + 1) * I.D_M
              ≤ 2 * I.R * I.R * I.R :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hbm) hDM
            _ = 2 * I.R ^ 3 := by ring
        have : 1 ≤ I.R ^ 3 := Nat.one_le_pow 3 _ (by omega)
        omega
      unfold SDDInstance.zCap
      have hprod : I.D_M * (2 * I.n * (I.bMaxNum + 1) * I.D_M + 1) * I.D_z ≤ 60 * I.R ^ 9 := by
        calc I.D_M * (2 * I.n * (I.bMaxNum + 1) * I.D_M + 1) * I.D_z
            ≤ I.R * (3 * I.R ^ 3) * (20 * I.R ^ 5) :=
              Nat.mul_le_mul (Nat.mul_le_mul hDM hinner) hDz_le
          _ = 60 * I.R ^ 9 := by ring
      have hpow9 : I.R ^ 9 ≤ I.R ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2le : 2 ≤ I.R ^ 10 := by
        calc 2 ≤ I.R := hR2
          _ = I.R ^ 1 := (pow_one _).symm
          _ ≤ I.R ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hcap_M : I.zCap ≤ 200 * M ^ 10 :=
      hzCap_le.trans (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hR_le_M 10))
    have hDz_M : I.D_z ≤ 20 * M ^ 5 :=
      hDz_le.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hR_le_M 5))
    have hlen_zip : (zipPairs fin.2.1).length = I.n := by
      simp only [zipPairs, List.length_map, List.length_range]
      rw [hinv.2.1]; simp [s0, z0, hprep.n_eq]
    have hfin_Dz : fin.2.2.1.1.2.1.2.1 = I.D_z := by
      rw [hinv.1]; dsimp only [s0]; exact hprep.Dz_eq
    have hzip_mem : ∀ p ∈ zipPairs fin.2.1, p.1 ≤ I.zCap ∧ p.2 ≤ I.zCap := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi_lt : i < fin.2.1.1.length := by simpa using hi
      have hi_lt2 : i < fin.2.1.2.length := by rw [hinv.2.2.1, ← hinv.2.1]; exact hi_lt
      have h1 : fin.2.1.1.getD i 0 ≤ I.zCap := by
        rw [List.getD_eq_getElem _ _ hi_lt]
        have := hinv.2.2.2.1 _ (List.getElem_mem hi_lt)
        simpa [s0, hprep.zCap_eq] using this
      have h2 : fin.2.1.2.getD i 0 ≤ I.zCap := by
        rw [List.getD_eq_getElem _ _ hi_lt2]
        have := hinv.2.2.2.2 _ (List.getElem_mem hi_lt2)
        simpa [s0, hprep.zCap_eq] using this
      exact ⟨h1, h2⟩
    apply Engine.WordMetric.metric_le
    · rw [Engine.WordMetric.prod_iff, Engine.WordMetric.prod_iff, Engine.WordMetric.prod_iff,
        Engine.WordMetric.nat_iff, Engine.WordMetric.nat_iff, Engine.WordMetric.list_iff,
        Engine.WordMetric.list_iff]
      refine ⟨by have : 1 ≤ M ^ 12 := Nat.one_le_pow 12 _ (by omega); omega,
        by rw [hfin_Dz]
           have : M ^ 5 ≤ M ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
           omega,
        ⟨Nat.zero_le _, fun _ h => by simp at h⟩,
        ⟨by rw [hlen_zip]
            have hn : I.n ≤ M := (by unfold SDDInstance.R; omega : I.n ≤ I.R).trans hR_le_M
            have : M ≤ M ^ 12 := by
              simpa using Nat.pow_le_pow_right (by omega : 1 ≤ M) (by omega : 1 ≤ 12)
            omega,
         fun p hp => by
          rw [Engine.WordMetric.prod_iff, Engine.WordMetric.nat_iff, Engine.WordMetric.nat_iff]
          have hpm := hzip_mem p hp
          have hpow : M ^ 10 ≤ M ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
          exact ⟨by omega, by omega⟩⟩⟩
    · have hlen_enc : (Formalgo.Code.encode (Value := ℕ)
          ((1, fin.2.2.1.1.2.1.2.1, ([] : List (ℕ × ℕ)), zipPairs fin.2.1) : Output)).length =
          4 + 2 * I.n := by
        change (([1] ++ ([fin.2.2.1.1.2.1.2.1] ++
          ((0 :: ([] : List (ℕ × ℕ)).flatMap (Code.encode (Value := ℕ))) ++
            ((zipPairs fin.2.1).length :: (zipPairs fin.2.1).flatMap
              (fun p : ℕ × ℕ => [p.1, p.2])))))).length = _
        simp only [List.length_append, List.length_cons, List.length_nil, List.flatMap_nil,
          List.length_flatMap, hlen_zip]
        have hsum : ((zipPairs fin.2.1).map (fun _ : ℕ × ℕ => 0 + 1 + 1)).sum = 2 * I.n := by
          have hm : (zipPairs fin.2.1).map (fun _ : ℕ × ℕ => 0 + 1 + 1) =
              List.replicate I.n 2 := by
            apply List.ext_getElem (by simp [hlen_zip])
            intro i _ _; simp
          rw [hm, List.sum_replicate, smul_eq_mul]; omega
        rw [hsum]; omega
      rw [hlen_enc]
      have hn : I.n ≤ M := (by unfold SDDInstance.R; omega : I.n ≤ I.R).trans hR_le_M
      have hM12 : M ≤ M ^ 12 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ M) (by omega : 1 ≤ 12)
      omega
  · rw [if_neg hff]
    have henc : inputMetric ((0, 1, [], []) : Output) ≤ 10 := by
      apply Engine.WordMetric.metric_le
      · simp only [Engine.WordMetric.prod_iff, Engine.WordMetric.nat_iff,
          Engine.WordMetric.list_iff, List.length_nil]
        exact ⟨by omega, by omega, ⟨by omega, fun _ h => by simp at h⟩,
          ⟨by omega, fun _ h => by simp at h⟩⟩
      · decide
    have hM12 : 1 ≤ M ^ 12 := Nat.one_le_pow 12 _ (by omega)
    omega

private theorem sddRisk_step_frac {a C_tC d_tC : ℕ} {circRun : List ℕ × List ℕ → Output}
    (hCircRisk : ∀ (c : CircInput) (N : ℕ),
      C_tC * PublicInput.size c * (logScale c) ^ d_tC ≤ N →
      ∃ bad : List Bool → Prop,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
          1 / (PublicInput.R c : ℝ) ^ (a + 2) ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          (circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c),
            bs.map fun b => if b then 1 else 0)).1 = 1)
    (I : SDDInstance) (hV : I.Valid) {prep : SDDPreproc}
    (hprep : SDDPreprocSpec C_tC d_tC I prep)
    (sliceLen : ℕ)
    (hslice_ge : ∀ {rGridPos rGridNeg : Fin I.n → ℕ}
      (hr : I.ValidGridResidual rGridPos rGridNeg),
      let cIn := I.stepCircInput hV hr
      C_tC * PublicInput.size cIn * (logScale cIn) ^ d_tC ≤ sliceLen)
    (st : SDDLoopState) :
    (Formalgo.Algorithms.BlockConvexFlow.tapeFraction sliceLen (fun sl =>
      let res := sddResidual (prep, st.2.1.1, st.2.1.2)
      if _hr0 : res.2.2 = 0 then False
      else
        let hr_v := validGridResidual_of_sddResidual I hV hprep st.2.1.1 st.2.1.2
        Classical.choose (hCircRisk (I.stepCircInput hV hr_v) sliceLen (hslice_ge hr_v)) sl) : ℝ) ≤
      1 / (I.R : ℝ) ^ (a + 2) := by
  have hR2 : 2 ≤ I.R := hV.R_ge_two
  by_cases hr0 : (sddResidual (prep, st.2.1.1, st.2.1.2)).2.2 = 0
  · simp only [hr0, ↓reduceDIte]
    have h0 : Formalgo.Algorithms.BlockConvexFlow.tapeFraction sliceLen (fun _ => False) = 0 := by
      unfold Formalgo.Algorithms.BlockConvexFlow.tapeFraction; simp
    rw [h0]; simp only [Rat.cast_zero]; positivity
  · simp only [hr0, ↓reduceDIte]
    have hr_v := validGridResidual_of_sddResidual I hV hprep st.2.1.1 st.2.1.2
    have hspec := Classical.choose_spec (hCircRisk (I.stepCircInput hV hr_v) sliceLen (hslice_ge hr_v))
    refine hspec.1.trans ?_
    have hRpos : (0 : ℝ) < (I.R : ℝ) ^ (a + 2) := by
      have : (0 : ℝ) < I.R := by exact_mod_cast (by omega : 0 < I.R)
      positivity
    have hRle : (I.R : ℝ) ^ (a + 2) ≤ (PublicInput.R (I.stepCircInput hV hr_v) : ℝ) ^ (a + 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast I.stepCircInput_R_ge hV hr_v) (a + 2)
    exact one_div_le_one_div_of_le hRpos hRle

private theorem sddRisk_union_bound {a N : ℕ} (I : SDDInstance) (hV : I.Valid)
    (stepBad : ℕ → List Bool → Prop)
    (hstep : ∀ t < I.iters,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (stepBad t) : ℝ) ≤
        1 / (I.R : ℝ) ^ (a + 2)) :
    (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N
      (fun bs => ∃ t < I.iters, stepBad t bs) : ℝ) ≤ 1 / (I.R : ℝ) ^ a := by
  have hR2 : 2 ≤ I.R := hV.R_ge_two
  have hunion := tapeFraction_exists_range_le N I.iters stepBad
  have hsum : ∑ t ∈ Finset.range I.iters,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N (stepBad t) : ℝ) ≤
      (I.iters : ℝ) * (1 / (I.R : ℝ) ^ (a + 2)) := by
    calc _ ≤ ∑ _t ∈ Finset.range I.iters, (1 / (I.R : ℝ) ^ (a + 2)) :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = (I.iters : ℝ) * (1 / (I.R : ℝ) ^ (a + 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hR_pos : (0 : ℝ) < (I.R : ℝ) := by exact_mod_cast (by omega : 0 < I.R)
  have hit_le : (I.iters : ℝ) ≤ (I.R : ℝ) := by
    exact_mod_cast (by unfold SDDInstance.R; omega : I.iters ≤ I.R)
  have hR1 : (1 : ℝ) ≤ (I.R : ℝ) := by exact_mod_cast (by omega : 1 ≤ I.R)
  have hfin : (I.iters : ℝ) * (1 / (I.R : ℝ) ^ (a + 2)) ≤ 1 / (I.R : ℝ) ^ a := by
    have h1 : (I.iters : ℝ) * (1 / (I.R : ℝ) ^ (a + 2)) ≤ (I.R : ℝ) / (I.R : ℝ) ^ (a + 2) :=
      calc (I.iters : ℝ) * (1 / (I.R : ℝ) ^ (a + 2))
          ≤ (I.R : ℝ) * (1 / (I.R : ℝ) ^ (a + 2)) :=
            mul_le_mul_of_nonneg_right hit_le (by positivity)
        _ = (I.R : ℝ) / (I.R : ℝ) ^ (a + 2) := mul_one_div _ _
    have h2 : (I.R : ℝ) / (I.R : ℝ) ^ (a + 2) = 1 / ((I.R : ℝ) ^ a * (I.R : ℝ)) := by
      rw [pow_add, pow_two]; field_simp [ne_of_gt hR_pos]
    have h3 : 1 / ((I.R : ℝ) ^ a * (I.R : ℝ)) ≤ 1 / (I.R : ℝ) ^ a :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hR_pos a])
    linarith
  exact hunion.trans (hsum.trans hfin)

private theorem sddSolver_risk {a C_tC d_tC : ℕ} {circRun : List ℕ × List ℕ → Output}
    (hCircSound : ∀ (c : CircInput) (sl : List ℕ),
      (circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c), sl)).1 = 1 →
      c.accepts (circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c), sl)))
    (hCircRisk : ∀ (c : CircInput) (N : ℕ),
      C_tC * PublicInput.size c * (logScale c) ^ d_tC ≤ N →
      ∃ bad : List Bool → Prop,
        (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
          1 / (PublicInput.R c : ℝ) ^ (a + 2) ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          (circRun (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode c),
            bs.map fun b => if b then 1 else 0)).1 = 1)
    (x : SDDInput) (N : ℕ)
    (hN : (450 * C_tC * (24000000 + 2 * 6 + 3) ^ d_tC + 1) *
      PublicInput.size x * (logScale x) ^ d_tC ≤ N) :
    ∃ bad : List Bool → Prop,
      (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
        1 / (PublicInput.R x : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        (sddRunFn C_tC d_tC circRun
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
            bs.map fun b => if b then 1 else 0)).1 = 1 := by
  let C_log : ℕ := 24000000 + 2 * 6 + 3
  let C_tape : ℕ := 450 * C_tC * C_log ^ d_tC + 1
  set I := x.1
  have hV : I.Valid := x.2
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set prep := sddPreprocess C_tC d_tC raw
  have hprep : SDDPreprocSpec C_tC d_tC I prep := sddPreprocess_spec C_tC d_tC I
  have hR2 : 2 ≤ I.R := hV.R_ge_two
  have hU_poly : 12 * I.stepU ≤ 24000000 * (I.R + 2) ^ 6 := by
    have h1 := hV.stepU_poly
    have h2 : I.R ^ 6 ≤ (I.R + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
    nlinarith
  have hclog_U : Nat.clog 2 (12 * I.stepU) + 1 ≤ C_log * logScale x :=
    sdd_clog_le_mul_of_poly hR2 hU_poly
  have hmPos_le : I.mPos ≤ I.m := I.mPos_le
  set sliceLen := prep.1.2.1.2.2.2
  have hslice_le : sliceLen ≤
      (450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by
    dsimp only [sliceLen]
    rw [hprep.sliceLen_eq]
    have h1 : I.n + I.mPos + 1 ≤ I.n + I.m + 1 := by omega
    have h2 : (Nat.clog 2 (12 * I.stepU) + 1) ^ d_tC ≤ C_log ^ d_tC * (logScale x) ^ d_tC := by
      calc _ ≤ (C_log * logScale x) ^ d_tC := Nat.pow_le_pow_left hclog_U d_tC
        _ = C_log ^ d_tC * (logScale x) ^ d_tC := mul_pow _ _ _
    calc C_tC * (450 * (I.n + I.mPos + 1)) * (Nat.clog 2 (12 * I.stepU) + 1) ^ d_tC
        ≤ C_tC * (450 * (I.n + I.m + 1)) * (C_log ^ d_tC * (logScale x) ^ d_tC) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)) h2
      _ = (450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC := by ring
  have hslice_ge_need : ∀ {rGridPos rGridNeg : Fin I.n → ℕ}
      (hr : I.ValidGridResidual rGridPos rGridNeg),
      let cIn := I.stepCircInput hV hr
      C_tC * PublicInput.size cIn * (logScale cIn) ^ d_tC ≤ sliceLen := by
    intro rGridPos rGridNeg hr cIn
    have hsz := I.stepCircInput_size_le hV hr
    have hlog_le : logScale cIn ≤ Nat.clog 2 (12 * I.stepU) + 1 :=
      Nat.add_le_add_right (Nat.clog_mono_right 2 (I.stepCircInput_R_le hV hr)) 1
    dsimp only [sliceLen]
    rw [hprep.sliceLen_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left C_tC hsz) (Nat.pow_le_pow_left hlog_le d_tC)
  have hN_ge : I.iters * sliceLen ≤ N := by
    have h1 : I.iters * sliceLen ≤
        (450 * C_tC * C_log ^ d_tC) * ((I.n + I.m + 1) * (I.iters + 1)) * (logScale x) ^ d_tC := by
      have hit : I.iters ≤ I.iters + 1 := Nat.le_succ _
      calc I.iters * sliceLen
          ≤ I.iters * ((450 * C_tC * C_log ^ d_tC) * (I.n + I.m + 1) * (logScale x) ^ d_tC) :=
            Nat.mul_le_mul_left I.iters hslice_le
        _ = (450 * C_tC * C_log ^ d_tC) * ((I.n + I.m + 1) * I.iters) * (logScale x) ^ d_tC := by ring
        _ ≤ (450 * C_tC * C_log ^ d_tC) * ((I.n + I.m + 1) * (I.iters + 1)) * (logScale x) ^ d_tC :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hit))
    refine h1.trans (le_trans ?_ hN)
    change _ ≤ C_tape * ((I.n + I.m + 1) * (I.iters + 1)) * (logScale x) ^ d_tC
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C_tape]; omega))
  let stateAt (t : ℕ) (pre : List Bool) : SDDLoopState :=
    let z0 := List.replicate I.n 0
    sddIterState circRun ((I.iters, 0, 0), (z0, z0), (prep, pre.map fun b => if b then 1 else 0)) t
  let pairBad (zpzn : List ℕ × List ℕ) (sl : List Bool) : Prop :=
    let res := sddResidual (prep, zpzn.1, zpzn.2)
    if _hr0 : res.2.2 = 0 then False
    else
      let hr_v := validGridResidual_of_sddResidual I hV hprep zpzn.1 zpzn.2
      let cIn := I.stepCircInput hV hr_v
      Classical.choose (hCircRisk cIn sliceLen (hslice_ge_need hr_v)) sl
  let condBad (t : ℕ) (pre : List Bool) (sl : List Bool) : Prop :=
    pairBad (stateAt t pre).2.1 sl
  let stepBad (t : ℕ) (bs : List Bool) : Prop :=
    condBad t (bs.take (t * sliceLen)) ((bs.drop (t * sliceLen)).take sliceLen)
  let badTotal (bs : List Bool) : Prop := ∃ t < I.iters, stepBad t bs
  refine ⟨badTotal, ?_, ?_⟩
  · refine sddRisk_union_bound I hV stepBad fun t ht => ?_
    have hoff : t * sliceLen + sliceLen ≤ N := by
      have : (t + 1) * sliceLen ≤ I.iters * sliceLen := Nat.mul_le_mul_right _ ht
      have : t * sliceLen + sliceLen = (t + 1) * sliceLen := by ring
      omega
    exact tapeFraction_cond_slice_le (t * sliceLen) sliceLen N hoff (condBad t)
      (1 / (I.R : ℝ) ^ (a + 2))
      (fun pre _ => sddRisk_step_frac hCircRisk I hV hprep sliceLen hslice_ge_need (stateAt t pre))
  · intro bs hbs hnotbad
    have hgood : ∀ t < I.iters, ¬ stepBad t bs := fun t ht hst => hnotbad ⟨t, ht, hst⟩
    set xs := bs.map fun b => if b then 1 else 0
    set z0 := List.replicate I.n 0
    set s0 : SDDLoopState := ((I.iters, 0, 0), (z0, z0), (prep, xs))
    have hall_ok : ∀ t ≤ I.iters, (sddIterState circRun s0 t).1.2.2 = 0 ∧
        (sddIterState circRun s0 t).1.2.1 = t ∧
        (sddIterState circRun s0 t).2.2.1 = prep ∧
        (sddIterState circRun s0 t).2.2.2 = xs := by
      intro t
      induction t with
      | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
      | succ t ih =>
        intro ht_le
        obtain ⟨hf_t, hidx_t, hp_t, hxs_t⟩ := ih (by omega)
        have hnb_t : ¬ stepBad t bs := hgood t (by omega)
        have hpre_eq : (stateAt t (bs.take (t * sliceLen))).2.1 = (sddIterState circRun s0 t).2.1 := by
          have hlt1 : t * sliceLen ≤ (bs.take (t * sliceLen)).length := by
            have : t * sliceLen ≤ I.iters * sliceLen := Nat.mul_le_mul_right _ (by omega)
            simp; omega
          have hlt2 : t * sliceLen ≤ bs.length := by
            have : t * sliceLen ≤ I.iters * sliceLen := Nat.mul_le_mul_right _ (by omega)
            omega
          have htk : (bs.take (t * sliceLen)).take (t * sliceLen) = bs.take (t * sliceLen) := by
            rw [List.take_take, Nat.min_self]
          exact (sddIterState_tape_prefix circRun prep I.n I.iters
            (bs.take (t * sliceLen)) bs t hlt1 hlt2 htk).2.1
        set st_t := sddIterState circRun s0 t
        set res := sddResidual (prep, st_t.2.1.1, st_t.2.1.2)
        have hres_same : sddResidual (prep, (stateAt t (bs.take (t * sliceLen))).2.1.1,
            (stateAt t (bs.take (t * sliceLen))).2.1.2) = res := by
          rw [hpre_eq]
        have hnext_env := sddStepFn_preserves_env circRun st_t
        have hidx_next : (sddStepFn circRun st_t).1.2.1 = t + 1 := by
          unfold sddStepFn; dsimp only; split_ifs <;> simp [hidx_t]
        refine ⟨?_, hidx_next, by rw [sddIterState, hnext_env.1, hp_t],
          by rw [sddIterState, hnext_env.1, hxs_t]⟩
        change (sddStepFn circRun st_t).1.2.2 = 0
        unfold sddStepFn
        dsimp only
        rw [hp_t, hxs_t, hidx_t]
        by_cases hr0 : res.2.2 = 0
        · rw [if_pos hr0]; exact hf_t
        · rw [if_neg hr0]
          let hr_v := validGridResidual_of_sddResidual I hV hprep st_t.2.1.1 st_t.2.1.2
          let cIn := I.stepCircInput hV hr_v
          have hspec := Classical.choose_spec (hCircRisk cIn sliceLen (hslice_ge_need hr_v))
          have hoff : t * sliceLen + sliceLen ≤ bs.length := by
            have : (t + 1) * sliceLen ≤ I.iters * sliceLen := Nat.mul_le_mul_right _ ht_le
            have : t * sliceLen + sliceLen = (t + 1) * sliceLen := by ring
            omega
          have hsl_len : ((bs.drop (t * sliceLen)).take sliceLen).length = sliceLen := by
            simp; omega
          have hnb_st : ¬ pairBad st_t.2.1 ((bs.drop (t * sliceLen)).take sliceLen) := by
            dsimp only [stepBad, condBad] at hnb_t
            rwa [hpre_eq] at hnb_t
          dsimp only [pairBad] at hnb_st
          have hr0' : (sddResidual (prep, st_t.2.1.1, st_t.2.1.2)).2.2 ≠ 0 := hr0
          rw [dif_neg hr0'] at hnb_st
          have hflag_c := hspec.2 ((bs.drop (t * sliceLen)).take sliceLen) hsl_len hnb_st
          have hemit' : sddEmitCirc (prep, res.1, res.2.1, res.2.2) =
              Formalgo.Code.encode (Value := ℕ) (PublicInput.encode cIn) :=
            sddEmitCirc_eq_encode I hV hprep res.1 res.2.1 res.2.2 hr_v
          have hsl_eq := sliceBitOffset_of_bools (t * sliceLen) sliceLen bs hoff
          have hy1 : (circRun (sddEmitCirc (prep, res.1, res.2.1, res.2.2),
              sliceBitOffset ((t * sliceLen, sliceLen), xs))).1 = 1 := by
            dsimp only [xs]
            rw [hemit', hsl_eq]
            exact hflag_c
          have hy_pos : 0 < (circRun (sddEmitCirc (prep, res.1, res.2.1, res.2.2),
              sliceBitOffset ((t * sliceLen, sliceLen), xs))).2.1 := by
            have hacc := hCircSound cIn (sliceBitOffset ((t * sliceLen, sliceLen), xs))
            have h1 := hy1; rw [hemit'] at h1
            have ha := hacc h1
            rw [hemit']
            exact ha.1
          have hok_both : (circRun (sddEmitCirc (prep, res.1, res.2.1, res.2.2),
              sliceBitOffset ((t * sliceLen, sliceLen), xs))).1 = 1 ∧
              0 < (circRun (sddEmitCirc (prep, res.1, res.2.1, res.2.2),
              sliceBitOffset ((t * sliceLen, sliceLen), xs))).2.1 := ⟨hy1, hy_pos⟩
          rw [if_pos hok_both]
    have hrun_eq : ∀ k ≤ I.iters,
        Countdown.run sddLoopFlag (sddStepFn circRun) k (sddIterState circRun s0 (I.iters - k)) =
          sddIterState circRun s0 I.iters := by
      intro k
      induction k with
      | zero => intro _; simp [Countdown.run]
      | succ k ih =>
        intro hk
        simp only [Countdown.run, sddLoopFlag]
        rw [if_pos (hall_ok (I.iters - (k + 1)) (by omega)).1]
        have hstep_eq : sddStepFn circRun (sddIterState circRun s0 (I.iters - (k + 1))) =
            sddIterState circRun s0 (I.iters - k) := by
          have : I.iters - k = (I.iters - (k + 1)) + 1 := by omega
          rw [this]; rfl
        rw [hstep_eq]
        exact ih (by omega)
    have hfin0 := hrun_eq I.iters le_rfl
    simp only [Nat.sub_self, sddIterState] at hfin0
    unfold sddRunFn
    dsimp only [Countdown.output, sddLoopRem]
    rw [hprep.n_eq, hprep.iters_eq]
    have hfin_eq' : Countdown.run sddLoopFlag (sddStepFn circRun) I.iters
        ((I.iters, 0, 0), (List.replicate I.n 0, List.replicate I.n 0), (prep, xs)) =
        sddIterState circRun s0 I.iters := hfin0
    rw [hfin_eq', if_pos (hall_ok I.iters le_rfl).1]

/-- **Main Compiled Word-RAM SDD Linear Solver (`sddSolverRegion a`)**:
Self-contained `Õ((n + m + 1) · iters)` compiled `VerifiedRegion` over `circSolverRegion (a + 2)`:
- unconditional soundness (`(run (raw, xs)).1 = 1 → x.accepts (run (raw, xs))`),
- binary flag (`0 ∨ 1`),
- unconditional near-linear cost `O((n + m + 1) · (iters + 1) · polylog R)`,
- polynomial output `inputMetric`,
- failure probability `≤ 1 / R^a` on any tape length `N ≥ tapeNeed`. -/
theorem sddSolverRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output)
      (R_reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost C_met d_met : ℕ),
      ∀ (x : SDDInput),
        let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
        let tapeNeed := C_tape * PublicInput.size x * (logScale x) ^ d_tape
        (∀ xs : List ℕ, (run (raw, xs)).1 = 1 → x.accepts (run (raw, xs))) ∧
        (∀ xs : List ℕ, (run (raw, xs)).1 = 0 ∨ (run (raw, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          R_reg.plan.cost (raw, xs) ≤
            C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
        (∀ xs : List ℕ,
          inputMetric (run (raw, xs)) ≤
            C_met * (inputMetric raw + inputMetric xs + PublicInput.R x + 2) ^ d_met) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (Formalgo.Algorithms.BlockConvexFlow.tapeFraction N bad : ℝ) ≤
              1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              (run (raw, bs.map fun b => if b then 1 else 0)).1 = 1) := by
  obtain ⟨circRun, R_circ, C_tC, d_tC, C_cC, d_cC, _, _, hCirc⟩ := circSolverRegion (a + 2)
  let C_log : ℕ := 24000000 + 2 * 6 + 3
  let C_tape : ℕ := 450 * C_tC * C_log ^ d_tC + 1
  let d_tape : ℕ := d_tC
  let d_cost : ℕ := max (d_tC + d_cC) 1
  let C_step : ℕ := 450 * C_cC * (C_tC * C_log ^ d_tC + 2) * C_log ^ d_cC +
    3000 * C_tC * C_log ^ d_tC + 1000
  let C_cost : ℕ := C_step + 200 * C_log + C_tC + 2 * d_tC + 350
  refine ⟨sddRunFn C_tC d_tC circRun, sddFullRegion C_tC d_tC R_circ,
    C_tape, d_tape, C_cost, d_cost, 10000, 12, ?_⟩
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun xs hflag => sddSolver_sound (fun c sl => (hCirc c).1 sl) x xs hflag
  · intro xs; unfold sddRunFn; dsimp only; split_ifs <;> simp
  · exact fun xs => sddSolver_cost R_circ (fun c sl => (hCirc c).2.2.1 sl) x xs
  · exact fun xs => sddSolver_metric circRun x xs
  · exact fun N hN => sddSolver_risk (fun c sl => (hCirc c).1 sl)
      (fun c M hM => (hCirc c).2.2.2.2 M hM) x N hN

end BlockFlow.Word.DirectedSpectral
