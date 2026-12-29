import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SketchMath
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SDDRegion
import Engine.Library.PublicPowerRegion
import MachineKit.FixedPolynomialRegion

set_option linter.all false

/-!
# Compiled Word-RAM Sketch Kernels (`SketchKernels.lean`)
Startup `natSqrtRegion`, `SketchInstance`/`SketchInput`, `approxInvSqrtPiLoopRegion`,
`sketchSDDEmitKeepRegion`, `sketchPreprocessRegion`, `sketchNormKeepRegion`,
`sketchInitYRegion`, `sketchPackRegion`, plus their local specs and cost bounds.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open BlockFlow.Word.Program
open BlockFlow.Word.Applications.Direct
open BlockFlow.Word.Params.Primitives
open scoped Matrix

private theorem skFixedPowerKeep_cost (d x : ℕ) :
    (VerifiedRegion.fixedPowerKeep d).plan.cost x = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (VerifiedRegion.fixedPowerKeep d).plan.cost x + 1 = d + 1 + 1
    omega

private theorem skFixedPower_cost (d x : ℕ) :
    (VerifiedRegion.fixedPower d).plan.cost x = d + 2 := by
  change (VerifiedRegion.fixedPowerKeep d).plan.cost x + 1 = d + 2
  rw [skFixedPowerKeep_cost]

private theorem skFixedScaleKeep_cost_le (c x : ℕ) :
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

private theorem skFixedScale_cost_le (c x : ℕ) :
    (VerifiedRegion.fixedScale c).plan.cost x ≤ c + 2 := by
  change (VerifiedRegion.fixedScaleKeep c).plan.cost x + 1 ≤ c + 2
  have := skFixedScaleKeep_cost_le c x
  omega

private theorem skCeilLogRegion_cost (n : ℕ) :
    ceilLogRegion.plan.cost n = 2 * n.log2 + 6 := rfl

private theorem nat_clog_two_le_log2_add_one (x : ℕ) :
    Nat.clog 2 x ≤ x.log2 + 1 := by
  by_cases hx : x = 0
  · subst hx; decide
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact Nat.le_of_lt (Nat.lt_log2_self)

private theorem nat_log2_two_mul_add_one_le (a : ℕ) (ha : 1 ≤ a) :
    (2 * a + 1).log2 ≤ a.log2 + 1 := by
  have h1 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 * a + 1 < 2 ^ (a.log2 + 2) := by rw [pow_succ']; omega
  have hne : 2 * a + 1 ≠ 0 := by omega
  by_contra hgt
  push Not at hgt
  have hge : a.log2 + 2 ≤ (2 * a + 1).log2 := by omega
  have hpow : 2 ^ (a.log2 + 2) ≤ 2 ^ (2 * a + 1).log2 :=
    Nat.pow_le_pow_right (by decide) hge
  have hle : 2 ^ (2 * a + 1).log2 ≤ 2 * a + 1 := Nat.log2_self_le hne
  omega

/-! ## 1. Exact Compiled Integer Square Root `natSqrtRegion` (`O(log (x + 1) + 1)`) -/

private abbrev SqrtState := ℕ × ℕ × ℕ × ℕ
-- `(rem, x, lo, hi)`
private def sqrtRem (s : SqrtState) : ℕ := s.1
private def sqrtDone (_ : SqrtState) : ℕ := 0
private def sqrtStep (s : SqrtState) : SqrtState :=
  let rem := s.1; let x := s.2.1; let lo := s.2.2.1; let hi := s.2.2.2
  let mid := (lo + hi) / 2
  if mid * mid ≤ x then (rem - 1, x, mid, hi) else (rem - 1, x, lo, mid)

private noncomputable def sqrtStepReg : VerifiedRegion sqrtStep := verified_action(sqrtStep)
private noncomputable def sqrtProbe : CheckedProbe (Countdown.more sqrtRem sqrtDone) :=
  compile_checked_probe(Countdown.more sqrtRem sqrtDone)

private def sqrtBound : IterationBound (Kernel.call sqrtStep sqrtStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h1; omega
    exact ⟨hm, by simpa using h1, h21, h221, h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hx, hlo, hhi⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hlov := SizeOK.nat_iff.mp hlo
    have hhiv := SizeOK.nat_iff.mp hhi
    unfold sqrtStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hx, SizeOK.nat_iff.mpr (by omega), hhi⟩
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hx, hlo, SizeOK.nat_iff.mpr (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hx, hlo, hhi⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
      SizeOK.pair_iff.mpr ⟨hx.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hlo.widen (by omega), hhi.widen (by omega)⟩⟩⟩

private instance : Growth sqrtRem := by unfold sqrtRem; infer_instance
private noncomputable def sqrtLoopReg :
    VerifiedRegion (Countdown.output sqrtRem sqrtDone sqrtStep) :=
  VerifiedRegion.countdown sqrtRem sqrtDone sqrtStep sqrtStepReg sqrtProbe
    (fun s _ => by unfold sqrtStep sqrtRem; dsimp only; split_ifs <;> rfl) sqrtBound

private theorem sqrtStep_inv (x : ℕ) :
    ∀ (rem lo hi : ℕ), lo * lo ≤ x → x < hi * hi → hi - lo ≤ 2 ^ rem →
      (Countdown.run sqrtDone sqrtStep rem (rem, x, lo, hi)).2.2.1 = Nat.sqrt x := by
  intro rem
  induction rem with
  | zero =>
    intro lo hi hlo hhi hgap
    simp only [Countdown.run, pow_zero] at hgap ⊢
    have hlt : lo < hi := by nlinarith
    have heq : hi = lo + 1 := by omega
    subst heq
    exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩
  | succ rem ih =>
    intro lo hi hlo hhi hgap
    simp only [Countdown.run, sqrtDone, ↓reduceIte, sqrtStep]
    set mid := (lo + hi) / 2
    have hle : lo ≤ hi := by nlinarith
    have hgap1 : hi - mid ≤ 2 ^ rem := by rw [pow_succ] at hgap; omega
    have hgap2 : mid - lo ≤ 2 ^ rem := by rw [pow_succ] at hgap; omega
    split_ifs with hmid
    · exact ih mid hi hmid hhi hgap1
    · exact ih lo mid hlo (Nat.lt_of_not_ge hmid) hgap2

theorem countdown_charge_le_const_one' {A : Type} (flag : A → ℕ) (step : A → A)
    (k : ℕ) (s : A) :
    Countdown.charge flag step (fun _ => 1) k s ≤ 3 * k + 1 := by
  induction k generalizing s with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    simp only [Countdown.charge]
    split_ifs
    · have := ih (step s); omega
    · omega

theorem countdown_charge_le_of_bound' {A : Type} (flag : A → ℕ) (step : A → A)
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
      rw [Nat.succ_mul]; omega
    · omega

/-- Compiled exact `O(log (x + 1) + 1)` integer square root region `x ↦ Nat.sqrt x`. -/
noncomputable def natSqrtRegion : VerifiedRegion Nat.sqrt :=
  (((((verified_action(fun x : ℕ => (x + 1, (x, x))))
      |>.thenDo (ceilLogRegion.first (ℕ × ℕ)))
      |>.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ) => (z.2.1, ((z.1 + 1) / 2, z.2.2)))))
      |>.thenDo (sqrtApproxRegion.first (ℕ × ℕ)))
      |>.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ) => ((z.2.1, z.2.2, 0, z.1) : SqrtState)))
      |>.thenDo sqrtLoopReg
      |>.thenDo (verified_action(fun s : SqrtState => s.2.2.1))).congr (fun x => by
    dsimp only [Countdown.output, sqrtRem]
    apply sqrtStep_inv x ((Nat.clog 2 (x + 1) + 1) / 2) 0 (sqrtApprox x) (by simp)
    · have hge := sqrtApprox_ge x
      have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := by simpa [sq] using Nat.lt_succ_sqrt' x
      have hmul : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ sqrtApprox x * sqrtApprox x :=
        Nat.mul_le_mul hge hge
      omega
    · simp [sqrtApprox])

private theorem sqrtLoopReg_cost (s : SqrtState) :
    sqrtLoopReg.plan.cost s ≤ 3 * s.1 + 1 :=
  countdown_charge_le_const_one' sqrtDone sqrtStep s.1 s

theorem natSqrtRegion_cost (x : ℕ) :
    natSqrtRegion.plan.cost x ≤ 10 * (x + 1).log2 + 2 * (2 * (x + 1) + 1).log2 + 50 := by
  have hs := sqrtApproxRegion_cost x
  have hl := sqrtLoopReg_cost ((Nat.clog 2 (x + 1) + 1) / 2, x, 0, sqrtApprox x)
  have hc : Nat.clog 2 (x + 1) ≤ (x + 1).log2 + 1 := nat_clog_two_le_log2_add_one (x + 1)
  dsimp only [natSqrtRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  rw [skCeilLogRegion_cost]
  dsimp only at hl
  omega

theorem natSqrtRegion_cost_clog (x : ℕ) :
    natSqrtRegion.plan.cost x ≤ 12 * Nat.clog 2 (x + 1) + 52 := by
  have h1 := natSqrtRegion_cost x
  have h2 := nat_log2_two_mul_add_one_le (x + 1) (Nat.succ_pos x)
  have h3 : (x + 1).log2 ≤ Nat.clog 2 (x + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 (x + 1)
  omega

/-! ## 2. Flat Rational Sketch Instance (`SketchInstance`, `SketchInput`) -/

/-- Flat rational input to one MMWU matrix-exponential sketch round (THEORY.md §4.4):
- Directed graph `(n, m, tail, head)` with `n ≥ 2` vertices,
- Positive vertex probability measure `π(v) = piNum v / D_π` (`∑_v piNum v = D_π`),
- Positive MMWU scalars `σ = σNum / σDen`, `ε₀ = ε₀Num / ε₀Den`, `κ = κNum / κDen`,
  `η = ηNum / ηDen`, sketch accuracy `ζ = 1 / D_ζ` (`4 ≤ D_ζ`),
- `t` past sparse rounds `(xNum s e / D_x, dNum s v / D_d)`. -/
structure SketchInstance where
  n : ℕ
  m : ℕ
  t : ℕ
  D_π : ℕ
  σNum : ℕ
  σDen : ℕ
  ε₀Num : ℕ
  ε₀Den : ℕ
  κNum : ℕ
  κDen : ℕ
  ηNum : ℕ
  ηDen : ℕ
  D_x : ℕ
  D_d : ℕ
  D_ζ : ℕ
  tail : Fin m → Fin n
  head : Fin m → Fin n
  piNum : Fin n → ℕ
  xNum : Fin t → Fin m → ℕ
  dNum : Fin t → Fin n → ℕ

namespace SketchInstance

variable (S : SketchInstance)

def digraph : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph S.n S.m := ⟨S.tail, S.head⟩

noncomputable def σReal : ℝ := (S.σNum : ℝ) / S.σDen
noncomputable def ε₀Real : ℝ := (S.ε₀Num : ℝ) / S.ε₀Den
noncomputable def κReal : ℝ := (S.κNum : ℝ) / S.κDen
noncomputable def ηReal : ℝ := (S.ηNum : ℝ) / S.ηDen
noncomputable def ζReal : ℝ := 1 / (S.D_ζ : ℝ)
noncomputable def xReal (s : Fin S.t) (e : Fin S.m) : ℝ := (S.xNum s e : ℝ) / S.D_x
noncomputable def dReal (s : Fin S.t) (v : Fin S.n) : ℝ := (S.dNum s v : ℝ) / S.D_d

def xMaxNum : ℕ := Finset.univ.sup fun s : Fin S.t => Finset.univ.sup (S.xNum s)
def dMaxNum : ℕ := Finset.univ.sup fun s : Fin S.t => Finset.univ.sup (S.dNum s)

/-- Number of matrix-exponential segments `b = max 1 ⌈η t / 2⌉`. -/
def numSegs : ℕ := max 1 ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen))

/-- Public scale parameter `R ≥ 2`. -/
def R : ℕ :=
  2 + S.n + S.m + S.t + S.D_π + S.σNum + S.σDen + S.ε₀Num + S.ε₀Den +
    S.κNum + S.κDen + S.ηNum + S.ηDen + S.D_x + S.D_d + S.D_ζ + S.xMaxNum + S.dMaxNum

/-- Common integer denominator for all grounded Laplacians `M_s = Π + A_s`. -/
def sddDM : ℕ := S.D_π * S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d

/-- Ground weight numerator of `M_s` at vertex `v` over `sddDM`. -/
def sddGNum (s : Fin S.t) (v : Fin S.n) : ℕ :=
  S.piNum v * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d) +
    S.dNum s v * (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)

/-- Edge weight numerator of `M_s` at edge `e` over `sddDM`. -/
def sddWNum (s : Fin S.t) (e : Fin S.m) : ℕ :=
  S.xNum s e * (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)

/-- Well-formedness of `SketchInstance`. -/
structure Valid : Prop where
  n_ge2 : 2 ≤ S.n
  D_π_pos : 1 ≤ S.D_π
  σNum_pos : 1 ≤ S.σNum
  σDen_pos : 1 ≤ S.σDen
  ε₀Den_pos : 1 ≤ S.ε₀Den
  κNum_pos : 1 ≤ S.κNum
  κDen_pos : 1 ≤ S.κDen
  ηNum_pos : 1 ≤ S.ηNum
  ηDen_pos : 1 ≤ S.ηDen
  D_x_pos : 1 ≤ S.D_x
  D_d_pos : 1 ≤ S.D_d
  D_ζ_ge4 : 4 ≤ S.D_ζ
  piNum_pos : ∀ v : Fin S.n, 1 ≤ S.piNum v
  piNum_sum : ∑ v : Fin S.n, S.piNum v = S.D_π

/-- Induced `ProbMeasure S.n` from `S.Valid`. -/
noncomputable def probMeasure (h : S.Valid) : ProbMeasure S.n where
  weight v := (S.piNum v : ℝ) / S.D_π
  pos v := div_pos (by exact_mod_cast (show 0 < S.piNum v by have := h.piNum_pos v; omega))
    (by exact_mod_cast (show 0 < S.D_π by have := h.D_π_pos; omega))
  sum_eq_one := by
    rw [← Finset.sum_div]
    have hsum : (∑ v : Fin S.n, (S.piNum v : ℝ)) = (S.D_π : ℝ) := by exact_mod_cast h.piNum_sum
    rw [hsum, div_self (by exact_mod_cast Nat.ne_of_gt h.D_π_pos)]

theorem Valid.R_ge_two {S : SketchInstance} (_h : S.Valid) : 2 ≤ S.R := by unfold R; omega

theorem Valid.sddDM_pos {S : SketchInstance} (h : S.Valid) : 1 ≤ S.sddDM := by
  unfold sddDM
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos h.D_π_pos h.σNum_pos) h.κNum_pos) h.ε₀Den_pos) h.D_x_pos) h.D_d_pos

theorem Valid.sddGNum_pos {S : SketchInstance} (h : S.Valid) (s : Fin S.t) (v : Fin S.n) :
    1 ≤ S.sddGNum s v := by
  unfold sddGNum
  have h1 : 1 ≤ S.piNum v * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d) :=
    Nat.mul_pos (h.piNum_pos v) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos h.σNum_pos h.κNum_pos) h.ε₀Den_pos) h.D_x_pos) h.D_d_pos)
  omega

/-- Exact matrix identity: the rational `SDDInstance` weights `(sddGNum s, sddWNum s) / sddDM`
equal `Π + A_s` identically! -/
theorem Valid.sddMatrix_eq {S : SketchInstance} (h : S.Valid) (s : Fin S.t) :
    groundedLaplacian (fun v => (S.sddGNum s v : ℝ) / S.sddDM) S.tail S.head
        (fun e => (S.sddWNum s e : ℝ) / S.sddDM) =
      piDiag (S.probMeasure h) +
        regLaplacian S.digraph S.σReal S.ε₀Real S.κReal (S.xReal s) (S.dReal s) := by
  rw [piDiag_add_regLaplacian_eq_grounded]
  unfold digraph
  congr 1
  · funext v
    unfold sddGNum sddDM probMeasure ε₀Real κReal dReal
    dsimp only
    push_cast
    have hDπ : (S.D_π : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_π_pos
    have hσN : (S.σNum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.σNum_pos
    have hκN : (S.κNum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.κNum_pos
    have hκD : (S.κDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.κDen_pos
    have hεD : (S.ε₀Den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.ε₀Den_pos
    have hDx : (S.D_x : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_x_pos
    have hDd : (S.D_d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_d_pos
    field_simp [hDπ, hσN, hκN, hκD, hεD, hDx, hDd]
  · funext e
    unfold sddWNum sddDM σReal xReal
    push_cast
    have hDπ : (S.D_π : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_π_pos
    have hσN : (S.σNum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.σNum_pos
    have hσD : (S.σDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.σDen_pos
    have hκN : (S.κNum : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.κNum_pos
    have hεD : (S.ε₀Den : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.ε₀Den_pos
    have hDx : (S.D_x : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_x_pos
    have hDd : (S.D_d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.D_d_pos
    field_simp [hDπ, hσN, hσD, hκN, hεD, hDx, hDd]

/-- Flat section encoding of `SketchInstance`:
- Section 0: 1 header row `[n, m, t, D_π, σNum, σDen, ε₀Num, ε₀Den, κNum, κDen, ηNum, ηDen, D_x, D_d, D_ζ]` (15 words)
- Section 1: `n` rows `[piNum v]`
- Section 2: `m` rows `[tail e, head e]`
- Section 3: `t * m` rows `[xNum s e]` (indexed `s * m + e`)
- Section 4: `t * n` rows `[dNum s v]` (indexed `s * n + v`). -/
def sections : List (List (List ℕ)) :=
  [ [[S.n, S.m, S.t, S.D_π, S.σNum, S.σDen, S.ε₀Num, S.ε₀Den,
      S.κNum, S.κDen, S.ηNum, S.ηDen, S.D_x, S.D_d, S.D_ζ]],
    List.ofFn fun v : Fin S.n => [S.piNum v],
    List.ofFn fun e : Fin S.m => [(S.tail e).val, (S.head e).val],
    List.ofFn fun idx : Fin (S.t * S.m) =>
      if hm : S.m = 0 then [0]
      else [S.xNum ⟨idx.val / S.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.m S.t]; exact idx.isLt)⟩
                   ⟨idx.val % S.m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩],
    List.ofFn fun idx : Fin (S.t * S.n) =>
      if hn : S.n = 0 then [0]
      else [S.dNum ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.n S.t]; exact idx.isLt)⟩
                   ⟨idx.val % S.n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩] ]

theorem sections_injective : Function.Injective sections := by
  rintro ⟨n, m, t, Dπ, sN, sD, eN, eD, kN, kD, hN, hD, Dx, Dd, Dζ, tl, hd, pi, x, d⟩
    ⟨n', m', t', Dπ', sN', sD', eN', eD', kN', kD', hN', hD', Dx', Dd', Dζ', tl', hd', pi', x', d'⟩ heq
  simp only [sections, List.cons.injEq, and_true] at heq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hpi, hed, hx, hdSec⟩ := heq
  have hpi := List.ofFn_injective hpi
  have hed := List.ofFn_injective hed
  have hx := List.ofFn_injective hx
  have hdSec := List.ofFn_injective hdSec
  have hpi_eq : pi = pi' := funext fun v => by
    have := congrFun hpi v; simp only [List.cons.injEq, and_true] at this; exact this
  have htl_eq : tl = tl' := funext fun e => Fin.ext (by
    have := congrFun hed e; simp only [List.cons.injEq, and_true] at this; exact this.1)
  have hhd_eq : hd = hd' := funext fun e => Fin.ext (by
    have := congrFun hed e; simp only [List.cons.injEq, and_true] at this; exact this.2)
  have hx_eq : x = x' := funext fun s => funext fun e => by
    have hm : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt e.isLt)
    have hlt : s.val * m + e.val < t * m := by
      have hs := s.isLt; have he := e.isLt
      calc s.val * m + e.val < s.val * m + m := Nat.add_lt_add_left he _
        _ = (s.val + 1) * m := by ring
        _ ≤ t * m := Nat.mul_le_mul_right m hs
    have := congrFun hx ⟨s.val * m + e.val, hlt⟩
    simp only [dif_neg hm, List.cons.injEq, and_true] at this
    have hdiv : (s.val * m + e.val) / m = s.val := by
      rw [Nat.mul_comm s.val m, Nat.mul_add_div (Nat.pos_of_ne_zero hm), Nat.div_eq_of_lt e.isLt, Nat.add_zero]
    have hmod : (s.val * m + e.val) % m = e.val := by
      rw [Nat.mul_comm s.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    simpa only [Fin.mk_eq_mk, hdiv, hmod, Fin.eta] using this
  have hd_eq : d = d' := funext fun s => funext fun v => by
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt v.isLt)
    have hlt : s.val * n + v.val < t * n := by
      have hs := s.isLt; have hv := v.isLt
      calc s.val * n + v.val < s.val * n + n := Nat.add_lt_add_left hv _
        _ = (s.val + 1) * n := by ring
        _ ≤ t * n := Nat.mul_le_mul_right n hs
    have := congrFun hdSec ⟨s.val * n + v.val, hlt⟩
    simp only [dif_neg hn, List.cons.injEq, and_true] at this
    have hdiv : (s.val * n + v.val) / n = s.val := by
      rw [Nat.mul_comm s.val n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (s.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm s.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simpa only [Fin.mk_eq_mk, hdiv, hmod, Fin.eta] using this
  subst hpi_eq htl_eq hhd_eq hx_eq hd_eq
  rfl

def witnessData : SketchInstance where
  n := 2
  m := 0
  t := 0
  D_π := 2
  σNum := 1
  σDen := 1
  ε₀Num := 1
  ε₀Den := 4
  κNum := 1
  κDen := 1
  ηNum := 1
  ηDen := 16
  D_x := 1
  D_d := 1
  D_ζ := 4
  tail := Fin.elim0
  head := Fin.elim0
  piNum := fun _ => 1
  xNum := fun s => Fin.elim0 s
  dNum := fun s => Fin.elim0 s

theorem witnessData_valid : witnessData.Valid where
  n_ge2 := le_rfl
  D_π_pos := by decide
  σNum_pos := le_rfl
  σDen_pos := le_rfl
  ε₀Den_pos := by decide
  κNum_pos := le_rfl
  κDen_pos := le_rfl
  ηNum_pos := le_rfl
  ηDen_pos := by decide
  D_x_pos := le_rfl
  D_d_pos := le_rfl
  D_ζ_ge4 := le_rfl
  piNum_pos := fun _ => le_rfl
  piNum_sum := by decide

/-- Exact flat header and table reads from `Code.encode (Value := ℕ) S.sections`. -/
theorem header_getD :
    let raw := Formalgo.Code.encode (Value := ℕ) S.sections
    raw.getD 3 0 = S.n ∧ raw.getD 4 0 = S.m ∧ raw.getD 5 0 = S.t ∧
    raw.getD 6 0 = S.D_π ∧ raw.getD 7 0 = S.σNum ∧ raw.getD 8 0 = S.σDen ∧
    raw.getD 9 0 = S.ε₀Num ∧ raw.getD 10 0 = S.ε₀Den ∧ raw.getD 11 0 = S.κNum ∧
    raw.getD 12 0 = S.κDen ∧ raw.getD 13 0 = S.ηNum ∧ raw.getD 14 0 = S.ηDen ∧
    raw.getD 15 0 = S.D_x ∧ raw.getD 16 0 = S.D_d ∧ raw.getD 17 0 = S.D_ζ := by
  intro raw
  have hs : raw = 5 :: 1 :: 15 :: S.n :: S.m :: S.t :: S.D_π :: S.σNum :: S.σDen ::
      S.ε₀Num :: S.ε₀Den :: S.κNum :: S.κDen :: S.ηNum :: S.ηDen :: S.D_x :: S.D_d :: S.D_ζ ::
      (encodeSec (List.ofFn fun v : Fin S.n => [S.piNum v]) ++
       encodeSec (List.ofFn fun e : Fin S.m => [(S.tail e).val, (S.head e).val]) ++
       encodeSec (List.ofFn fun idx : Fin (S.t * S.m) =>
         if hm : S.m = 0 then [0]
         else [S.xNum ⟨idx.val / S.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.m S.t]; exact idx.isLt)⟩
                      ⟨idx.val % S.m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩]) ++
       encodeSec (List.ofFn fun idx : Fin (S.t * S.n) =>
         if hn : S.n = 0 then [0]
         else [S.dNum ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.n S.t]; exact idx.isLt)⟩
                      ⟨idx.val % S.n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩])) := by
    change Formalgo.Code.encode (Value := ℕ) S.sections = _
    rw [code_encode_sections]
    simp [sections, encodeSec, List.append_assoc]
  rw [hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact reads for `piNum`, `(tail, head)`, `xNum`, and `dNum` from `Code.encode S.sections`. -/
theorem tables_getD :
    let raw := Formalgo.Code.encode (Value := ℕ) S.sections
    let oPi := 19
    let oEd := 20 + 2 * S.n
    let oX := 21 + 2 * S.n + 3 * S.m
    let oD := 22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m)
    (∀ v : Fin S.n, raw.getD (oPi + 2 * v.val + 1) 0 = S.piNum v) ∧
    (∀ e : Fin S.m, raw.getD (oEd + 3 * e.val + 1) 0 = (S.tail e).val ∧
                    raw.getD (oEd + 3 * e.val + 2) 0 = (S.head e).val) ∧
    (∀ (s : Fin S.t) (e : Fin S.m), raw.getD (oX + 2 * (s.val * S.m + e.val) + 1) 0 = S.xNum s e) ∧
    (∀ (s : Fin S.t) (v : Fin S.n), raw.getD (oD + 2 * (s.val * S.n + v.val) + 1) 0 = S.dNum s v) := by
  intro raw oPi oEd oX oD
  let sPi := (List.ofFn fun v : Fin S.n => [S.piNum v]).flatMap (fun r => r.length :: r)
  let sEd := (List.ofFn fun e : Fin S.m => [(S.tail e).val, (S.head e).val]).flatMap (fun r => r.length :: r)
  let fX : Fin (S.t * S.m) → List ℕ := fun idx =>
    if hm : S.m = 0 then [0]
    else [S.xNum ⟨idx.val / S.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.m S.t]; exact idx.isLt)⟩
                 ⟨idx.val % S.m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩]
  let fD : Fin (S.t * S.n) → List ℕ := fun idx =>
    if hn : S.n = 0 then [0]
    else [S.dNum ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.n S.t]; exact idx.isLt)⟩
                 ⟨idx.val % S.n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩]
  let sX := (List.ofFn fX).flatMap (fun r => r.length :: r)
  let sD := (List.ofFn fD).flatMap (fun r => r.length :: r)
  have hlPi : sPi.length = S.n * 2 := flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hlEd : sEd.length = S.m * 3 := flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hlX : sX.length = (S.t * S.m) * 2 :=
    flatMap_ofFn_uniform_length fX (fun _ => by unfold fX; split_ifs <;> rfl)
  have hlD : sD.length = (S.t * S.n) * 2 :=
    flatMap_ofFn_uniform_length fD (fun _ => by unfold fD; split_ifs <;> rfl)
  have hraw : raw = 5 :: 1 :: 15 :: S.n :: S.m :: S.t :: S.D_π :: S.σNum :: S.σDen ::
      S.ε₀Num :: S.ε₀Den :: S.κNum :: S.κDen :: S.ηNum :: S.ηDen :: S.D_x :: S.D_d :: S.D_ζ ::
      S.n :: (sPi ++ (S.m :: (sEd ++ ((S.t * S.m) :: (sX ++ ((S.t * S.n) :: sD)))))) := by
    change Formalgo.Code.encode (Value := ℕ) S.sections = _
    rw [code_encode_sections]
    simp [sections, encodeSec, sPi, sEd, sX, sD, fX, fD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    rw [hraw]
    have hidx : oPi + 2 * v.val + 1 = (v.val * 2 + 1 + 0) + 19 := by dsimp [oPi]; omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlt : v.val * 2 + 1 + 0 < sPi.length := by rw [hlPi]; have := v.isLt; omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    simpa using flatMap_ofFn_uniform_getD (fun u : Fin S.n => [S.piNum u]) (fun _ => rfl) v 0 (by decide)
  · intro e
    have hget : ∀ j < 2, raw.getD (oEd + 3 * e.val + 1 + j) 0 = ([(S.tail e).val, (S.head e).val]).getD j 0 := by
      intro j hj
      rw [hraw]
      have hidx : oEd + 3 * e.val + 1 + j = (S.n * 2 + (e.val * 3 + 1 + j + 1)) + 19 := by dsimp [oEd]; omega
      rw [hidx]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hlPi]; omega), hlPi, Nat.add_sub_cancel_left,
        List.getElem?_cons_succ]
      have hlt : e.val * 3 + 1 + j < sEd.length := by rw [hlEd]; have := e.isLt; omega
      rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact flatMap_ofFn_uniform_getD (fun e' : Fin S.m => [(S.tail e').val, (S.head e').val])
        (fun _ => rfl) e j hj
    exact ⟨by simpa using hget 0 (by decide), by simpa using hget 1 (by decide)⟩
  · intro s e
    have hm : S.m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt e.isLt)
    have hlt_idx : s.val * S.m + e.val < S.t * S.m := by
      have hs := s.isLt; have he := e.isLt
      calc s.val * S.m + e.val < s.val * S.m + S.m := Nat.add_lt_add_left he _
        _ = (s.val + 1) * S.m := by ring
        _ ≤ S.t * S.m := Nat.mul_le_mul_right S.m hs
    let idx : Fin (S.t * S.m) := ⟨s.val * S.m + e.val, hlt_idx⟩
    rw [hraw]
    have hidx : oX + 2 * (s.val * S.m + e.val) + 1 =
        (S.n * 2 + (S.m * 3 + (idx.val * 2 + 1 + 0 + 1) + 1)) + 19 := by dsimp [oX, idx]; omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [hlPi]; omega), hlPi, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, List.getElem?_append_right (by rw [hlEd]; omega), hlEd,
      Nat.add_sub_cancel_left, List.getElem?_cons_succ]
    have hlt : idx.val * 2 + 1 + 0 < sX.length := by rw [hlX]; have := idx.isLt; omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    have hg := flatMap_ofFn_uniform_getD fX (fun _ => by unfold fX; split_ifs <;> rfl) idx 0 (by decide)
    change sX.getD (idx.val * 2 + 1 + 0) 0 = (fX idx).getD 0 0 at hg
    rw [hg]
    unfold fX
    rw [dif_neg hm]
    have hdiv : (s.val * S.m + e.val) / S.m = s.val := by
      rw [Nat.mul_comm s.val S.m, Nat.mul_add_div (Nat.pos_of_ne_zero hm), Nat.div_eq_of_lt e.isLt, Nat.add_zero]
    have hmod : (s.val * S.m + e.val) % S.m = e.val := by
      rw [Nat.mul_comm s.val S.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
    simp [idx, hdiv, hmod]
  · intro s v
    have hn : S.n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt v.isLt)
    have hlt_idx : s.val * S.n + v.val < S.t * S.n := by
      have hs := s.isLt; have hv := v.isLt
      calc s.val * S.n + v.val < s.val * S.n + S.n := Nat.add_lt_add_left hv _
        _ = (s.val + 1) * S.n := by ring
        _ ≤ S.t * S.n := Nat.mul_le_mul_right S.n hs
    let idx : Fin (S.t * S.n) := ⟨s.val * S.n + v.val, hlt_idx⟩
    rw [hraw]
    have hidx : oD + 2 * (s.val * S.n + v.val) + 1 =
        (S.n * 2 + (S.m * 3 + ((S.t * S.m) * 2 + (idx.val * 2 + 1 + 0 + 1) + 1) + 1)) + 19 := by
      dsimp [oD, idx]; omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [hlPi]; omega), hlPi, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, List.getElem?_append_right (by rw [hlEd]; omega), hlEd,
      Nat.add_sub_cancel_left, List.getElem?_cons_succ,
      List.getElem?_append_right (by rw [hlX]; omega), hlX, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
    have hg := flatMap_ofFn_uniform_getD fD (fun _ => by unfold fD; split_ifs <;> rfl) idx 0 (by decide)
    change sD.getD (idx.val * 2 + 1) 0 = (fD idx).getD 0 0 at hg
    rw [hg]
    unfold fD
    rw [dif_neg hn]
    have hdiv : (s.val * S.n + v.val) / S.n = s.val := by
      rw [Nat.mul_comm s.val S.n, Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (s.val * S.n + v.val) % S.n = v.val := by
      rw [Nat.mul_comm s.val S.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simp [idx, hdiv, hmod]

end SketchInstance

/-- Public valid sketch input subtype. -/
abbrev SketchInput := { S : SketchInstance // S.Valid }

instance : PublicInput SketchInput where
  encode x := x.1.sections
  injective _ _ h := Subtype.ext (SketchInstance.sections_injective h)
  witness := ⟨SketchInstance.witnessData, SketchInstance.witnessData_valid⟩
  R x := x.1.R
  size x := (x.1.n + x.1.m + 1) * (x.1.D_ζ ^ 2) * (x.1.numSegs + 1) * (x.1.t + 1)

/-- Output of the matrix-exponential sketcher (`Output` where `y.1 ∈ {0, 1}`, `y.2.1 = D_Y` is
the common `O(log R)`-bit denominator, `y.2.2.1 = [(k_JL, 0)]` carries the sketch dimension `k_JL`,
and `y.2.2.2` is the row-major `n * k_JL`-length list of signed numerators `(yPos, yNeg)` of the
centered Π-space matrix `Y ∈ ℝ^{n × k_JL}`). -/
def SketchInput.accepts (x : SketchInput) (y : Output) : Prop :=
  let S := x.1
  let h := x.2
  let π := S.probMeasure h
  let k := (y.2.2.1.getD 0 (0, 0)).1
  0 < y.2.1 ∧ 0 < k ∧ y.2.2.2.length = S.n * k ∧
  let Y : Matrix (Fin S.n) (Fin k) ℝ := fun v j =>
    readNumber y.2.1 (y.2.2.2.getD (v.val * k + j.val) (0, 0))
  piProj π * Y = Y ∧
  0 < piFrobSq π Y ∧
  let C := mmwuExpMatU S.digraph π S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
  let Bstar := NormedSpace.exp C * projU π
  let Q := (frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ)
  let fHat : Fin S.n → Fin k → ℝ := fun v j => Y v j / piFrobNorm π Y
  ∀ {x_c : Fin S.m → ℝ} {d_c : Fin S.n → ℝ}, (∀ e, 0 ≤ x_c e) → (∀ v, 0 ≤ d_c v) →
    |(compressedLoss S.digraph π S.σReal S.ε₀Real S.κReal x_c d_c * gramMatrix fHat).trace -
      (regLossMatrix S.digraph π S.σReal S.ε₀Real S.κReal x_c d_c * Q).trace| ≤ 4 * S.ζReal

/-! ## 3. Startup `approxInvSqrtPiRegion` and Fair-Bit Rademacher Matrix Construction -/

/-- Compiled `O(n · log R + 1)` region computing `q_num(v) = approxInvSqrtPiNum D_π (piNum v) D_q`
for all `v < n`. -/
private abbrev QInvState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
-- `((rem, v, D_π, D_q), (piL, qOut))`
private def qInvRem (s : QInvState) : ℕ := s.1.1
private def qInvDone (_ : QInvState) : ℕ := 0

private def qInvStepFn (s : QInvState) : QInvState :=
  let rem := s.1.1; let v := s.1.2.1; let D_π := s.1.2.2.1; let D_q := s.1.2.2.2
  let piL := s.2.1; let qOut := s.2.2
  let pv := piL.getD v 0
  let qv := if 0 < pv then approxInvSqrtPiNum D_π pv D_q else 0
  let qv' := if D_q * D_π ≤ qv then D_q * D_π else qv
  ((rem - 1, v + 1, D_π, D_q), (piL, qOut.set v qv'))

private noncomputable def qInvStepRegion : VerifiedRegion qInvStepFn :=
  (((verified_action(fun s : QInvState =>
      let pv := s.2.1.getD s.1.2.1 0
      let arg := if 0 < pv then (s.1.2.2.2 * s.1.2.2.2 * s.1.2.2.1) / pv else 0
      (arg, s)))
    |>.thenDo (natSqrtRegion.first QInvState))
    |>.thenDo (verified_action(fun z : ℕ × QInvState =>
      let s := z.2; let rem := s.1.1; let v := s.1.2.1
      let D_π := s.1.2.2.1; let D_q := s.1.2.2.2
      let pv := s.2.1.getD v 0
      let qv := if 0 < pv then z.1 else 0
      let cap := D_q * D_π
      let qv' := if cap ≤ qv then cap else qv
      (((rem - 1, v + 1, D_π, D_q), (s.2.1, s.2.2.set v qv')) : QInvState)))).congr (fun s => by
    unfold qInvStepFn approxInvSqrtPiNum
    simp only [sq]
    split_ifs <;> rfl)

private def qInvEnv : Envelope where
  eval m i := m * m + 2 * i + m
  mono hm hi := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hm hm) (Nat.mul_le_mul_left 2 hi)) hm
  covers _ _ := Nat.le_add_left _ _
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x * f x + 2 * g x) (g := f)

private def qInvBound : IterationBound (Kernel.call qInvStepFn qInvStepRegion.plan.cost) where
  cap := qInvEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m * m + 1) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    have hmw : m ≤ m * m + 1 := by nlinarith
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h1222, h21, h22.widen hmw⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hDp, hDq, hpi, hq⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hDpv := SizeOK.nat_iff.mp hDp
    have hDqv := SizeOK.nat_iff.mp hDq
    have hcap : s.1.2.2.2 * s.1.2.2.1 < m * m + 1 := by nlinarith
    unfold qInvStepFn; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hDp, hDq, hpi, ?_⟩
    exact SizeOK.set hq (SizeOK.nat_iff.mpr (by split_ifs <;> omega))
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hv, hDp, hDq, hpi, hq⟩ := hst
    change SizeOK (m * m + 2 * k + m) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hDp.widen (by nlinarith), hDq.widen (by nlinarith)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hpi.widen (by nlinarith), hq.widen (by nlinarith)⟩⟩

private instance : Growth qInvRem := by unfold qInvRem; infer_instance
private noncomputable def qInvProbe : CheckedProbe (Countdown.more qInvRem qInvDone) :=
  compile_checked_probe(Countdown.more qInvRem qInvDone)

/-- Compiled `O(n · log (D_q² D_π) + 1)` region computing `q_num(v) = approxInvSqrtPiNum D_π (piNum v) D_q`. -/
noncomputable def approxInvSqrtPiLoopRegion :
    VerifiedRegion (Countdown.output qInvRem qInvDone qInvStepFn) :=
  VerifiedRegion.countdown qInvRem qInvDone qInvStepFn qInvStepRegion qInvProbe
    (fun _ _ => rfl) qInvBound

theorem approxInvSqrtPi_cap_nonbinding {D_π pv D_q : ℕ} (hpv : 1 ≤ pv) :
    approxInvSqrtPiNum D_π pv D_q ≤ D_q * D_π := by
  unfold approxInvSqrtPiNum
  have h1 : (D_q ^ 2 * D_π) / pv ≤ D_q ^ 2 * D_π := Nat.div_le_self _ _
  have h2 : D_q ^ 2 * D_π ≤ (D_q * D_π) * (D_q * D_π) := by
    by_cases h0 : D_π = 0
    · simp [h0]
    · have : 1 ≤ D_π := Nat.pos_of_ne_zero h0
      have : D_q ^ 2 * D_π = D_q * D_q * D_π := by ring
      have : (D_q * D_π) * (D_q * D_π) = D_q * D_q * D_π * D_π := by ring
      nlinarith
  calc Nat.sqrt ((D_q ^ 2 * D_π) / pv)
      ≤ Nat.sqrt ((D_q * D_π) * (D_q * D_π)) := Nat.sqrt_le_sqrt (h1.trans h2)
    _ = D_q * D_π := Nat.sqrt_eq (D_q * D_π)

/-- Exact specification of `approxInvSqrtPiLoopRegion`. -/
theorem qInvLoop_spec (n D_π D_q : ℕ) (piL : List ℕ)
    (hpi_pos : ∀ v < n, 1 ≤ piL.getD v 0) :
    ∀ (rem v : ℕ) (qL : List ℕ), v + rem = n → qL.length = n →
      (∀ u < v, qL.getD u 0 = approxInvSqrtPiNum D_π (piL.getD u 0) D_q) →
      let fin := Countdown.run qInvDone qInvStepFn rem ((rem, v, D_π, D_q), (piL, qL))
      fin.2.2.length = n ∧
      ∀ u < n, fin.2.2.getD u 0 = approxInvSqrtPiNum D_π (piL.getD u 0) D_q := by
  intro rem
  induction rem with
  | zero =>
    intro v qL hsum hlen hinv
    have hv : v = n := by omega
    subst hv; exact ⟨hlen, hinv⟩
  | succ rem ih =>
    intro v qL hsum hlen hinv
    have hvlt : v < n := by omega
    have hpv : 1 ≤ piL.getD v 0 := hpi_pos v hvlt
    simp only [Countdown.run, qInvDone, ↓reduceIte, qInvStepFn]
    have hnb : approxInvSqrtPiNum D_π (piL.getD v 0) D_q ≤ D_q * D_π :=
      approxInvSqrtPi_cap_nonbinding hpv
    have hval : (if D_q * D_π ≤ (if 0 < piL.getD v 0 then approxInvSqrtPiNum D_π (piL.getD v 0) D_q else 0)
        then D_q * D_π
        else if 0 < piL.getD v 0 then approxInvSqrtPiNum D_π (piL.getD v 0) D_q else 0) =
        approxInvSqrtPiNum D_π (piL.getD v 0) D_q := by
      have hpos : 0 < piL.getD v 0 := by omega
      simp only [hpos, ↓reduceIte]
      split_ifs <;> omega
    rw [hval]
    apply ih (v + 1) _ (by omega) (by simp [hlen])
    intro u hu
    by_cases huv : u = v
    · subst huv
      rw [List.getD_eq_getElem _ _ (by simp [hlen, hvlt]), List.getElem_set_self]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm huv),
        ← List.getD_eq_getElem?_getD]
      exact hinv u (by omega)

/-! ## 4. Sketch Matrix Storage, Centering `𝒫`, Normalization, & `SDDInstance` Emitter -/

/-
We represent an `n × k` real matrix `Y` on grid `1 / D_Y` as a pair of flat row-major lists
`(yPos, yNeg) : List ℕ × List ℕ` of length `n * k`, where entry `(v, j)` sits at `v * k + j`
with value `(yPos[v*k + j] - yNeg[v*k + j]) / D_Y`.
-/

/-- Pure column centering `𝒫 u` in exact integer arithmetic over `D_π` (output scaled by `D_π`
then divided back by `D_π`, or exact rational `u v - (∑ w, piNum w * u w) / D_π`):
returns `(outPos, outNeg)` of length `n` for column `col` of `(yPos, yNeg)`. -/
def centerColSum (n k col : ℕ) (piL yPos yNeg : List ℕ) : ℕ × ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, _, sp, sn => (sp, sn)
    | rem + 1, v, sp, sn =>
      let pv := piL.getD v 0
      go rem (v + 1) (sp + pv * yPos.getD (v * k + col) 0) (sn + pv * yNeg.getD (v * k + col) 0)
  go n 0 0 0

/-- Exact integer numerator of `piFrobSq π Y * (D_π * D_Y²) = ∑_{v, j} piNum[v] * (yPos - yNeg)²`. -/
def piNormSqNum (n k : ℕ) (piL yPos yNeg : List ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ
    | 0, _, acc => acc
    | rem + 1, idx, acc =>
      let v := idx / k
      let a := yPos.getD idx 0; let b := yNeg.getD idx 0
      let d := if b ≤ a then a - b else b - a
      go rem (idx + 1) (acc + piL.getD v 0 * (d * d))
  go (n * k) 0 0

/-- Exact `SDDInstance` constructed for one `(s, j)` SDD solve `M_s z = Π (𝒫 V[:, j])`,
where `rhsPos[v] - rhsNeg[v] = piNum v * (uPos v - uNeg v)` over `D_b = D_π * D_Y`. -/
def sketchSDDInstance (S : SketchInstance) (s : Fin S.t) (D_Y D_acc_sdd sddIters : ℕ)
    (rhsPos rhsNeg : Fin S.n → ℕ) : SDDInstance where
  n := S.n
  m := S.m
  D_M := S.sddDM
  D_b := S.D_π * S.D_π * D_Y
  D_acc := D_acc_sdd
  iters := sddIters
  tail := S.tail
  head := S.head
  gNum := S.sddGNum s
  wNum := S.sddWNum s
  bPos := rhsPos
  bNeg := rhsNeg

theorem sketchSDDInstance_valid (S : SketchInstance) (h : S.Valid) (s : Fin S.t)
    {D_Y D_acc_sdd sddIters : ℕ} (hDY : 1 ≤ D_Y) (hDa : 1 ≤ D_acc_sdd)
    (rhsPos rhsNeg : Fin S.n → ℕ)
    (hIt : (sketchSDDInstance S s D_Y D_acc_sdd sddIters rhsPos rhsNeg).sddReqIters ≤ sddIters) :
    (sketchSDDInstance S s D_Y D_acc_sdd sddIters rhsPos rhsNeg).Valid where
  n_pos := by have := h.n_ge2; dsimp [sketchSDDInstance]; omega
  D_M_pos := h.sddDM_pos
  D_b_pos := Nat.mul_pos (Nat.mul_pos h.D_π_pos h.D_π_pos) hDY
  D_acc_pos := hDa
  gNum_pos := h.sddGNum_pos s
  iters_ge := hIt

/-- Closed-form flat word at index `idx < 11 + 4 * n + 4 * m` of
`Code.encode (Value := ℕ) (sketchSDDInstance ...).sections`. -/
def sketchSDDEmitWord (n m D_M D_b D_acc sddIters s_idx : ℕ)
    (gScaleP gScaleD wScale : ℕ)
    (rawSketch rhsPos rhsNeg : List ℕ) (idx : ℕ) : ℕ :=
  let oPi := 19
  let oEd := 20 + 2 * n
  let oX := 21 + 2 * n + 3 * m
  let oD := 22 + 2 * n + 3 * m + 2 * (rawSketch.getD 5 0 * m)
  if idx = 0 then 3
  else if idx = 1 then 1
  else if idx = 2 then 6
  else if idx = 3 then n
  else if idx = 4 then m
  else if idx = 5 then D_M
  else if idx = 6 then D_b
  else if idx = 7 then D_acc
  else if idx = 8 then sddIters
  else if idx = 9 then n
  else if idx < 10 + 4 * n then
    let rel := idx - 10
    let v := rel / 4
    let f := rel % 4
    if f = 0 then 3
    else if f = 1 then
      let pv := rawSketch.getD (oPi + 2 * v + 1) 0
      let dv := rawSketch.getD (oD + 2 * (s_idx * n + v) + 1) 0
      pv * gScaleP + dv * gScaleD
    else if f = 2 then rhsPos.getD v 0
    else rhsNeg.getD v 0
  else if idx = 10 + 4 * n then m
  else
    let rel := idx - (11 + 4 * n)
    let e := rel / 4
    let f := rel % 4
    if f = 0 then 3
    else if f = 1 then rawSketch.getD (oEd + 3 * e + 1) 0
    else if f = 2 then rawSketch.getD (oEd + 3 * e + 2) 0
    else rawSketch.getD (oX + 2 * (s_idx * m + e) + 1) 0 * wScale

/-- Exact equality between `sketchSDDEmitWord` and `Code.encode (sketchSDDInstance ...).sections`. -/
theorem sketchSDDEmit_eq (S : SketchInstance) (s : Fin S.t) (D_Y D_acc_sdd sddIters : ℕ)
    (rhsPos rhsNeg : Fin S.n → ℕ) (rpL rnL : List ℕ)
    (hrp : ∀ v : Fin S.n, rpL.getD v.val 0 = rhsPos v)
    (hrn : ∀ v : Fin S.n, rnL.getD v.val 0 = rhsNeg v) :
    let rawS := Formalgo.Code.encode (Value := ℕ) S.sections
    let gScaleP := S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d
    let gScaleD := S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x
    let wScale := S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d
    let I_sdd := sketchSDDInstance S s D_Y D_acc_sdd sddIters rhsPos rhsNeg
    (List.range (11 + 4 * S.n + 4 * S.m)).map
        (sketchSDDEmitWord S.n S.m S.sddDM (S.D_π * S.D_π * D_Y) D_acc_sdd sddIters s.val
          gScaleP gScaleD wScale rawS rpL rnL) =
      Formalgo.Code.encode (Value := ℕ) I_sdd.sections := by
  intro rawS gScaleP gScaleD wScale I_sdd
  have hhdr := S.header_getD
  have htab := S.tables_getD
  dsimp only at hhdr htab
  have hlen : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).length = 11 + 4 * S.n + 4 * S.m :=
    I_sdd.encode_length
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, hlen]
  · intro idx h1 h2
    rw [List.getElem_map, List.getElem_range]
    have hidx : idx < 11 + 4 * S.n + 4 * S.m := by simpa using h1
    have hget_eq : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections)[idx]'h2 =
        (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD idx 0 :=
      (List.getD_eq_getElem _ 0 h2).symm
    rw [hget_eq]
    have hih := I_sdd.header_getD
    dsimp only at hih
    by_cases h0 : idx < 10
    · interval_cases idx
      · -- idx = 0
        have : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD 0 0 = 3 := by
          rw [code_encode_sections]; rfl
        rw [this]; rfl
      · -- idx = 1
        have : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD 1 0 = 1 := by
          rw [code_encode_sections]; simp [SDDInstance.sections, encodeSec]
        rw [this]; rfl
      · -- idx = 2
        have : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD 2 0 = 6 := by
          rw [code_encode_sections]; simp [SDDInstance.sections, encodeSec]
        rw [this]; rfl
      · rw [hih.1]; rfl
      · rw [hih.2.1]; rfl
      · rw [hih.2.2.1]; rfl
      · rw [hih.2.2.2.1]; rfl
      · rw [hih.2.2.2.2.1]; rfl
      · rw [hih.2.2.2.2.2]; rfl
      · have : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD 9 0 = S.n := by
          rw [code_encode_sections]; simp [SDDInstance.sections, encodeSec, I_sdd, sketchSDDInstance]
        rw [this]; rfl
    · by_cases hV : idx < 10 + 4 * S.n
      · set rel := idx - 10
        have hvlt : rel / 4 < S.n := by omega
        let v : Fin S.n := ⟨rel / 4, hvlt⟩
        have hvrow := I_sdd.vertex_getD v
        dsimp only at hvrow
        have hidx_eq : idx = 10 + 4 * v.val + rel % 4 := by dsimp [rel, v]; omega
        unfold sketchSDDEmitWord; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos hV]
        have hf4 : (idx - 10) % 4 = 0 ∨ (idx - 10) % 4 = 1 ∨
            (idx - 10) % 4 = 2 ∨ (idx - 10) % 4 = 3 := by omega
        dsimp only [rel] at hidx_eq
        rcases hf4 with h4 | h4 | h4 | h4
        · simp only [h4, ↓reduceIte]
          rw [hidx_eq, h4, Nat.add_zero]
          have h3 : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD (10 + 4 * v.val) 0 = 3 := by
            have hs : Formalgo.Code.encode (Value := ℕ) I_sdd.sections =
                3 :: 1 :: 6 :: I_sdd.n :: I_sdd.m :: I_sdd.D_M :: I_sdd.D_b :: I_sdd.D_acc ::
                  I_sdd.iters :: I_sdd.n ::
                (((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                    (fun r => r.length :: r)) ++
                 encodeSec (List.ofFn fun e : Fin I_sdd.m => [(I_sdd.tail e).val, (I_sdd.head e).val, I_sdd.wNum e])) := by
              rw [code_encode_sections]; simp [SDDInstance.sections, encodeSec]
            rw [hs]
            have hsub : 10 + 4 * v.val = (v.val * 4) + 10 := by omega
            rw [hsub]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            have hl : ((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                (fun r => r.length :: r)).length = I_sdd.n * 4 :=
              flatMap_ofFn_uniform_length _ (fun _ => rfl)
            have hlt : v.val * 4 < ((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                (fun r => r.length :: r)).length := by rw [hl]; have := v.isLt; change v.val * 4 < S.n * 4; omega
            rw [List.getElem?_append_left hlt]
            -- Row header is always `3` at `v.val * 4`.
            have hrow0 : ∀ (k : ℕ) (f : Fin k → List ℕ), (∀ i, (f i).length = 3) →
                ∀ i : Fin k, ((List.ofFn f).flatMap (fun r => r.length :: r))[i.val * 4]? = some 3 := by
              intro k
              induction k with
              | zero => intro _ _ i; exact Fin.elim0 i
              | succ k ih =>
                intro f hf i
                rw [List.ofFn_succ, List.flatMap_cons]
                cases i using Fin.cases with
                | zero => simp [hf 0]
                | succ i' =>
                  have hl0 : ((f 0).length :: f 0).length = 4 := by simp [hf 0]
                  simp only [Fin.val_succ]
                  rw [List.getElem?_append_right (by rw [hl0]; omega), hl0]
                  have hsub' : (i'.val + 1) * 4 - 4 = i'.val * 4 := by omega
                  rw [hsub']
                  exact ih (fun u => f u.succ) (fun u => hf u.succ) i'
            have := hrow0 I_sdd.n (fun u => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]) (fun _ => rfl) v
            simp [this]
          exact h3.symm
        · simp only [h4, one_ne_zero, ↓reduceIte]
          have hdiv1 : (idx - 10) / 4 = v.val := rfl
          rw [hdiv1, hidx_eq, h4, hvrow.1]
          change rawS.getD (19 + 2 * v.val + 1) 0 * gScaleP +
              rawS.getD (22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m) + 2 * (s.val * S.n + v.val) + 1) 0 *
                gScaleD = S.piNum v * gScaleP + S.dNum s v * gScaleD
          rw [htab.1 v, htab.2.2.2 s v]
        · simp only [h4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          have hdiv2 : (idx - 10) / 4 = v.val := rfl
          rw [hdiv2, hidx_eq, h4, hvrow.2.1]
          exact hrp v
        · simp only [h4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
          have hdiv3 : (idx - 10) / 4 = v.val := rfl
          rw [hdiv3, hidx_eq, h4, hvrow.2.2]
          exact hrn v
      · by_cases hE0 : idx = 10 + 4 * S.n
        · subst hE0
          unfold sketchSDDEmitWord; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (Nat.lt_irrefl _), if_pos rfl]
          have hm0 : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD (10 + 4 * S.n) 0 = S.m := by
            have hs : Formalgo.Code.encode (Value := ℕ) I_sdd.sections =
                3 :: 1 :: 6 :: I_sdd.n :: I_sdd.m :: I_sdd.D_M :: I_sdd.D_b :: I_sdd.D_acc ::
                  I_sdd.iters :: I_sdd.n ::
                (((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                    (fun r => r.length :: r)) ++
                 (I_sdd.m :: (List.ofFn fun e : Fin I_sdd.m => [(I_sdd.tail e).val, (I_sdd.head e).val, I_sdd.wNum e]).flatMap
                    (fun r => r.length :: r))) := by
              rw [code_encode_sections]; simp [SDDInstance.sections, encodeSec]
            rw [hs]
            have hsub : 10 + 4 * S.n = (S.n * 4) + 10 := by omega
            rw [hsub]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
            have hl : ((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                (fun r => r.length :: r)).length = S.n * 4 :=
              flatMap_ofFn_uniform_length _ (fun _ => rfl)
            rw [List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self]
            rfl
          exact hm0.symm
        · set rel := idx - (11 + 4 * S.n)
          have helt : rel / 4 < S.m := by omega
          let e : Fin S.m := ⟨rel / 4, helt⟩
          have herow := I_sdd.edge_getD e
          dsimp only at herow
          have hidx_eq : idx = 11 + 4 * S.n + 4 * e.val + rel % 4 := by dsimp [rel, e]; omega
          unfold sketchSDDEmitWord; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg hV, if_neg hE0]
          have hf4 : (idx - (11 + 4 * S.n)) % 4 = 0 ∨ (idx - (11 + 4 * S.n)) % 4 = 1 ∨
              (idx - (11 + 4 * S.n)) % 4 = 2 ∨ (idx - (11 + 4 * S.n)) % 4 = 3 := by omega
          dsimp only [rel] at hidx_eq
          rcases hf4 with h4 | h4 | h4 | h4
          · simp only [h4, ↓reduceIte]
            rw [hidx_eq, h4, Nat.add_zero]
            have h3 : (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD (11 + 4 * S.n + 4 * e.val) 0 = 3 := by
              have hs : Formalgo.Code.encode (Value := ℕ) I_sdd.sections =
                  3 :: 1 :: 6 :: I_sdd.n :: I_sdd.m :: I_sdd.D_M :: I_sdd.D_b :: I_sdd.D_acc ::
                    I_sdd.iters :: I_sdd.n ::
                  (((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                      (fun r => r.length :: r)) ++
                   (I_sdd.m :: (List.ofFn fun e' : Fin I_sdd.m => [(I_sdd.tail e').val, (I_sdd.head e').val, I_sdd.wNum e']).flatMap
                      (fun r => r.length :: r))) := by
                rw [code_encode_sections]; simp [SDDInstance.sections, encodeSec]
              rw [hs]
              have hsub : 11 + 4 * S.n + 4 * e.val = (S.n * 4 + (e.val * 4 + 1)) + 10 := by omega
              rw [hsub]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              have hl : ((List.ofFn fun u : Fin I_sdd.n => [I_sdd.gNum u, I_sdd.bPos u, I_sdd.bNeg u]).flatMap
                  (fun r => r.length :: r)).length = S.n * 4 :=
                flatMap_ofFn_uniform_length _ (fun _ => rfl)
              rw [List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left,
                List.getElem?_cons_succ]
              have hrow0 : ∀ (k : ℕ) (f : Fin k → List ℕ), (∀ i, (f i).length = 3) →
                  ∀ i : Fin k, ((List.ofFn f).flatMap (fun r => r.length :: r))[i.val * 4]? = some 3 := by
                intro k
                induction k with
                | zero => intro _ _ i; exact Fin.elim0 i
                | succ k ih =>
                  intro f hf i
                  rw [List.ofFn_succ, List.flatMap_cons]
                  cases i using Fin.cases with
                  | zero => simp [hf 0]
                  | succ i' =>
                    have hl0 : ((f 0).length :: f 0).length = 4 := by simp [hf 0]
                    simp only [Fin.val_succ]
                    rw [List.getElem?_append_right (by rw [hl0]; omega), hl0]
                    have hsub' : (i'.val + 1) * 4 - 4 = i'.val * 4 := by omega
                    rw [hsub']
                    exact ih (fun u => f u.succ) (fun u => hf u.succ) i'
              have := hrow0 I_sdd.m (fun e' => [(I_sdd.tail e').val, (I_sdd.head e').val, I_sdd.wNum e']) (fun _ => rfl) e
              simp [this]
            exact h3.symm
          · simp only [h4, one_ne_zero, ↓reduceIte]
            have hdiv1 : (idx - (11 + 4 * S.n)) / 4 = e.val := rfl
            rw [hdiv1, hidx_eq, h4]
            change rawS.getD (20 + 2 * S.n + 3 * e.val + 1) 0 =
              (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD (11 + 4 * I_sdd.n + 4 * e.val + 1) 0
            rw [herow.1]
            exact (htab.2.1 e).1
          · simp only [h4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            have hdiv2 : (idx - (11 + 4 * S.n)) / 4 = e.val := rfl
            rw [hdiv2, hidx_eq, h4]
            change rawS.getD (20 + 2 * S.n + 3 * e.val + 2) 0 =
              (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD (11 + 4 * I_sdd.n + 4 * e.val + 2) 0
            rw [herow.2.1]
            exact (htab.2.1 e).2
          · simp only [h4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
            have hdiv3 : (idx - (11 + 4 * S.n)) / 4 = e.val := rfl
            rw [hdiv3, hidx_eq, h4]
            change rawS.getD (21 + 2 * S.n + 3 * S.m + 2 * (s.val * S.m + e.val) + 1) 0 * wScale =
              (Formalgo.Code.encode (Value := ℕ) I_sdd.sections).getD (11 + 4 * I_sdd.n + 4 * e.val + 3) 0
            rw [herow.2.2]
            change rawS.getD (21 + 2 * S.n + 3 * S.m + 2 * (s.val * S.m + e.val) + 1) 0 * wScale =
                S.xNum s e * wScale
            rw [htab.2.2.1 s e]

/-! ## 5. Compiled `sketchSDDEmitRegion` and Matrix-Exponential Parameter Sizing -/

/-- Exact factorial lower bound `2^d ≤ (d + 1)!` for all `d : ℕ`. -/
theorem two_pow_le_factorial_succ (d : ℕ) : 2 ^ d ≤ Nat.factorial (d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ, Nat.factorial_succ]
    have h2 : 2 ≤ d + 2 := by omega
    calc 2 ^ d * 2 ≤ Nat.factorial (d + 1) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 * Nat.factorial (d + 1) := Nat.mul_comm _ _
      _ ≤ (d + 2) * Nat.factorial (d + 1) := Nat.mul_le_mul_right _ h2

/-- Parameter bundle computed once at startup of `sketchRegion (a : ℕ)` from `SketchInstance`:
- `k_JL = 100 * D_ζ^2 * (Nat.clog 2 (10 * n^2) + (a + 2) * Nat.clog 2 R + 4)`
- `b = numSegs`
- `D_seg_inv = 1000 * b * n * D_ζ`
- `d_Tay = Nat.clog 2 (8000 * b * n * D_ζ) + 2`
- `D_q = 2000 * n * D_ζ`
- `N_sdd = b * d_Tay * k_JL * t`
- `D_Y = max (64 * (d_Tay + 1) * k_JL * D_seg_inv) (2 * N_sdd + 2)`
- `yCap = 10 * D_π * D_Y + 2`. -/
structure SketchParams (a : ℕ) (S : SketchInstance) where
  k_JL : ℕ
  b : ℕ
  D_seg_inv : ℕ
  d_Tay : ℕ
  D_q : ℕ
  N_sdd : ℕ
  D_Y : ℕ
  yCap : ℕ

def mkSketchParams (a : ℕ) (S : SketchInstance) : SketchParams a S :=
  let k_JL := 100 * S.D_ζ ^ 2 * (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4)
  let b := S.numSegs
  let D_seg_inv := 1000 * b * S.n * S.D_ζ
  let d_Tay := Nat.clog 2 (8000 * b * S.n * S.D_ζ) + 2
  let D_q := 2000 * S.n * S.D_ζ
  let N_sdd := b * d_Tay * k_JL * S.t
  let D_Y := max (64 * (d_Tay + 1) * k_JL * D_seg_inv) (2 * N_sdd + S.R + 2)
  let yCap := 10 * S.D_π * D_Y + 2
  ⟨k_JL, b, D_seg_inv, d_Tay, D_q, N_sdd, D_Y, yCap⟩

/-- Rademacher failure bound with `k_JL` columns: `5 n² exp(-k_JL ζ² / 100) ≤ 1 / (2 R^a)`. -/
theorem mkSketchParams_rad_prob_le (a : ℕ) (S : SketchInstance) (h : S.Valid) :
    let P := mkSketchParams a S
    5 * (S.n : ℝ) ^ 2 * Real.exp (-(P.k_JL : ℝ) * S.ζReal ^ 2 / 100) ≤
      1 / (2 * (S.R : ℝ) ^ a) := by
  intro P
  have hR2 : 2 ≤ S.R := h.R_ge_two
  have hRpos : (0 : ℝ) < S.R := by exact_mod_cast (by omega : 0 < S.R)
  have hDζ_pos : (0 : ℝ) < S.D_ζ := by exact_mod_cast (by have := h.D_ζ_ge4; omega : 0 < S.D_ζ)
  have hexp_arg : (P.k_JL : ℝ) * S.ζReal ^ 2 / 100 =
      (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 : ℕ) := by
    dsimp only [P, mkSketchParams, SketchInstance.ζReal]
    push_cast
    field_simp [ne_of_gt hDζ_pos]
  rw [neg_mul, neg_div, hexp_arg]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hpow2 : (2 : ℝ) ^ (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4) ≤
      Real.exp ((Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4)
        ≤ (Real.exp 1) ^ (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4) :=
          pow_le_pow_left₀ (by norm_num) h2_le_e _
      _ = Real.exp (((Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 : ℕ) : ℝ) * 1) :=
          (Real.exp_nat_mul 1 _).symm
      _ = _ := by rw [mul_one]
  have h10n2 : 10 * (S.n : ℝ) ^ 2 ≤ (2 : ℝ) ^ Nat.clog 2 (10 * S.n ^ 2) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (10 * S.n ^ 2)
  have hRa : (S.R : ℝ) ^ a ≤ (2 : ℝ) ^ ((a + 2) * Nat.clog 2 S.R) := by
    have hRle : (S.R : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 S.R := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) S.R
    calc (S.R : ℝ) ^ a ≤ ((2 : ℝ) ^ Nat.clog 2 S.R) ^ a := pow_le_pow_left₀ (le_of_lt hRpos) hRle a
      _ = (2 : ℝ) ^ (a * Nat.clog 2 S.R) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (2 : ℝ) ^ ((a + 2) * Nat.clog 2 S.R) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hprod : 10 * (S.n : ℝ) ^ 2 * (S.R : ℝ) ^ a ≤
      Real.exp ((Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 : ℕ) : ℝ) := by
    calc 10 * (S.n : ℝ) ^ 2 * (S.R : ℝ) ^ a
        ≤ (2 : ℝ) ^ Nat.clog 2 (10 * S.n ^ 2) * (2 : ℝ) ^ ((a + 2) * Nat.clog 2 S.R) :=
          mul_le_mul h10n2 hRa (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := hpow2
  rw [Real.exp_neg, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- Taylor truncation error bound: `2 / (d_Tay + 1)! ≤ 1 / (4 * D_seg_inv)`. -/
theorem mkSketchParams_taylor_err_le (a : ℕ) (S : SketchInstance) (h : S.Valid) :
    let P := mkSketchParams a S
    2 / (Nat.factorial (P.d_Tay + 1) : ℝ) ≤ 1 / (4 * (P.D_seg_inv : ℝ)) := by
  intro P
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp only [P, mkSketchParams, SketchInstance.numSegs]
    have h1 : 1 ≤ max 1 ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen)) := le_max_left _ _
    have h2 : 1 ≤ S.n := by have := h.n_ge2; omega
    have h3 : 1 ≤ S.D_ζ := by have := h.D_ζ_ge4; omega
    nlinarith [Nat.mul_pos (Nat.mul_pos h1 h2) h3]
  have h8 : 8 * P.D_seg_inv ≤ Nat.factorial (P.d_Tay + 1) := by
    have h1 : 8 * P.D_seg_inv = 8000 * P.b * S.n * S.D_ζ := by
      dsimp only [P, mkSketchParams]; ring
    rw [h1]
    have h2 : 8000 * P.b * S.n * S.D_ζ ≤ 2 ^ Nat.clog 2 (8000 * P.b * S.n * S.D_ζ) :=
      Nat.le_pow_clog (by decide) _
    have h3 : 2 ^ Nat.clog 2 (8000 * P.b * S.n * S.D_ζ) ≤ 2 ^ P.d_Tay :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [P, mkSketchParams]; omega)
    exact (h2.trans h3).trans (two_pow_le_factorial_succ P.d_Tay)
  have h8r : 8 * (P.D_seg_inv : ℝ) ≤ (Nat.factorial (P.d_Tay + 1) : ℝ) := by exact_mod_cast h8
  have hfac_pos : (0 : ℝ) < Nat.factorial (P.d_Tay + 1) := by
    exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ hfac_pos (by positivity)]
  linarith

/-! ## 6. Compiled Preprocessing, Initialization, Normalization, & SDD Emitter -/

/-- `((n, m, t), (D_π, D_ζ, b))`. -/
abbrev SkHead := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
/-- `((k_JL, d_Tay, D_q), (D_Y, yCap, accCap))`. -/
abbrev SkGrid := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
/-- `((ηNum, ηDen, sddDM), (gScaleP, gScaleD, wScale))`. -/
abbrev SkScale := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
/-- `(sddIters, sddSliceLen, D_seg_inv)`. -/
abbrev SkSDDPar := ℕ × ℕ × ℕ
/-- All scalar parameters of a preprocessed `SketchInstance`. -/
abbrev SkPreScalars := SkHead × SkGrid × SkScale × SkSDDPar
/-- `(rawS, piL, qL)`. -/
abbrev SkPreLists := List ℕ × List ℕ × List ℕ
/-- Complete preprocessed sketch record. -/
abbrev SketchPreproc := SkPreScalars × SkPreLists

private def skNatMax (a b : ℕ) : ℕ := if a ≤ b then b else a
private theorem skNatMax_eq (a b : ℕ) : skNatMax a b = max a b := by
  unfold skNatMax; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (Nat.le_of_not_ge h)).symm

def skQuadEnv : Envelope where
  eval m i := m + 2 * m * m * i + 2 * i
  mono hm hi := Nat.add_le_add
    (Nat.add_le_add hm (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hm) hi))
    (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + 2 * f x * f x * g x) (g := fun x => 2 * g x)

private def skCubicEnv : Envelope where
  eval m i := m + m * m * m * i + 2 * i
  mono hm hi := Nat.add_le_add
    (Nat.add_le_add hm (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm) hi))
    (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add (f := fun x => f x + f x * f x * f x * g x) (g := fun x => 2 * g x)

/-! ### 6.1 Compiled `sketchSDDEmitKeepRegion` (`O(n + m + 1)`) -/

abbrev SEmitIn :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ × List ℕ)

def sEmitLen (x : SEmitIn) : ℕ := 11 + 4 * x.1.1.1 + 4 * x.1.1.2.1
def sEmitWord (x : SEmitIn) (idx : ℕ) : ℕ :=
  sketchSDDEmitWord x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2.1 x.1.1.2.2.2.2.1
    x.1.1.2.2.2.2.2.1 x.1.1.2.2.2.2.2.2
    x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2 idx
private def sEmitKeepFn (z : SEmitIn × ℕ) : (SEmitIn × ℕ) × ℕ := (z, sEmitWord z.1 z.2)

private noncomputable def sEmitKeepReg :
    VerifiedRegion (fun z : SEmitIn × ℕ => (z, sEmitWord z.1 z.2)) :=
  (verified_action(sEmitKeepFn)).congr (fun _ => rfl)
private noncomputable def sEmitTree : InvariantProgram sEmitKeepReg.plan.kernel := .infer _
private noncomputable def sEmitBound : OutputBound (fun z : SEmitIn × ℕ => (z, sEmitWord z.1 z.2)) :=
  Classical.choice (sEmitKeepReg.code.outputBound (ht := sEmitKeepReg.growth) sEmitKeepReg.plan.correct)

private noncomputable def sEmitPlan :
    Algorithm (fun x : SEmitIn => (x, (List.range (sEmitLen x)).map (sEmitWord x))) :=
  OwnedTabulate.plan sEmitWord sEmitKeepReg.plan sEmitLen

private instance : Growth sEmitPlan.cost := by
  letI := sEmitKeepReg.growth
  change Growth (fun x : SEmitIn =>
    sEmitLen x + 1 + OwnedTabulate.traverseWork sEmitWord sEmitKeepReg.plan sEmitLen x)
  unfold OwnedTabulate.traverseWork sEmitLen; infer_instance

/-- Compiled `O(n + m + 1)` region emitting flat `Code.encode (sketchSDDInstance ...).sections`
while linearly retaining its input. -/
noncomputable def sketchSDDEmitKeepRegion :
    VerifiedRegion (fun x : SEmitIn => (x, (List.range (sEmitLen x)).map (sEmitWord x))) :=
  VerifiedRegion.ofPlan sEmitPlan (compile_invariant_region(
    OwnedTabulate.tree sEmitWord sEmitKeepReg.plan sEmitLen
      sEmitKeepReg.code sEmitTree sEmitBound))

theorem sketchSDDEmitKeepRegion_cost (x : SEmitIn) :
    sketchSDDEmitKeepRegion.plan.cost x = 6 * (11 + 4 * x.1.1.1 + 4 * x.1.1.2.1) + 4 :=
  ownedTabulate_action_cost sEmitLen sEmitWord sEmitKeepReg.plan (fun _ => rfl) x

/-! ### 6.2 Compiled `sketchPreprocRegion` (`O(n · log R + t · (n + m) + 1)`) -/

private def piColWord (raw : List ℕ) (v : ℕ) : ℕ := raw.getD (19 + 2 * v + 1) 0
private def piColTabWord (z : ℕ × List ℕ) (v : ℕ) : ℕ := piColWord z.2 v
private def piColTabLen (z : ℕ × List ℕ) : ℕ := z.1
private def piColKeepFn (z : (ℕ × List ℕ) × ℕ) : ((ℕ × List ℕ) × ℕ) × ℕ :=
  (z, piColTabWord z.1 z.2)

private noncomputable def piColKeepReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ => (z, piColTabWord z.1 z.2)) :=
  (verified_action(piColKeepFn)).congr (fun _ => rfl)
private noncomputable def piColTree : InvariantProgram piColKeepReg.plan.kernel := .infer _
private noncomputable def piColBound :
    OutputBound (fun z : (ℕ × List ℕ) × ℕ => (z, piColTabWord z.1 z.2)) :=
  Classical.choice (piColKeepReg.code.outputBound
    (ht := piColKeepReg.growth) piColKeepReg.plan.correct)
private noncomputable def piColPlan :
    Algorithm (fun z : ℕ × List ℕ =>
      (z, (List.range (piColTabLen z)).map (piColTabWord z))) :=
  OwnedTabulate.plan piColTabWord piColKeepReg.plan piColTabLen
private instance : Growth piColPlan.cost := by
  letI := piColKeepReg.growth
  change Growth (fun z : ℕ × List ℕ =>
    piColTabLen z + 1 + OwnedTabulate.traverseWork piColTabWord piColKeepReg.plan piColTabLen z)
  unfold OwnedTabulate.traverseWork piColTabLen; infer_instance
private noncomputable def piColTabReg :
    VerifiedRegion (fun z : ℕ × List ℕ =>
      (z, (List.range (piColTabLen z)).map (piColTabWord z))) :=
  VerifiedRegion.ofPlan piColPlan (compile_invariant_region(
    OwnedTabulate.tree piColTabWord piColKeepReg.plan piColTabLen
      piColKeepReg.code piColTree piColBound))

private theorem piColTabReg_cost (z : ℕ × List ℕ) :
    piColTabReg.plan.cost z = 6 * z.1 + 4 :=
  ownedTabulate_action_cost piColTabLen piColTabWord piColKeepReg.plan (fun _ => rfl) z

-- Linear max scan over `len` stride-2 entries starting at offset `off` in `raw`.
private abbrev MaxScanState := (ℕ × ℕ × ℕ × ℕ) × List ℕ
-- `((rem, idx, curMax, off), raw)`
private def maxScanRem (s : MaxScanState) : ℕ := s.1.1
private def maxScanDone (_ : MaxScanState) : ℕ := 0
private def maxScanStep (s : MaxScanState) : MaxScanState :=
  let rem := s.1.1; let idx := s.1.2.1; let cm := s.1.2.2.1; let off := s.1.2.2.2
  let val := s.2.getD (off + 2 * idx + 1) 0
  ((rem - 1, idx + 1, if cm ≤ val then val else cm, off), s.2)

private noncomputable def maxScanStepReg : VerifiedRegion maxScanStep := verified_action(maxScanStep)
private noncomputable def maxScanProbe : CheckedProbe (Countdown.more maxScanRem maxScanDone) :=
  compile_checked_probe(Countdown.more maxScanRem maxScanDone)

private def maxScanBound : IterationBound (Kernel.call maxScanStep maxScanStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧ SizeOK m s.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h1222, h2⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hcm, hoff, hraw⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hcmv := SizeOK.nat_iff.mp hcm
    have hval : s.2.getD (s.1.2.2.2 + 2 * s.1.2.1 + 1) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hraw hm)
    exact ⟨hm, SizeOK.nat_iff.mpr (by unfold maxScanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold maxScanStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold maxScanStep; dsimp only; split_ifs <;> omega), hoff, hraw⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hidx, hcm, hoff, hraw⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hidx.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hcm.widen (by omega), hoff.widen (by omega)⟩⟩⟩,
       hraw.widen (by omega)⟩

private instance : Growth maxScanRem := by unfold maxScanRem; infer_instance
private noncomputable def maxScanLoopReg :
    VerifiedRegion (Countdown.output maxScanRem maxScanDone maxScanStep) :=
  VerifiedRegion.countdown maxScanRem maxScanDone maxScanStep maxScanStepReg maxScanProbe
    (fun _ _ => rfl) maxScanBound

private theorem maxScanStep_preserves_raw (k : ℕ) (s : MaxScanState) :
    (Countdown.run maxScanDone maxScanStep k s).2 = s.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, maxScanDone, ↓reduceIte]
    exact ih (maxScanStep s)

/-- Exact specification of `maxScanLoopReg` on a stride-2 table. -/
private theorem maxScan_spec {len : ℕ} (f : Fin len → ℕ) (raw : List ℕ) (off : ℕ)
    (hf : ∀ i : Fin len, raw.getD (off + 2 * i.val + 1) 0 = f i) :
    ∀ (rem i cm : ℕ), i + rem = len →
      cm = (Finset.univ.filter fun u : Fin len => u.val < i).sup f →
      (Countdown.run maxScanDone maxScanStep rem ((rem, i, cm, off), raw)).1.2.2.1 =
        Finset.univ.sup f := by
  intro rem
  induction rem with
  | zero =>
    intro i cm hsum hcm
    have hi : i = len := by omega
    subst hi
    have hfilt : (Finset.univ.filter fun u : Fin i => u.val < i) = Finset.univ := by
      ext u; simp [u.isLt]
    rw [hfilt] at hcm; exact hcm
  | succ rem ih =>
    intro i cm hsum hcm
    have hilt : i < len := by omega
    let fi : Fin len := ⟨i, hilt⟩
    have hset : (Finset.univ.filter fun u : Fin len => u.val < i + 1) =
        insert fi (Finset.univ.filter fun u : Fin len => u.val < i) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h) <;> [exact Nat.lt_succ_self i; exact Nat.lt_succ_of_lt h]
    simp only [Countdown.run, maxScanDone, ↓reduceIte, maxScanStep]
    apply ih (i + 1) _ (by omega)
    rw [hset, Finset.sup_insert, ← hcm, hf fi, Nat.max_comm]
    split_ifs with h <;> [exact (max_eq_right h).symm; exact (max_eq_left (by omega)).symm]

/-- Uniform upper bound on `SDDInstance.R` across every `(s, j)` SDD solve in `sketchRegion`. -/
def sketchSDDRBound (n m D_π sddDM gScaleP gScaleD wScale xMax dMax D_Y yCap sddIters : ℕ) : ℕ :=
  let gMax := D_π * gScaleP + dMax * gScaleD
  let wMax := xMax * wScale
  let bMax := 2 * D_π * D_π * yCap
  2 + n + m + sddDM + (D_π * D_π * D_Y) + D_Y + sddIters + gMax + wMax + bMax

/-- Pure preprocessing function `(a, C_tS, d_tS, rawS) ↦ SketchPreproc`. -/
def sketchPreprocess (a C_tS d_tS : ℕ) (rawS : List ℕ) : SketchPreproc :=
  let n := rawS.getD 3 0; let m := rawS.getD 4 0; let t := rawS.getD 5 0
  let D_π := rawS.getD 6 0
  let σNum := rawS.getD 7 0; let σDen := rawS.getD 8 0
  let ε₀Num := rawS.getD 9 0; let ε₀Den := rawS.getD 10 0
  let κNum := rawS.getD 11 0; let κDen := rawS.getD 12 0
  let ηNum := rawS.getD 13 0; let ηDen := rawS.getD 14 0
  let D_x := rawS.getD 15 0; let D_d := rawS.getD 16 0; let D_ζ := rawS.getD 17 0
  let piL := (List.range n).map (piColWord rawS)
  let oX := 21 + 2 * n + 3 * m
  let oD := 22 + 2 * n + 3 * m + 2 * (t * m)
  let xMax := (Countdown.output maxScanRem maxScanDone maxScanStep ((t * m, 0, 0, oX), rawS)).1.2.2.1
  let dMax := (Countdown.output maxScanRem maxScanDone maxScanStep ((t * n, 0, 0, oD), rawS)).1.2.2.1
  let R_pub := 2 + n + m + t + D_π + σNum + σDen + ε₀Num + ε₀Den +
    κNum + κDen + ηNum + ηDen + D_x + D_d + D_ζ + xMax + dMax
  let b := skNatMax 1 ((ηNum * t + 2 * ηDen - 1) / (2 * ηDen))
  let D_seg_inv := 1000 * b * n * D_ζ
  let k_JL := 100 * D_ζ * D_ζ * (Nat.clog 2 (10 * n * n) + (a + 2) * Nat.clog 2 R_pub + 4)
  let d_Tay := Nat.clog 2 (8000 * b * n * D_ζ) + 2
  let D_q := 2000 * n * D_ζ
  let N_sdd := b * d_Tay * k_JL * t
  let D_Y := skNatMax (64 * (d_Tay + 1) * k_JL * D_seg_inv) (2 * N_sdd + R_pub + 2)
  let yCap := 10 * D_π * D_Y + 2
  let accCap := (t + 1) * yCap + 2
  let sddDM := D_π * σNum * κNum * ε₀Den * D_x * D_d
  let gScaleP := σNum * κNum * ε₀Den * D_x * D_d
  let gScaleD := D_π * σNum * ε₀Num * κDen * D_x
  let wScale := D_π * σDen * κNum * ε₀Den * D_d
  let sddIters := 2 * Nat.clog 2 (2 * n * (2 * D_π * D_π * yCap + 1) * sddDM * D_Y + 2) + 2
  let R_sdd_max := sketchSDDRBound n m D_π sddDM gScaleP gScaleD wScale xMax dMax D_Y yCap sddIters
  let ell_sdd := Nat.clog 2 R_sdd_max + 1
  let sddSliceLen := C_tS * ((n + m + 1) * (sddIters + 1)) * ell_sdd ^ d_tS
  let qL := (Countdown.output qInvRem qInvDone qInvStepFn
    ((n, 0, D_π, D_q), (piL, List.replicate n 0))).2.2
  ((((n, m, t), (D_π, D_ζ, b)),
    ((k_JL, d_Tay, D_q), (D_Y, yCap, accCap)),
    ((ηNum, ηDen, sddDM), (gScaleP, gScaleD, wScale)),
    (sddIters, sddSliceLen, D_seg_inv)),
   (rawS, piL, qL))

private theorem qInvStep_preserves_piL (k : ℕ) (s : QInvState) :
    (Countdown.run qInvDone qInvStepFn k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, qInvDone, ↓reduceIte]
    exact ih (qInvStepFn s)

private def skPreStage1Fn (raw : List ℕ) : ℕ × (ℕ × ℕ × List ℕ × List ℕ) :=
  let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
  let piL := (List.range n).map (piColWord raw)
  let xMax := (Countdown.run maxScanDone maxScanStep (t * m)
    ((t * m, 0, 0, 21 + 2 * n + 3 * m), raw)).1.2.2.1
  let dMax := (Countdown.run maxScanDone maxScanStep (t * n)
    ((t * n, 0, 0, 22 + 2 * n + 3 * m + 2 * (t * m)), raw)).1.2.2.1
  (10 * n * n, (xMax, dMax, raw, piL))

private def skPreStage2Fn (a : ℕ) (z : ℕ × (ℕ × ℕ × List ℕ × List ℕ)) :
    ℕ × ((SkHead × SkGrid × SkScale × (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) :=
  let l1 := Nat.clog 2 z.1
  let xMax := z.2.1; let dMax := z.2.2.1; let raw := z.2.2.2.1; let piL := z.2.2.2.2
  let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
  let D_π := raw.getD 6 0; let σNum := raw.getD 7 0; let σDen := raw.getD 8 0
  let ε₀Num := raw.getD 9 0; let ε₀Den := raw.getD 10 0; let κNum := raw.getD 11 0
  let κDen := raw.getD 12 0; let ηNum := raw.getD 13 0; let ηDen := raw.getD 14 0
  let D_x := raw.getD 15 0; let D_d := raw.getD 16 0; let D_ζ := raw.getD 17 0
  let R_pub := 2 + n + m + t + D_π + σNum + σDen + ε₀Num + ε₀Den +
    κNum + κDen + ηNum + ηDen + D_x + D_d + D_ζ + xMax + dMax
  let a2l2 := (a + 2) * Nat.clog 2 R_pub
  let b := skNatMax 1 ((ηNum * t + 2 * ηDen - 1) / (2 * ηDen))
  let l3 := Nat.clog 2 (8000 * b * n * D_ζ)
  let D_seg_inv := 1000 * b * n * D_ζ
  let k_JL := 100 * D_ζ * D_ζ * (l1 + a2l2 + 4)
  let d_Tay := l3 + 2
  let D_q := 2000 * n * D_ζ
  let N_sdd := b * d_Tay * k_JL * t
  let D_Y := skNatMax (64 * (d_Tay + 1) * k_JL * D_seg_inv) (2 * N_sdd + R_pub + 2)
  let yCap := 10 * D_π * D_Y + 2
  let accCap := (t + 1) * yCap + 2
  let sddDM := D_π * σNum * κNum * ε₀Den * D_x * D_d
  let gScaleP := σNum * κNum * ε₀Den * D_x * D_d
  let gScaleD := D_π * σNum * ε₀Num * κDen * D_x
  let wScale := D_π * σDen * κNum * ε₀Den * D_d
  (2 * n * (2 * D_π * D_π * yCap + 1) * sddDM * D_Y + 2,
   (((((n, m, t), (D_π, D_ζ, b)) : SkHead),
     (((k_JL, d_Tay, D_q), (D_Y, yCap, accCap)) : SkGrid),
     (((ηNum, ηDen, sddDM), (gScaleP, gScaleD, wScale)) : SkScale),
     (xMax, dMax, D_seg_inv)), (raw, piL)))

private def skPreStage3Fn (C_tS d_tS : ℕ)
    (z : ℕ × ((SkHead × SkGrid × SkScale × (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ))) : SketchPreproc :=
  let sddIters := 2 * Nat.clog 2 z.1 + 2
  let hd := z.2.1.1; let gr := z.2.1.2.1; let sc := z.2.1.2.2.1; let xm := z.2.1.2.2.2
  let raw := z.2.2.1; let piL := z.2.2.2
  let n := hd.1.1; let m := hd.1.2.1; let D_π := hd.2.1
  let D_q := gr.1.2.2; let D_Y := gr.2.1; let yCap := gr.2.2.1
  let sddDM := sc.1.2.2; let gScaleP := sc.2.1; let gScaleD := sc.2.2.1; let wScale := sc.2.2.2
  let R_sdd_max :=
    sketchSDDRBound n m D_π sddDM gScaleP gScaleD wScale xm.1 xm.2.1 D_Y yCap sddIters
  let ell_sdd := Nat.clog 2 R_sdd_max + 1
  let sddSliceLen := C_tS * ((n + m + 1) * (sddIters + 1)) * ell_sdd ^ d_tS
  let qL := (Countdown.run qInvDone qInvStepFn n ((n, 0, D_π, D_q), (piL, List.replicate n 0))).2.2
  ((hd, gr, sc, (sddIters, sddSliceLen, xm.2.2)), (raw, piL, qL))

private noncomputable def skPreStage1Reg : VerifiedRegion skPreStage1Fn :=
  (verified_action(fun raw : List ℕ => (raw.getD 3 0, raw))
    |>.thenDo piColTabReg
    |>.thenDo (verified_action(fun z : (ℕ × List ℕ) × List ℕ =>
      let raw := z.1.2; let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
      ((((t * m, 0, 0, 21 + 2 * n + 3 * m), raw) : MaxScanState), z.2)))
    |>.thenDo (maxScanLoopReg.first (List ℕ))
    |>.thenDo (verified_action(fun z : MaxScanState × List ℕ =>
      let raw := z.1.2; let xMax := z.1.1.2.2.1
      let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
      ((((t * n, 0, 0, 22 + 2 * n + 3 * m + 2 * (t * m)), raw) : MaxScanState), (xMax, z.2))))
    |>.thenDo (maxScanLoopReg.first (ℕ × List ℕ))
    |>.thenDo (verified_action(fun z : MaxScanState × (ℕ × List ℕ) =>
      let raw := z.1.2; let dMax := z.1.1.2.2.1; let xMax := z.2.1; let piL := z.2.2
      let n := raw.getD 3 0
      (10 * n * n, (xMax, dMax, raw, piL))))).congr (fun raw => by
    dsimp only [skPreStage1Fn, piColTabLen, piColTabWord, Countdown.output, maxScanRem]
    have hm1 := maxScanStep_preserves_raw (raw.getD 5 0 * raw.getD 4 0)
      ((raw.getD 5 0 * raw.getD 4 0, 0, 0, 21 + 2 * raw.getD 3 0 + 3 * raw.getD 4 0), raw)
    have hm2 := maxScanStep_preserves_raw (raw.getD 5 0 * raw.getD 3 0)
      ((raw.getD 5 0 * raw.getD 3 0, 0, 0,
        22 + 2 * raw.getD 3 0 + 3 * raw.getD 4 0 + 2 * (raw.getD 5 0 * raw.getD 4 0)), raw)
    have hpi : List.map (piColTabWord (raw.getD 3 0, raw)) (List.range (raw.getD 3 0)) =
        List.map (piColWord raw) (List.range (raw.getD 3 0)) := rfl
    rw [hm1, hm2]
    dsimp only
    rw [hpi])

private noncomputable def skPreStage2Reg (a : ℕ) : VerifiedRegion (skPreStage2Fn a) :=
  (ceilLogRegion.first (ℕ × ℕ × List ℕ × List ℕ)
    |>.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ × List ℕ × List ℕ) =>
      let l1 := z.1; let xMax := z.2.1; let dMax := z.2.2.1; let raw := z.2.2.2.1
      let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
      let D_π := raw.getD 6 0; let σNum := raw.getD 7 0; let σDen := raw.getD 8 0
      let ε₀Num := raw.getD 9 0; let ε₀Den := raw.getD 10 0; let κNum := raw.getD 11 0
      let κDen := raw.getD 12 0; let ηNum := raw.getD 13 0; let ηDen := raw.getD 14 0
      let D_x := raw.getD 15 0; let D_d := raw.getD 16 0; let D_ζ := raw.getD 17 0
      let R_pub := 2 + n + m + t + D_π + σNum + σDen + ε₀Num + ε₀Den +
        κNum + κDen + ηNum + ηDen + D_x + D_d + D_ζ + xMax + dMax
      (R_pub, (l1, xMax, dMax, raw, z.2.2.2.2))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo ((VerifiedRegion.fixedScale (a + 2)).first (ℕ × ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let a2l2 := z.1; let l1 := z.2.1; let xMax := z.2.2.1; let dMax := z.2.2.2.1
      let raw := z.2.2.2.2.1; let n := raw.getD 3 0; let t := raw.getD 5 0
      let ηNum := raw.getD 13 0; let ηDen := raw.getD 14 0; let D_ζ := raw.getD 17 0
      let b := skNatMax 1 ((ηNum * t + 2 * ηDen - 1) / (2 * ηDen))
      (8000 * b * n * D_ζ, (l1, a2l2, xMax, dMax, raw, z.2.2.2.2.2))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_action(fun z : ℕ × (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let l3 := z.1; let l1 := z.2.1; let a2l2 := z.2.2.1
      let xMax := z.2.2.2.1; let dMax := z.2.2.2.2.1; let raw := z.2.2.2.2.2.1
      let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
      let D_π := raw.getD 6 0; let σNum := raw.getD 7 0; let σDen := raw.getD 8 0
      let ε₀Num := raw.getD 9 0; let ε₀Den := raw.getD 10 0; let κNum := raw.getD 11 0
      let κDen := raw.getD 12 0; let ηNum := raw.getD 13 0; let ηDen := raw.getD 14 0
      let D_x := raw.getD 15 0; let D_d := raw.getD 16 0; let D_ζ := raw.getD 17 0
      let b := skNatMax 1 ((ηNum * t + 2 * ηDen - 1) / (2 * ηDen))
      let D_seg_inv := 1000 * b * n * D_ζ
      let k_JL := 100 * D_ζ * D_ζ * (l1 + a2l2 + 4)
      let d_Tay := l3 + 2
      let D_q := 2000 * n * D_ζ
      let N_sdd := b * d_Tay * k_JL * t
      let R_pub := 2 + n + m + t + D_π + σNum + σDen + ε₀Num + ε₀Den +
        κNum + κDen + ηNum + ηDen + D_x + D_d + D_ζ + xMax + dMax
      let D_Y := skNatMax (64 * (d_Tay + 1) * k_JL * D_seg_inv) (2 * N_sdd + R_pub + 2)
      let yCap := 10 * D_π * D_Y + 2
      let accCap := (t + 1) * yCap + 2
      let sddDM := D_π * σNum * κNum * ε₀Den * D_x * D_d
      let gScaleP := σNum * κNum * ε₀Den * D_x * D_d
      let gScaleD := D_π * σNum * ε₀Num * κDen * D_x
      let wScale := D_π * σDen * κNum * ε₀Den * D_d
      (2 * n * (2 * D_π * D_π * yCap + 1) * sddDM * D_Y + 2,
       (((((n, m, t), (D_π, D_ζ, b)) : SkHead),
         (((k_JL, d_Tay, D_q), (D_Y, yCap, accCap)) : SkGrid),
         (((ηNum, ηDen, sddDM), (gScaleP, gScaleD, wScale)) : SkScale),
         (xMax, dMax, D_seg_inv)), (raw, z.2.2.2.2.2.2)))))).congr (fun _ => rfl)

private noncomputable def skPreStage3Reg (C_tS d_tS : ℕ) : VerifiedRegion (skPreStage3Fn C_tS d_tS) :=
  (ceilLogRegion.first ((SkHead × SkGrid × SkScale × (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ))
    |>.thenDo (verified_action(fun z :
        ℕ × ((SkHead × SkGrid × SkScale × (ℕ × ℕ × ℕ)) × (List ℕ × List ℕ)) =>
      let sddIters := 2 * z.1 + 2
      let hd := z.2.1.1; let gr := z.2.1.2.1; let sc := z.2.1.2.2.1; let xm := z.2.1.2.2.2
      let n := hd.1.1; let m := hd.1.2.1; let D_π := hd.2.1
      let D_Y := gr.2.1; let yCap := gr.2.2.1
      let sddDM := sc.1.2.2; let gScaleP := sc.2.1; let gScaleD := sc.2.2.1; let wScale := sc.2.2.2
      let R_sdd_max :=
        sketchSDDRBound n m D_π sddDM gScaleP gScaleD wScale xm.1 xm.2.1 D_Y yCap sddIters
      (R_sdd_max, ((hd, gr, sc, (sddIters, xm.2.2)), z.2.2))))
    |>.thenDo (ceilLogRegion.first ((SkHead × SkGrid × SkScale × (ℕ × ℕ)) × (List ℕ × List ℕ)))
    |>.thenDo (verified_action(fun z :
        ℕ × ((SkHead × SkGrid × SkScale × (ℕ × ℕ)) × (List ℕ × List ℕ)) =>
      (z.1 + 1, z.2)))
    |>.thenDo ((VerifiedRegion.fixedPower d_tS).first
        ((SkHead × SkGrid × SkScale × (ℕ × ℕ)) × (List ℕ × List ℕ)))
    |>.thenDo (verified_action(fun z :
        ℕ × ((SkHead × SkGrid × SkScale × (ℕ × ℕ)) × (List ℕ × List ℕ)) =>
      let hd := z.2.1.1; let sddIters := z.2.1.2.2.2.1
      let n := hd.1.1; let m := hd.1.2.1
      (((n + m + 1) * (sddIters + 1)) * z.1, z.2)))
    |>.thenDo ((VerifiedRegion.fixedScale C_tS).first
        ((SkHead × SkGrid × SkScale × (ℕ × ℕ)) × (List ℕ × List ℕ)))
    |>.thenDo (verified_action(fun z :
        ℕ × ((SkHead × SkGrid × SkScale × (ℕ × ℕ)) × (List ℕ × List ℕ)) =>
      let hd := z.2.1.1; let gr := z.2.1.2.1; let sc := z.2.1.2.2.1
      let sddIters := z.2.1.2.2.2.1; let D_seg_inv := z.2.1.2.2.2.2
      let n := hd.1.1
      (n, (((hd, gr, sc, (sddIters, z.1, D_seg_inv)) : SkPreScalars), z.2.2))))
    |>.thenDo (zeroNatListRegion.first (SkPreScalars × (List ℕ × List ℕ)))
    |>.thenDo (verified_action(fun z : List ℕ × (SkPreScalars × (List ℕ × List ℕ)) =>
      let p := z.2.1; let n := p.1.1.1; let D_π := p.1.2.1; let D_q := p.2.1.1.2.2
      ((((n, 0, D_π, D_q), (z.2.2.2, z.1)) : QInvState), (p, z.2.2.1))))
    |>.thenDo (approxInvSqrtPiLoopRegion.first (SkPreScalars × List ℕ))
    |>.thenDo (verified_action(fun z : QInvState × (SkPreScalars × List ℕ) =>
      ((z.2.1, (z.2.2, z.1.2.1, z.1.2.2)) : SketchPreproc)))).congr (fun z => by
    dsimp only [skPreStage3Fn, Countdown.output, qInvRem]
    have hq := qInvStep_preserves_piL z.2.1.1.1.1
      ((z.2.1.1.1.1, 0, z.2.1.1.2.1, z.2.1.2.1.1.2.2), (z.2.2.2, List.replicate z.2.1.1.1.1 0))
    rw [hq, ← Nat.mul_assoc C_tS])

/-- Compiled `O(n · log R + t · (n + m) + 1)` preprocessing region for `SketchInput`. -/
noncomputable def sketchPreprocessRegion (a C_tS d_tS : ℕ) :
    VerifiedRegion (sketchPreprocess a C_tS d_tS) :=
  ((skPreStage1Reg |>.thenDo (skPreStage2Reg a)) |>.thenDo (skPreStage3Reg C_tS d_tS)).congr (fun raw => by
    dsimp only [sketchPreprocess, skPreStage1Fn, skPreStage2Fn, skPreStage3Fn,
      Countdown.output, maxScanRem, qInvRem])

/-! ### 6.3 Compiled Initial Matrix Builder `sketchInitYRegion` & Normalizer `sketchNormRegion` -/

-- Pass 1 of initY: compute per-column signed `π`-weighted sums `(mPos[j], mNeg[j])` of `diag(q) * G`.
private abbrev InitMeanState :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)
-- `((rem, idx, n, k), (mPos, mNeg), (piL, qL, tape))`
private def initMeanRem (s : InitMeanState) : ℕ := s.1.1
private def initMeanDone (_ : InitMeanState) : ℕ := 0
private def initMeanStep (s : InitMeanState) : InitMeanState :=
  let rem := s.1.1; let idx := s.1.2.1; let n := s.1.2.2.1; let k := s.1.2.2.2
  let mPos := s.2.1.1; let mNeg := s.2.1.2
  let piL := s.2.2.1; let qL := s.2.2.2.1; let tape := s.2.2.2.2
  let v := idx / k; let j := idx % k
  let term := piL.getD v 0 * qL.getD v 0
  let bit := tape.getD (j * n + v) 0
  if bit = 1 then
    ((rem - 1, idx + 1, n, k), (mPos.set j (mPos.getD j 0 + term), mNeg), s.2.2)
  else
    ((rem - 1, idx + 1, n, k), (mPos, mNeg.set j (mNeg.getD j 0 + term)), s.2.2)

private noncomputable def initMeanStepReg : VerifiedRegion initMeanStep := verified_action(initMeanStep)
private noncomputable def initMeanProbe : CheckedProbe (Countdown.more initMeanRem initMeanDone) :=
  compile_checked_probe(Countdown.more initMeanRem initMeanDone)

private def initMeanBound : IterationBound (Kernel.call initMeanStep initMeanStepReg.plan.cost) where
  cap := skQuadEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
      SizeOK (m + 2 * m * m * k) s.2.1.1 ∧ SizeOK (m + 2 * m * m * k) s.2.1.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h1222,
      by simpa using h211, by simpa using h212, h221, h2221, h2222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hn, hk, hmp, hmn, hpi, hq, ht⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hpi_v : s.2.2.1.getD (s.1.2.1 / s.1.2.2.2) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hpi hm)
    have hq_v : s.2.2.2.1.getD (s.1.2.1 / s.1.2.2.2) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hq hm)
    have hBpos : 0 < m + 2 * m * m * k := by omega
    have hmp_j : s.2.1.1.getD (s.1.2.1 % s.1.2.2.2) 0 < m + 2 * m * m * k := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hmp hBpos)
    have hmn_j : s.2.1.2.getD (s.1.2.1 % s.1.2.2.2) 0 < m + 2 * m * m * k := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hmn hBpos)
    have hbound : m + 2 * m * m * k + 2 * m * m = m + 2 * m * m * (k + 1) := by ring
    have hterm_le : s.2.2.1.getD (s.1.2.1 / s.1.2.2.2) 0 * s.2.2.2.1.getD (s.1.2.1 / s.1.2.2.2) 0 ≤
        2 * m * m := by nlinarith
    have hle_w : m + 2 * m * m * k ≤ m + 2 * m * m * (k + 1) := by rw [← hbound]; omega
    have hmp' := hmp.widen hle_w
    have hmn' := hmn.widen hle_w
    unfold initMeanStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hn, hk,
        SizeOK.set hmp' (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)), hmn', hpi, hq, ht⟩
    · dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hn, hk,
        hmp', SizeOK.set hmn' (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)), hpi, hq, ht⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hidx, hn, hk, hmp, hmn, hpi, hq, ht⟩ := hst
    change SizeOK (m + 2 * m * m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hidx.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hn.widen (by omega), hk.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hmp.widen (by omega), hmn.widen (by omega)⟩,
         SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hq.widen (by omega), ht.widen (by omega)⟩⟩⟩⟩

private instance : Growth initMeanRem := by unfold initMeanRem; infer_instance
private noncomputable def initMeanLoopReg :
    VerifiedRegion (Countdown.output initMeanRem initMeanDone initMeanStep) :=
  VerifiedRegion.countdown initMeanRem initMeanDone initMeanStep initMeanStepReg initMeanProbe
    (fun s _ => by unfold initMeanStep initMeanRem; dsimp only; split_ifs <;> rfl) initMeanBound

-- Pass 2 of initY: emit `yPos0, yNeg0` (length `n * k_JL`) via two `OwnedTabulate`s.
private abbrev InitTabIn := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
-- `((n, k, D_π, D_q, D_Y, yCap), (qL, mPos, mNeg, tape))`
private def initTabLen (x : InitTabIn) : ℕ := x.1.1 * x.1.2.1
private def initTabPosWord (x : InitTabIn) (idx : ℕ) : ℕ :=
  let n := x.1.1; let k := x.1.2.1; let D_π := x.1.2.2.1
  let D_q := x.1.2.2.2.1; let D_Y := x.1.2.2.2.2.1
  let v := idx / k; let j := idx % k
  let qv := x.2.1.getD v 0
  let mp := x.2.2.1.getD j 0; let mn := x.2.2.2.1.getD j 0
  let bit := x.2.2.2.2.getD (j * n + v) 0
  let rawP := (if bit = 1 then qv * D_π else 0) + mn
  let rawN := (if bit = 1 then 0 else qv * D_π) + mp
  let c := if rawP ≤ rawN then rawP else rawN
  ((rawP - c) * D_Y) / (D_π * D_q)
private def initTabNegWord (x : InitTabIn) (idx : ℕ) : ℕ :=
  let n := x.1.1; let k := x.1.2.1; let D_π := x.1.2.2.1
  let D_q := x.1.2.2.2.1; let D_Y := x.1.2.2.2.2.1
  let v := idx / k; let j := idx % k
  let qv := x.2.1.getD v 0
  let mp := x.2.2.1.getD j 0; let mn := x.2.2.2.1.getD j 0
  let bit := x.2.2.2.2.getD (j * n + v) 0
  let rawP := (if bit = 1 then qv * D_π else 0) + mn
  let rawN := (if bit = 1 then 0 else qv * D_π) + mp
  let c := if rawP ≤ rawN then rawP else rawN
  ((rawN - c) * D_Y) / (D_π * D_q)

private def initTabPosKeepFn (z : InitTabIn × ℕ) : (InitTabIn × ℕ) × ℕ := (z, initTabPosWord z.1 z.2)
private def initTabNegKeepFn (z : InitTabIn × ℕ) : (InitTabIn × ℕ) × ℕ := (z, initTabNegWord z.1 z.2)
private noncomputable def initTabPosKeepReg :
    VerifiedRegion (fun z : InitTabIn × ℕ => (z, initTabPosWord z.1 z.2)) :=
  (verified_action(initTabPosKeepFn)).congr (fun _ => rfl)
private noncomputable def initTabNegKeepReg :
    VerifiedRegion (fun z : InitTabIn × ℕ => (z, initTabNegWord z.1 z.2)) :=
  (verified_action(initTabNegKeepFn)).congr (fun _ => rfl)
private noncomputable def initTabPosTree : InvariantProgram initTabPosKeepReg.plan.kernel := .infer _
private noncomputable def initTabNegTree : InvariantProgram initTabNegKeepReg.plan.kernel := .infer _
private noncomputable def initTabPosBound : OutputBound (fun z : InitTabIn × ℕ => (z, initTabPosWord z.1 z.2)) :=
  Classical.choice (initTabPosKeepReg.code.outputBound (ht := initTabPosKeepReg.growth) initTabPosKeepReg.plan.correct)
private noncomputable def initTabNegBound : OutputBound (fun z : InitTabIn × ℕ => (z, initTabNegWord z.1 z.2)) :=
  Classical.choice (initTabNegKeepReg.code.outputBound (ht := initTabNegKeepReg.growth) initTabNegKeepReg.plan.correct)
private noncomputable def initTabPosPlan :
    Algorithm (fun x : InitTabIn => (x, (List.range (initTabLen x)).map (initTabPosWord x))) :=
  OwnedTabulate.plan initTabPosWord initTabPosKeepReg.plan initTabLen
private noncomputable def initTabNegPlan :
    Algorithm (fun x : InitTabIn => (x, (List.range (initTabLen x)).map (initTabNegWord x))) :=
  OwnedTabulate.plan initTabNegWord initTabNegKeepReg.plan initTabLen
private instance : Growth initTabPosPlan.cost := by
  letI := initTabPosKeepReg.growth
  change Growth (fun x : InitTabIn =>
    initTabLen x + 1 + OwnedTabulate.traverseWork initTabPosWord initTabPosKeepReg.plan initTabLen x)
  unfold OwnedTabulate.traverseWork initTabLen; infer_instance
private instance : Growth initTabNegPlan.cost := by
  letI := initTabNegKeepReg.growth
  change Growth (fun x : InitTabIn =>
    initTabLen x + 1 + OwnedTabulate.traverseWork initTabNegWord initTabNegKeepReg.plan initTabLen x)
  unfold OwnedTabulate.traverseWork initTabLen; infer_instance
private noncomputable def initTabPosReg :
    VerifiedRegion (fun x : InitTabIn => (x, (List.range (initTabLen x)).map (initTabPosWord x))) :=
  VerifiedRegion.ofPlan initTabPosPlan (compile_invariant_region(
    OwnedTabulate.tree initTabPosWord initTabPosKeepReg.plan initTabLen
      initTabPosKeepReg.code initTabPosTree initTabPosBound))
private noncomputable def initTabNegReg :
    VerifiedRegion (fun x : InitTabIn => (x, (List.range (initTabLen x)).map (initTabNegWord x))) :=
  VerifiedRegion.ofPlan initTabNegPlan (compile_invariant_region(
    OwnedTabulate.tree initTabNegWord initTabNegKeepReg.plan initTabLen
      initTabNegKeepReg.code initTabNegTree initTabNegBound))

-- Quintic envelope for `cenNormSqLoopReg`.
private def skQuintEnv : Envelope where
  eval m i := m + 4 * m * m * m * m * m * i + 2 * i
  mono hm hi := Nat.add_le_add
    (Nat.add_le_add hm
      (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm) hm) hm) hm) hm)
        hi))
    (Nat.mul_le_mul_left 2 hi)
  covers _ _ := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  small {_ _ f g} hf hg := by
    letI := hf; letI := hg
    exact Growth.add
      (f := fun x => f x + 4 * f x * f x * f x * f x * f x * g x)
      (g := fun x => 2 * g x)

-- Per-column signed `π`-weighted sums `(mPos[j], mNeg[j])` of any `(sPos, sNeg)` of length `n * k`.
private abbrev MatMeanState :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ)
-- `((rem, idx, k), (mPos, mNeg), (piL, sPos, sNeg))`
def matMeanRem (s : MatMeanState) : ℕ := s.1.1
def matMeanDone (_ : MatMeanState) : ℕ := 0
def matMeanStep (s : MatMeanState) : MatMeanState :=
  let rem := s.1.1; let idx := s.1.2.1; let k := s.1.2.2
  let mPos := s.2.1.1; let mNeg := s.2.1.2
  let piL := s.2.2.1; let sPos := s.2.2.2.1; let sNeg := s.2.2.2.2
  let v := idx / k; let j := idx % k
  let pv := piL.getD v 0
  let mp' := mPos.set j (mPos.getD j 0 + pv * sPos.getD idx 0)
  let mn' := mNeg.set j (mNeg.getD j 0 + pv * sNeg.getD idx 0)
  ((rem - 1, idx + 1, k), (mp', mn'), s.2.2)

private noncomputable def matMeanStepReg : VerifiedRegion matMeanStep := verified_action(matMeanStep)
private noncomputable def matMeanProbe : CheckedProbe (Countdown.more matMeanRem matMeanDone) :=
  compile_checked_probe(Countdown.more matMeanRem matMeanDone)

private def matMeanBound : IterationBound (Kernel.call matMeanStep matMeanStepReg.plan.cost) where
  cap := skQuadEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK (m + 2 * m * m * k) s.2.1.1 ∧ SizeOK (m + 2 * m * m * k) s.2.1.2 ∧
      SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h211, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h122,
      by simpa using h211, by simpa using h212, h221, h2221, h2222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hk, hmp, hmn, hpi, hsp, hsn⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hpi_v : s.2.2.1.getD (s.1.2.1 / s.1.2.2) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hpi hm)
    have hsp_v : s.2.2.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hsp hm)
    have hsn_v : s.2.2.2.2.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hsn hm)
    have hBpos : 0 < m + 2 * m * m * k := by omega
    have hmp_j : s.2.1.1.getD (s.1.2.1 % s.1.2.2) 0 < m + 2 * m * m * k := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hmp hBpos)
    have hmn_j : s.2.1.2.getD (s.1.2.1 % s.1.2.2) 0 < m + 2 * m * m * k := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hmn hBpos)
    have hbound : m + 2 * m * m * k + 2 * m * m = m + 2 * m * m * (k + 1) := by ring
    have htp : s.2.2.1.getD (s.1.2.1 / s.1.2.2) 0 * s.2.2.2.1.getD s.1.2.1 0 ≤ 2 * m * m := by nlinarith
    have htn : s.2.2.1.getD (s.1.2.1 / s.1.2.2) 0 * s.2.2.2.2.getD s.1.2.1 0 ≤ 2 * m * m := by nlinarith
    have hle_w : m + 2 * m * m * k ≤ m + 2 * m * m * (k + 1) := by rw [← hbound]; omega
    have hmp' := hmp.widen hle_w
    have hmn' := hmn.widen hle_w
    unfold matMeanStep; dsimp only
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk,
      SizeOK.set hmp' (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)),
      SizeOK.set hmn' (SizeOK.nat_iff.mpr (by rw [← hbound]; omega)), hpi, hsp, hsn⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hidx, hk, hmp, hmn, hpi, hsp, hsn⟩ := hst
    change SizeOK (m + 2 * m * m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hidx.widen (by omega), hk.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hmp.widen (by omega), hmn.widen (by omega)⟩,
         SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hsp.widen (by omega), hsn.widen (by omega)⟩⟩⟩⟩

private instance : Growth matMeanRem := by unfold matMeanRem; infer_instance
private noncomputable def matMeanLoopReg :
    VerifiedRegion (Countdown.output matMeanRem matMeanDone matMeanStep) :=
  VerifiedRegion.countdown matMeanRem matMeanDone matMeanStep matMeanStepReg matMeanProbe
    (fun _ _ => rfl) matMeanBound

private theorem matMeanStep_preserves_env (k : ℕ) (s : MatMeanState) :
    (Countdown.run matMeanDone matMeanStep k s).2.2 = s.2.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, matMeanDone, ↓reduceIte]
    exact ih (matMeanStep s)

-- Centered squared Π-Frobenius numerator `∑_{v, j} piL[v] * |D_π * sPos + mNeg - (D_π * sNeg + mPos)|²`.
private abbrev CenNormState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
-- `((rem, idx, k, D_π, acc), (piL, sPos, sNeg, mPos, mNeg))`
private def cenNormRem (s : CenNormState) : ℕ := s.1.1
private def cenNormDone (_ : CenNormState) : ℕ := 0
private def cenNormStep (s : CenNormState) : CenNormState :=
  let rem := s.1.1; let idx := s.1.2.1; let k := s.1.2.2.1
  let D_π := s.1.2.2.2.1; let acc := s.1.2.2.2.2
  let v := idx / k; let j := idx % k
  let rawP := D_π * s.2.2.1.getD idx 0 + s.2.2.2.2.2.getD j 0
  let rawN := D_π * s.2.2.2.1.getD idx 0 + s.2.2.2.2.1.getD j 0
  let d := if rawN ≤ rawP then rawP - rawN else rawN - rawP
  ((rem - 1, idx + 1, k, D_π, acc + s.2.1.getD v 0 * (d * d)), s.2)

private noncomputable def cenNormStepReg : VerifiedRegion cenNormStep := verified_action(cenNormStep)
private noncomputable def cenNormProbe : CheckedProbe (Countdown.more cenNormRem cenNormDone) :=
  compile_checked_probe(Countdown.more cenNormRem cenNormDone)

private def cenNormBound : IterationBound (Kernel.call cenNormStep cenNormStepReg.plan.cost) where
  cap := skQuintEnv
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK (m + 4 * m * m * m * m * m * k) s.1.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2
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
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, by simpa using h11, by simpa using h121, h1221, h12221,
      by simpa using h12222, h21, h221, h2221, h22221, h22222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hk, hDp, hacc, hpi, hsp, hsn, hmp, hmn⟩ := hst
    have hremv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hDpv := SizeOK.nat_iff.mp hDp
    have haccv := SizeOK.nat_iff.mp hacc
    have hpi_v : s.2.1.getD (s.1.2.1 / s.1.2.2.1) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hpi hm)
    have hsp_v : s.2.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hsp hm)
    have hsn_v : s.2.2.2.1.getD s.1.2.1 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hsn hm)
    have hmp_j : s.2.2.2.2.1.getD (s.1.2.1 % s.1.2.2.1) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hmp hm)
    have hmn_j : s.2.2.2.2.2.getD (s.1.2.1 % s.1.2.2.1) 0 < m := by
      rw [List.getD_eq_getElem?_getD]; exact SizeOK.nat_iff.mp (SizeOK.get hmn hm)
    set rawP := s.1.2.2.2.1 * s.2.2.1.getD s.1.2.1 0 + s.2.2.2.2.2.getD (s.1.2.1 % s.1.2.2.1) 0
    set rawN := s.1.2.2.2.1 * s.2.2.2.1.getD s.1.2.1 0 + s.2.2.2.2.1.getD (s.1.2.1 % s.1.2.2.1) 0
    set d := if rawN ≤ rawP then rawP - rawN else rawN - rawP
    have hrawP : rawP ≤ 2 * m * m := by
      have h1 : s.1.2.2.2.1 * s.2.2.1.getD s.1.2.1 0 ≤ m * m :=
        Nat.mul_le_mul (le_of_lt hDpv) (le_of_lt hsp_v)
      have h2 : m ≤ m * m := Nat.le_mul_self m
      have h3 : m * m + m * m = 2 * m * m := by ring
      dsimp only [rawP]; omega
    have hrawN : rawN ≤ 2 * m * m := by
      have h1 : s.1.2.2.2.1 * s.2.2.2.1.getD s.1.2.1 0 ≤ m * m :=
        Nat.mul_le_mul (le_of_lt hDpv) (le_of_lt hsn_v)
      have h2 : m ≤ m * m := Nat.le_mul_self m
      have h3 : m * m + m * m = 2 * m * m := by ring
      dsimp only [rawN]; omega
    have hd_le : d ≤ 2 * m * m := by dsimp [d]; split_ifs <;> omega
    have hterm : s.2.1.getD (s.1.2.1 / s.1.2.2.1) 0 * (d * d) ≤ 4 * m * m * m * m * m := by
      have h1 : d * d ≤ (2 * m * m) * (2 * m * m) := Nat.mul_le_mul hd_le hd_le
      have h2 : s.2.1.getD (s.1.2.1 / s.1.2.2.1) 0 * (d * d) ≤ m * ((2 * m * m) * (2 * m * m)) :=
        Nat.mul_le_mul (le_of_lt hpi_v) h1
      nlinarith
    have hbound : m + 4 * m * m * m * m * m * k + 4 * m * m * m * m * m =
        m + 4 * m * m * m * m * m * (k + 1) := by ring
    exact ⟨hm, SizeOK.nat_iff.mpr (by unfold cenNormStep; dsimp only; omega),
      SizeOK.nat_iff.mpr (by unfold cenNormStep; dsimp only; omega), hk, hDp,
      SizeOK.nat_iff.mpr (by
        unfold cenNormStep; dsimp only
        change s.1.2.2.2.2 + s.2.1.getD (s.1.2.1 / s.1.2.2.1) 0 * (d * d) < _
        rw [← hbound]; omega),
      hpi, hsp, hsn, hmp, hmn⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hidx, hk, hDp, hacc, hpi, hsp, hsn, hmp, hmn⟩ := hst
    change SizeOK (m + 4 * m * m * m * m * m * k + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hidx.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hk.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hDp.widen (by omega), hacc.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hsp.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hsn.widen (by omega),
             SizeOK.pair_iff.mpr ⟨hmp.widen (by omega), hmn.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth cenNormRem := by unfold cenNormRem; infer_instance
private noncomputable def cenNormLoopReg :
    VerifiedRegion (Countdown.output cenNormRem cenNormDone cenNormStep) :=
  VerifiedRegion.countdown cenNormRem cenNormDone cenNormStep cenNormStepReg cenNormProbe
    (fun _ _ => rfl) cenNormBound

private theorem cenNormStep_preserves_env (k : ℕ) (s : CenNormState) :
    (Countdown.run cenNormDone cenNormStep k s).2 = s.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, cenNormDone, ↓reduceIte]
    exact ih (cenNormStep s)

-- Centered rescaling `OwnedTabulate`s: `(piProj π * S) / (normNum / D_Y)` on grid `1 / D_Y`.
private abbrev CenRescaleIn :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
-- `((k, D_π, D_Y, normNum, yCap), (sPos, sNeg, mPos, mNeg))`
private def cenRescaleLen (x : CenRescaleIn) : ℕ := x.2.1.length
def cenRescalePosWord (x : CenRescaleIn) (idx : ℕ) : ℕ :=
  let k := x.1.1; let D_π := x.1.2.1; let D_Y := x.1.2.2.1
  let normNum := x.1.2.2.2.1; let yCap := x.1.2.2.2.2
  let j := idx % k
  let rawP := D_π * x.2.1.getD idx 0 + x.2.2.2.2.getD j 0
  let rawN := D_π * x.2.2.1.getD idx 0 + x.2.2.2.1.getD j 0
  let c := if rawP ≤ rawN then rawP else rawN
  let val := ((rawP - c) * D_Y) / (D_π * normNum)
  if yCap ≤ val then yCap else val
def cenRescaleNegWord (x : CenRescaleIn) (idx : ℕ) : ℕ :=
  let k := x.1.1; let D_π := x.1.2.1; let D_Y := x.1.2.2.1
  let normNum := x.1.2.2.2.1; let yCap := x.1.2.2.2.2
  let j := idx % k
  let rawP := D_π * x.2.1.getD idx 0 + x.2.2.2.2.getD j 0
  let rawN := D_π * x.2.2.1.getD idx 0 + x.2.2.2.1.getD j 0
  let c := if rawP ≤ rawN then rawP else rawN
  let val := ((rawN - c) * D_Y) / (D_π * normNum)
  if yCap ≤ val then yCap else val

private def cenRescalePosKeepFn (z : CenRescaleIn × ℕ) : (CenRescaleIn × ℕ) × ℕ :=
  (z, cenRescalePosWord z.1 z.2)
private def cenRescaleNegKeepFn (z : CenRescaleIn × ℕ) : (CenRescaleIn × ℕ) × ℕ :=
  (z, cenRescaleNegWord z.1 z.2)
private noncomputable def cenRescalePosKeepReg :
    VerifiedRegion (fun z : CenRescaleIn × ℕ => (z, cenRescalePosWord z.1 z.2)) :=
  (verified_action(cenRescalePosKeepFn)).congr (fun _ => rfl)
private noncomputable def cenRescaleNegKeepReg :
    VerifiedRegion (fun z : CenRescaleIn × ℕ => (z, cenRescaleNegWord z.1 z.2)) :=
  (verified_action(cenRescaleNegKeepFn)).congr (fun _ => rfl)
private noncomputable def cenRescalePosTree : InvariantProgram cenRescalePosKeepReg.plan.kernel := .infer _
private noncomputable def cenRescaleNegTree : InvariantProgram cenRescaleNegKeepReg.plan.kernel := .infer _
private noncomputable def cenRescalePosBound :
    OutputBound (fun z : CenRescaleIn × ℕ => (z, cenRescalePosWord z.1 z.2)) :=
  Classical.choice (cenRescalePosKeepReg.code.outputBound
    (ht := cenRescalePosKeepReg.growth) cenRescalePosKeepReg.plan.correct)
private noncomputable def cenRescaleNegBound :
    OutputBound (fun z : CenRescaleIn × ℕ => (z, cenRescaleNegWord z.1 z.2)) :=
  Classical.choice (cenRescaleNegKeepReg.code.outputBound
    (ht := cenRescaleNegKeepReg.growth) cenRescaleNegKeepReg.plan.correct)
private noncomputable def cenRescalePosPlan :
    Algorithm (fun x : CenRescaleIn => (x, (List.range (cenRescaleLen x)).map (cenRescalePosWord x))) :=
  OwnedTabulate.plan cenRescalePosWord cenRescalePosKeepReg.plan cenRescaleLen
private noncomputable def cenRescaleNegPlan :
    Algorithm (fun x : CenRescaleIn => (x, (List.range (cenRescaleLen x)).map (cenRescaleNegWord x))) :=
  OwnedTabulate.plan cenRescaleNegWord cenRescaleNegKeepReg.plan cenRescaleLen
private instance : Growth cenRescalePosPlan.cost := by
  letI := cenRescalePosKeepReg.growth
  change Growth (fun x : CenRescaleIn =>
    cenRescaleLen x + 1 + OwnedTabulate.traverseWork cenRescalePosWord cenRescalePosKeepReg.plan cenRescaleLen x)
  unfold OwnedTabulate.traverseWork cenRescaleLen; infer_instance
private instance : Growth cenRescaleNegPlan.cost := by
  letI := cenRescaleNegKeepReg.growth
  change Growth (fun x : CenRescaleIn =>
    cenRescaleLen x + 1 + OwnedTabulate.traverseWork cenRescaleNegWord cenRescaleNegKeepReg.plan cenRescaleLen x)
  unfold OwnedTabulate.traverseWork cenRescaleLen; infer_instance
private noncomputable def cenRescalePosTabReg :
    VerifiedRegion (fun x : CenRescaleIn => (x, (List.range (cenRescaleLen x)).map (cenRescalePosWord x))) :=
  VerifiedRegion.ofPlan cenRescalePosPlan (compile_invariant_region(
    OwnedTabulate.tree cenRescalePosWord cenRescalePosKeepReg.plan cenRescaleLen
      cenRescalePosKeepReg.code cenRescalePosTree cenRescalePosBound))
private noncomputable def cenRescaleNegTabReg :
    VerifiedRegion (fun x : CenRescaleIn => (x, (List.range (cenRescaleLen x)).map (cenRescaleNegWord x))) :=
  VerifiedRegion.ofPlan cenRescaleNegPlan (compile_invariant_region(
    OwnedTabulate.tree cenRescaleNegWord cenRescaleNegKeepReg.plan cenRescaleLen
      cenRescaleNegKeepReg.code cenRescaleNegTree cenRescaleNegBound))

/-- Input to centered Π-normalization: `((n, k, D_π, D_Y, yCap), (piL, sPos, sNeg))`. -/
abbrev NormIn := (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
/-- Output of centered Π-normalization: `((normNum, (yPos, yNeg)), piL)`. -/
abbrev NormOut := (ℕ × (List ℕ × List ℕ)) × List ℕ

def sketchNormKeepFn (x : NormIn) : NormOut :=
  let n := x.1.1; let k := x.1.2.1; let D_π := x.1.2.2.1
  let D_Y := x.1.2.2.2.1; let yCap := x.1.2.2.2.2
  let piL := x.2.1; let sPos := x.2.2.1; let sNeg := x.2.2.2
  let mm := Countdown.output matMeanRem matMeanDone matMeanStep
    ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (piL, sPos, sNeg))
  let mPos := mm.2.1.1; let mNeg := mm.2.1.2
  let cn := Countdown.output cenNormRem cenNormDone cenNormStep
    ((n * k, 0, k, D_π, 0), (piL, sPos, sNeg, mPos, mNeg))
  let normNum := Nat.sqrt (cn.1.2.2.2.2 / (D_π * D_π * D_π))
  let rIn : CenRescaleIn := ((k, D_π, D_Y, normNum, yCap), (sPos, sNeg, mPos, mNeg))
  let yPos := (List.range sPos.length).map (cenRescalePosWord rIn)
  let yNeg := (List.range sPos.length).map (cenRescaleNegWord rIn)
  ((normNum, (yPos, yNeg)), piL)

private noncomputable def skNormStage1Reg :=
  ((((((verified_action(fun x : NormIn => (x.1.2.1, x)))
      |>.thenDo (zeroNatListRegion.first NormIn))
      |>.thenDo (verified_action(fun z : List ℕ × NormIn => (z.2.1.2.1, (z.1, z.2)))))
      |>.thenDo (zeroNatListRegion.first (List ℕ × NormIn)))
      |>.thenDo (verified_action(fun z : List ℕ × (List ℕ × NormIn) =>
        let mNeg0 := z.1; let mPos0 := z.2.1; let x := z.2.2
        let n := x.1.1; let k := x.1.2.1
        ((((n * k, 0, k), (mPos0, mNeg0), x.2) : MatMeanState), x.1))))
      |>.thenDo (matMeanLoopReg.first (ℕ × ℕ × ℕ × ℕ × ℕ)))
      |>.thenDo (verified_action(fun z : MatMeanState × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let mm := z.1; let sc := z.2
        let n := sc.1; let k := sc.2.1; let D_π := sc.2.2.1
        ((((n * k, 0, k, D_π, 0),
          (mm.2.2.1, mm.2.2.2.1, mm.2.2.2.2, mm.2.1.1, mm.2.1.2)) : CenNormState), sc)))

private noncomputable def skNormStage2Reg :=
  ((((((cenNormLoopReg.first (ℕ × ℕ × ℕ × ℕ × ℕ))
      |>.thenDo (verified_action(fun z : CenNormState × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let cn := z.1; let sc := z.2; let D_π := sc.2.2.1
        (cn.1.2.2.2.2 / (D_π * D_π * D_π), (sc, cn.2)))))
      |>.thenDo (natSqrtRegion.first ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))))
      |>.thenDo (verified_action(fun z : ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)) =>
        let normNum := z.1; let sc := z.2.1; let ls := z.2.2
        let k := sc.2.1; let D_π := sc.2.2.1; let D_Y := sc.2.2.2.1; let yCap := sc.2.2.2.2
        ((((k, D_π, D_Y, normNum, yCap), (ls.2.1, ls.2.2.1, ls.2.2.2.1, ls.2.2.2.2)) : CenRescaleIn),
         (normNum, ls.1)))))
      |>.thenDo (cenRescalePosTabReg.first (ℕ × List ℕ)))
      |>.thenDo (verified_action(fun z : (CenRescaleIn × List ℕ) × (ℕ × List ℕ) =>
        (z.1.1, (z.1.2, z.2)))))
      |>.thenDo (cenRescaleNegTabReg.first (List ℕ × (ℕ × List ℕ)))
      |>.thenDo (verified_moving_action(fun z : (CenRescaleIn × List ℕ) × (List ℕ × (ℕ × List ℕ)) =>
        (((z.2.2.1, (z.2.1, z.1.2)), z.2.2.2) : NormOut)))

/-- Compiled `O(n · k + log R + 1)` centered Π-normalization region (`piProj π * S / ‖piProj π * S‖_Π`). -/
noncomputable def sketchNormKeepRegion : VerifiedRegion sketchNormKeepFn :=
  (skNormStage1Reg |>.thenDo skNormStage2Reg)
      |>.congr (fun x => by
        dsimp only [sketchNormKeepFn, Countdown.output, matMeanRem, cenNormRem, cenRescaleLen]
        have hm := matMeanStep_preserves_env (x.1.1 * x.1.2.1)
          ((x.1.1 * x.1.2.1, 0, x.1.2.1),
           (List.replicate x.1.2.1 0, List.replicate x.1.2.1 0), x.2)
        have hc := cenNormStep_preserves_env (x.1.1 * x.1.2.1)
          ((x.1.1 * x.1.2.1, 0, x.1.2.1, x.1.2.2.1, 0),
           (x.2.1, x.2.2.1, x.2.2.2,
            (Countdown.run matMeanDone matMeanStep (x.1.1 * x.1.2.1)
              ((x.1.1 * x.1.2.1, 0, x.1.2.1),
               (List.replicate x.1.2.1 0, List.replicate x.1.2.1 0), x.2)).2.1.1,
            (Countdown.run matMeanDone matMeanStep (x.1.1 * x.1.2.1)
              ((x.1.1 * x.1.2.1, 0, x.1.2.1),
               (List.replicate x.1.2.1 0, List.replicate x.1.2.1 0), x.2)).2.1.2))
        rw [hm, hc])

private theorem initMeanStep_preserves_env (k : ℕ) (s : InitMeanState) :
    (Countdown.run initMeanDone initMeanStep k s).2.2 = s.2.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run, initMeanDone, ↓reduceIte]
    have hstep : (initMeanStep s).2.2 = s.2.2 := by
      unfold initMeanStep; dsimp only; split_ifs <;> rfl
    rw [ih (initMeanStep s), hstep]

/-- Initial matrix builder: creates centered, Π-normalized `(yPos0, yNeg0)` from fair bits `[0, k·n)`. -/
def sketchInitYFn (z : SketchPreproc × List ℕ) :
    (ℕ × (List ℕ × List ℕ)) × (SketchPreproc × List ℕ) :=
  let prep := z.1; let tape := z.2
  let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
  let k := prep.1.2.1.1.1; let D_q := prep.1.2.1.1.2.2
  let D_Y := prep.1.2.1.2.1; let yCap := prep.1.2.1.2.2.1
  let piL := prep.2.2.1; let qL := prep.2.2.2
  let im := Countdown.output initMeanRem initMeanDone initMeanStep
    ((n * k, 0, n, k), (List.replicate k 0, List.replicate k 0), (piL, qL, tape))
  let tIn : InitTabIn := ((n, k, D_π, D_q, D_Y, yCap), (qL, im.2.1.1, im.2.1.2, tape))
  let rPos := (List.range (n * k)).map (initTabPosWord tIn)
  let rNeg := (List.range (n * k)).map (initTabNegWord tIn)
  let nm := sketchNormKeepFn ((n, k, D_π, D_Y, yCap), (piL, rPos, rNeg))
  let fl0 := if nm.1.1 = 0 then 1 else 0
  ((fl0, nm.1.2), (prep, tape))

private noncomputable def skInitStage1Reg :=
  ((((((verified_action(fun z : SketchPreproc × List ℕ => (z.1.1.2.1.1.1, z)))
      |>.thenDo (zeroNatListRegion.first (SketchPreproc × List ℕ)))
      |>.thenDo (verified_action(fun z : List ℕ × (SketchPreproc × List ℕ) =>
        (z.2.1.1.2.1.1.1, (z.1, z.2)))))
      |>.thenDo (zeroNatListRegion.first (List ℕ × (SketchPreproc × List ℕ))))
      |>.thenDo (verified_action(fun z : List ℕ × (List ℕ × (SketchPreproc × List ℕ)) =>
        let mNeg0 := z.1; let mPos0 := z.2.1; let prep := z.2.2.1; let tape := z.2.2.2
        let n := prep.1.1.1.1; let k := prep.1.2.1.1.1
        ((((n * k, 0, n, k), (mPos0, mNeg0), (prep.2.2.1, prep.2.2.2, tape)) : InitMeanState),
         (prep.1, prep.2.1)))))
      |>.thenDo (initMeanLoopReg.first (SkPreScalars × List ℕ)))
      |>.thenDo (verified_action(fun z : InitMeanState × (SkPreScalars × List ℕ) =>
        let im := z.1; let sc := z.2.1; let rawS := z.2.2
        let n := sc.1.1.1; let D_π := sc.1.2.1
        let k := sc.2.1.1.1; let D_q := sc.2.1.1.2.2
        let D_Y := sc.2.1.2.1; let yCap := sc.2.1.2.2.1
        ((((n, k, D_π, D_q, D_Y, yCap), (im.2.2.2.1, im.2.1.1, im.2.1.2, im.2.2.2.2)) : InitTabIn),
         (sc, rawS, im.2.2.1))))

private noncomputable def skInitStage2Reg :=
  (((((initTabPosReg.first (SkPreScalars × List ℕ × List ℕ))
      |>.thenDo (verified_action(fun z : (InitTabIn × List ℕ) × (SkPreScalars × List ℕ × List ℕ) =>
        (z.1.1, (z.1.2, z.2)))))
      |>.thenDo (initTabNegReg.first (List ℕ × (SkPreScalars × List ℕ × List ℕ))))
      |>.thenDo (verified_moving_action(fun z : (InitTabIn × List ℕ) × (List ℕ × (SkPreScalars × List ℕ × List ℕ)) =>
        let tIn := z.1.1; let rNeg := z.1.2; let rPos := z.2.1
        let sc := z.2.2.1; let rawS := z.2.2.2.1; let piL := z.2.2.2.2
        let n := sc.1.1.1; let D_π := sc.1.2.1
        let k := sc.2.1.1.1; let D_Y := sc.2.1.2.1; let yCap := sc.2.1.2.2.1
        ((((n, k, D_π, D_Y, yCap), (piL, rPos, rNeg)) : NormIn),
         (sc, rawS, tIn.2.1, tIn.2.2.2.2)))))
      |>.thenDo (sketchNormKeepRegion.first (SkPreScalars × List ℕ × List ℕ × List ℕ)))
      |>.thenDo (verified_action(fun z : NormOut × (SkPreScalars × List ℕ × List ℕ × List ℕ) =>
        let nm := z.1; let sc := z.2.1; let rawS := z.2.2.1; let qL := z.2.2.2.1; let tape := z.2.2.2.2
        let fl0 := if nm.1.1 = 0 then 1 else 0
        (((fl0, nm.1.2), ((sc, (rawS, nm.2, qL)), tape)) :
          (ℕ × (List ℕ × List ℕ)) × (SketchPreproc × List ℕ))))

noncomputable def sketchInitYRegion : VerifiedRegion sketchInitYFn :=
  (skInitStage1Reg |>.thenDo skInitStage2Reg)
      |>.congr (fun z => by
        dsimp only [sketchInitYFn, Countdown.output, initMeanRem, initTabLen]
        have hi := initMeanStep_preserves_env (z.1.1.1.1.1 * z.1.1.2.1.1.1)
          ((z.1.1.1.1.1 * z.1.1.2.1.1.1, 0, z.1.1.1.1.1, z.1.1.2.1.1.1),
           (List.replicate z.1.1.2.1.1.1 0, List.replicate z.1.1.2.1.1.1 0),
           (z.1.2.2.1, z.1.2.2.2, z.2))
        rw [hi]
        rfl)


/-- Outer segment-loop state: `((rem, sliceIdx, failFlag), (yPos, yNeg), (prep, tape))`. -/
abbrev SegState := (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (SketchPreproc × List ℕ)

/-! ### 7.3 Exact-Centering Output Packer & Full Compiled `sketchFullRegion` -/

private abbrev PackIn := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)
-- `((len, k, D_π, _), (yPos, yNeg, mPos, mNeg))`
private def packLen (x : PackIn) : ℕ := x.1.1
def packPosWord (x : PackIn) (idx : ℕ) : ℕ :=
  let k := x.1.2.1; let D_π := x.1.2.2.1; let j := idx % k
  let rawP := D_π * x.2.1.getD idx 0 + x.2.2.2.2.getD j 0
  let rawN := D_π * x.2.2.1.getD idx 0 + x.2.2.2.1.getD j 0
  let c := if rawP ≤ rawN then rawP else rawN
  rawP - c
def packNegWord (x : PackIn) (idx : ℕ) : ℕ :=
  let k := x.1.2.1; let D_π := x.1.2.2.1; let j := idx % k
  let rawP := D_π * x.2.1.getD idx 0 + x.2.2.2.2.getD j 0
  let rawN := D_π * x.2.2.1.getD idx 0 + x.2.2.2.1.getD j 0
  let c := if rawP ≤ rawN then rawP else rawN
  rawN - c

private def packPosKeepFn (z : PackIn × ℕ) : (PackIn × ℕ) × ℕ := (z, packPosWord z.1 z.2)
private def packNegKeepFn (z : PackIn × ℕ) : (PackIn × ℕ) × ℕ := (z, packNegWord z.1 z.2)
private noncomputable def packPosKeepReg : VerifiedRegion (fun z : PackIn × ℕ => (z, packPosWord z.1 z.2)) :=
  (verified_action(packPosKeepFn)).congr (fun _ => rfl)
private noncomputable def packNegKeepReg : VerifiedRegion (fun z : PackIn × ℕ => (z, packNegWord z.1 z.2)) :=
  (verified_action(packNegKeepFn)).congr (fun _ => rfl)
private noncomputable def packPosTree : InvariantProgram packPosKeepReg.plan.kernel := .infer _
private noncomputable def packNegTree : InvariantProgram packNegKeepReg.plan.kernel := .infer _
private noncomputable def packPosBound : OutputBound (fun z : PackIn × ℕ => (z, packPosWord z.1 z.2)) :=
  Classical.choice (packPosKeepReg.code.outputBound (ht := packPosKeepReg.growth) packPosKeepReg.plan.correct)
private noncomputable def packNegBound : OutputBound (fun z : PackIn × ℕ => (z, packNegWord z.1 z.2)) :=
  Classical.choice (packNegKeepReg.code.outputBound (ht := packNegKeepReg.growth) packNegKeepReg.plan.correct)
private noncomputable def packPosPlan :
    Algorithm (fun x : PackIn => (x, (List.range (packLen x)).map (packPosWord x))) :=
  OwnedTabulate.plan packPosWord packPosKeepReg.plan packLen
private noncomputable def packNegPlan :
    Algorithm (fun x : PackIn => (x, (List.range (packLen x)).map (packNegWord x))) :=
  OwnedTabulate.plan packNegWord packNegKeepReg.plan packLen
private instance : Growth packPosPlan.cost := by
  letI := packPosKeepReg.growth
  change Growth (fun x : PackIn =>
    packLen x + 1 + OwnedTabulate.traverseWork packPosWord packPosKeepReg.plan packLen x)
  unfold OwnedTabulate.traverseWork packLen; infer_instance
private instance : Growth packNegPlan.cost := by
  letI := packNegKeepReg.growth
  change Growth (fun x : PackIn =>
    packLen x + 1 + OwnedTabulate.traverseWork packNegWord packNegKeepReg.plan packLen x)
  unfold OwnedTabulate.traverseWork packLen; infer_instance
private noncomputable def packPosTabReg :
    VerifiedRegion (fun x : PackIn => (x, (List.range (packLen x)).map (packPosWord x))) :=
  VerifiedRegion.ofPlan packPosPlan (compile_invariant_region(
    OwnedTabulate.tree packPosWord packPosKeepReg.plan packLen packPosKeepReg.code packPosTree packPosBound))
private noncomputable def packNegTabReg :
    VerifiedRegion (fun x : PackIn => (x, (List.range (packLen x)).map (packNegWord x))) :=
  VerifiedRegion.ofPlan packNegPlan (compile_invariant_region(
    OwnedTabulate.tree packNegWord packNegKeepReg.plan packLen packNegKeepReg.code packNegTree packNegBound))

private def skPackOkTest (s : SegState) : Prop := s.1.2.2 = 0
private instance : DecidablePred skPackOkTest := fun s => inferInstanceAs (Decidable (s.1.2.2 = 0))
private noncomputable def skPackOkProbe : CheckedProbe skPackOkTest :=
  compile_checked_probe(skPackOkTest)

def sketchPackFn (s : SegState) : Output :=
  if s.1.2.2 = 0 then
    let prep := s.2.2.1
    let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
    let k := prep.1.2.1.1.1; let D_Y := prep.1.2.1.2.1
    let len := n * k
    let mm := Countdown.output matMeanRem matMeanDone matMeanStep
      ((len, 0, k), (List.replicate k 0, List.replicate k 0), (prep.2.2.1, s.2.1.1, s.2.1.2))
    let pIn : PackIn := ((len, k, D_π, 0), (s.2.1.1, s.2.1.2, mm.2.1.1, mm.2.1.2))
    let outP := (List.range len).map (packPosWord pIn)
    let outN := (List.range len).map (packNegWord pIn)
    (1, D_π * D_Y, [(k, 0)], zipPairs (outP, outN))
  else
    (0, 1, [], [])

private noncomputable def skPackMeanReg : VerifiedRegion (fun s : SegState =>
    let prep := s.2.2.1; let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
    let k := prep.1.2.1.1.1; let D_Y := prep.1.2.1.2.1; let len := n * k
    let mm := Countdown.output matMeanRem matMeanDone matMeanStep
      ((len, 0, k), (List.replicate k 0, List.replicate k 0), (prep.2.2.1, s.2.1.1, s.2.1.2))
    ((((len, k, D_π, 0), (s.2.1.1, s.2.1.2, mm.2.1.1, mm.2.1.2)) : PackIn), (k, D_π, D_Y))) :=
  (verified_action(fun s : SegState => (s.2.2.1.1.2.1.1.1, s))
    |>.thenDo (zeroNatListRegion.first SegState)
    |>.thenDo (verified_action(fun z : List ℕ × SegState =>
      (z.2.2.2.1.1.2.1.1.1, (z.1, z.2))))
    |>.thenDo (zeroNatListRegion.first (List ℕ × SegState))
    |>.thenDo (verified_moving_action(fun z : List ℕ × (List ℕ × SegState) =>
      let mn0 := z.1; let mp0 := z.2.1; let s := z.2.2
      let prep := s.2.2.1; let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
      let k := prep.1.2.1.1.1; let D_Y := prep.1.2.1.2.1; let len := n * k
      ((((len, 0, k), (mp0, mn0), (prep.2.2.1, s.2.1.1, s.2.1.2)) : MatMeanState),
       (len, k, D_π, D_Y))))
    |>.thenDo (matMeanLoopReg.first (ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action(fun z : MatMeanState × (ℕ × ℕ × ℕ × ℕ) =>
      let mm := z.1; let len := z.2.1
      let k := z.2.2.1; let D_π := z.2.2.2.1; let D_Y := z.2.2.2.2
      ((((len, k, D_π, 0), (mm.2.2.2.1, mm.2.2.2.2, mm.2.1.1, mm.2.1.2)) : PackIn),
       (k, D_π, D_Y)))))
    |>.congr (fun s => by
      dsimp only [Countdown.output, matMeanRem]
      have hm := matMeanStep_preserves_env (s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1)
        ((s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1, 0, s.2.2.1.1.2.1.1.1),
         (List.replicate s.2.2.1.1.2.1.1.1 0, List.replicate s.2.2.1.1.2.1.1.1 0),
         (s.2.2.1.2.2.1, s.2.1.1, s.2.1.2))
      rw [hm])

private noncomputable def skPackPairsReg : VerifiedRegion (fun z : PackIn × (ℕ × ℕ × ℕ) =>
    (zipPairs ((List.range z.1.1.1).map (packPosWord z.1),
      (List.range z.1.1.1).map (packNegWord z.1)), z.2)) :=
  (packPosTabReg.first (ℕ × ℕ × ℕ)
    |>.thenDo (verified_action(fun z : (PackIn × List ℕ) × (ℕ × ℕ × ℕ) =>
      (z.1.1, (z.1.2, z.2))))
    |>.thenDo (packNegTabReg.first (List ℕ × (ℕ × ℕ × ℕ)))
    |>.thenDo (verified_moving_action(fun z : (PackIn × List ℕ) × (List ℕ × (ℕ × ℕ × ℕ)) =>
      ((z.2.1, z.1.2), z.2.2)))
    |>.thenDo (zipPairsRegion.first (ℕ × ℕ × ℕ)))
    |>.congr (fun _ => rfl)

private noncomputable def skPackWrapReg :
    VerifiedRegion (fun z : List (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      ((1, z.2.2.1 * z.2.2.2, [(z.2.1, 0)], z.1) : Output)) :=
  (verified_action(fun z : List (ℕ × ℕ) × (ℕ × ℕ × ℕ) => (1, z))
    |>.thenDo (zeroNatListRegion.first (List (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
    |>.thenDo (verified_action(fun z : List ℕ × (List (ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      (1, (z.1.set 0 z.2.2.1, z.2))))
    |>.thenDo (zeroNatListRegion.first (List ℕ × (List (ℕ × ℕ) × (ℕ × ℕ × ℕ))))
    |>.thenDo (verified_action(fun z : List ℕ × (List ℕ × (List (ℕ × ℕ) × (ℕ × ℕ × ℕ))) =>
      ((z.2.1, z.1), z.2.2)))
    |>.thenDo (zipPairsRegion.first (List (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
    |>.thenDo (verified_action(fun z : List (ℕ × ℕ) × (List (ℕ × ℕ) × (ℕ × ℕ × ℕ)) =>
      ((1, z.2.2.2.1 * z.2.2.2.2, z.1, z.2.1) : Output))))
    |>.congr (fun z => by
      have hmeta : zipPairs ((List.replicate 1 0).set 0 z.2.1, List.replicate 1 0) =
          [(z.2.1, 0)] := by
        simp [zipPairs]
      dsimp only; rw [hmeta])

private noncomputable def skPackOkRegion : VerifiedRegion (fun s : SegState =>
    let prep := s.2.2.1; let n := prep.1.1.1.1; let D_π := prep.1.1.2.1
    let k := prep.1.2.1.1.1; let D_Y := prep.1.2.1.2.1; let len := n * k
    let mm := Countdown.output matMeanRem matMeanDone matMeanStep
      ((len, 0, k), (List.replicate k 0, List.replicate k 0), (prep.2.2.1, s.2.1.1, s.2.1.2))
    let pIn : PackIn := ((len, k, D_π, 0), (s.2.1.1, s.2.1.2, mm.2.1.1, mm.2.1.2))
    let outP := (List.range len).map (packPosWord pIn)
    let outN := (List.range len).map (packNegWord pIn)
    ((1, D_π * D_Y, [(k, 0)], zipPairs (outP, outN)) : Output)) :=
  ((skPackMeanReg |>.thenDo skPackPairsReg) |>.thenDo skPackWrapReg).congr (fun _ => rfl)

private def skEmptyPairsWord (_ : ℕ) (_ : ℕ) : ℕ × ℕ := (0, 0)
private def skEmptyPairsLen (_ : ℕ) : ℕ := 0
private noncomputable def skEmptyPairsStepReg :
    VerifiedRegion (fun z : ℕ × ℕ => (z, skEmptyPairsWord z.1 z.2)) :=
  verified_action(fun z : ℕ × ℕ => (z, skEmptyPairsWord z.1 z.2))
private noncomputable def skEmptyPairsTree :
    InvariantProgram skEmptyPairsStepReg.plan.kernel := .infer _
private noncomputable def skEmptyPairsBound :
    OutputBound (fun z : ℕ × ℕ => (z, skEmptyPairsWord z.1 z.2)) :=
  Classical.choice (skEmptyPairsStepReg.code.outputBound
    (ht := skEmptyPairsStepReg.growth) skEmptyPairsStepReg.plan.correct)
private noncomputable def skEmptyPairsPlan :
    Algorithm (fun n : ℕ => (n, (List.range (skEmptyPairsLen n)).map (skEmptyPairsWord n))) :=
  OwnedTabulate.plan skEmptyPairsWord skEmptyPairsStepReg.plan skEmptyPairsLen
private instance : Growth skEmptyPairsPlan.cost := by
  letI := skEmptyPairsStepReg.growth
  change Growth (fun n : ℕ =>
    skEmptyPairsLen n + 1 +
      OwnedTabulate.traverseWork skEmptyPairsWord skEmptyPairsStepReg.plan skEmptyPairsLen n)
  unfold OwnedTabulate.traverseWork skEmptyPairsLen; infer_instance
private noncomputable def skEmptyPairsTabReg :
    VerifiedRegion (fun n : ℕ =>
      (n, (List.range (skEmptyPairsLen n)).map (skEmptyPairsWord n))) :=
  VerifiedRegion.ofPlan skEmptyPairsPlan (compile_invariant_region(
    OwnedTabulate.tree skEmptyPairsWord skEmptyPairsStepReg.plan skEmptyPairsLen
      skEmptyPairsStepReg.code skEmptyPairsTree skEmptyPairsBound))
private noncomputable def skEmptyPairsRegion :
    VerifiedRegion (fun _ : ℕ => ([] : List (ℕ × ℕ))) :=
  (skEmptyPairsTabReg |>.thenDo (verified_action(fun z : ℕ × List (ℕ × ℕ) => z.2))).congr
    (fun _ => rfl)
private theorem skEmptyPairsRegion_cost (n : ℕ) : skEmptyPairsRegion.plan.cost n = 5 := by
  dsimp only [skEmptyPairsRegion, skEmptyPairsTabReg, skEmptyPairsPlan, skEmptyPairsLen,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.ofPlan_cost,
    VerifiedRegion.action_cost, OwnedTabulate.plan_cost, OwnedTabulate.traverseWork]
  rfl

private noncomputable def skPackFailRegion :
    VerifiedRegion (fun _ : SegState => ((0, 1, [], []) : Output)) :=
  (verified_moving_action(fun _ : SegState => (0 : ℕ))
    |>.thenDo skEmptyPairsRegion
    |>.thenDo (verified_action(fun l : List (ℕ × ℕ) => (0, l)))
    |>.thenDo (skEmptyPairsRegion.first (List (ℕ × ℕ)))
    |>.thenDo (verified_action(fun z : List (ℕ × ℕ) × List (ℕ × ℕ) =>
      ((0, 1, z.2, z.1) : Output)))).congr (fun _ => rfl)

noncomputable def sketchPackRegion : VerifiedRegion sketchPackFn :=
  (VerifiedRegion.branch skPackOkTest skPackOkProbe skPackOkRegion skPackFailRegion).congr (fun _ => rfl)


/-! ## 8. Specifications, Accuracy, Cost, Metric, Adaptive Risk, and `sketchRegion` -/

/-! ### 8.1 Preprocessing, Centering, Normalization, Initialization, & Packing Specs -/

structure SketchPreprocSpec (a C_tS d_tS : ℕ) (S : SketchInstance)
    (prep : SketchPreproc) : Prop where
  n_eq : prep.1.1.1.1 = S.n
  m_eq : prep.1.1.1.2.1 = S.m
  t_eq : prep.1.1.1.2.2 = S.t
  Dπ_eq : prep.1.1.2.1 = S.D_π
  Dζ_eq : prep.1.1.2.2.1 = S.D_ζ
  b_eq : prep.1.1.2.2.2 = (mkSketchParams a S).b
  k_eq : prep.1.2.1.1.1 = (mkSketchParams a S).k_JL
  dTay_eq : prep.1.2.1.1.2.1 = (mkSketchParams a S).d_Tay
  Dq_eq : prep.1.2.1.1.2.2 = (mkSketchParams a S).D_q
  DY_eq : prep.1.2.1.2.1 = (mkSketchParams a S).D_Y
  yCap_eq : prep.1.2.1.2.2.1 = (mkSketchParams a S).yCap
  accCap_eq : prep.1.2.1.2.2.2 = (S.t + 1) * (mkSketchParams a S).yCap + 2
  ηNum_eq : prep.1.2.2.1.1.1 = S.ηNum
  ηDen_eq : prep.1.2.2.1.1.2.1 = S.ηDen
  sddDM_eq : prep.1.2.2.1.1.2.2 = S.sddDM
  gScaleP_eq : prep.1.2.2.1.2.1 = S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d
  gScaleD_eq : prep.1.2.2.1.2.2.1 = S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x
  wScale_eq : prep.1.2.2.1.2.2.2 = S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d
  sddIters_eq : prep.1.2.2.2.1 =
    2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * (mkSketchParams a S).yCap + 1) *
      S.sddDM * (mkSketchParams a S).D_Y + 2) + 2
  sddSliceLen_eq : prep.1.2.2.2.2.1 =
    let P := mkSketchParams a S
    let sddIt := 2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) *
      S.sddDM * P.D_Y + 2) + 2
    let R_sdd_max := sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap sddIt
    C_tS * ((S.n + S.m + 1) * (sddIt + 1)) * (Nat.clog 2 R_sdd_max + 1) ^ d_tS
  Dseg_eq : prep.1.2.2.2.2.2 = (mkSketchParams a S).D_seg_inv
  raw_eq : prep.2.1 = Formalgo.Code.encode (Value := ℕ) S.sections
  piL_len : prep.2.2.1.length = S.n
  piL_get : ∀ v : Fin S.n, prep.2.2.1.getD v.val 0 = S.piNum v
  qL_len : prep.2.2.2.length = S.n
  qL_get : ∀ v : Fin S.n,
    prep.2.2.2.getD v.val 0 = approxInvSqrtPiNum S.D_π (S.piNum v) (mkSketchParams a S).D_q

private theorem sketchPreprocess_xMax_eq (S : SketchInstance) :
    let raw := Formalgo.Code.encode (Value := ℕ) S.sections
    (Countdown.run maxScanDone maxScanStep (S.t * S.m)
      ((S.t * S.m, 0, 0, 21 + 2 * S.n + 3 * S.m), raw)).1.2.2.1 = S.xMaxNum := by
  intro raw
  have htab := S.tables_getD
  dsimp only at htab
  by_cases hm0 : S.m = 0
  · simp only [hm0, Nat.mul_zero, Countdown.run]
    unfold SketchInstance.xMaxNum
    have : IsEmpty (Fin S.m) := by rw [hm0]; exact Fin.isEmpty
    simp only [Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero]
    exact (le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)).symm
  · let fX : Fin (S.t * S.m) → ℕ := fun idx =>
      S.xNum ⟨idx.val / S.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.m S.t]; exact idx.isLt)⟩
             ⟨idx.val % S.m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
    have hfX : ∀ i : Fin (S.t * S.m),
        raw.getD (21 + 2 * S.n + 3 * S.m + 2 * i.val + 1) 0 = fX i := by
      intro i
      let s : Fin S.t := ⟨i.val / S.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.m S.t]; exact i.isLt)⟩
      let e : Fin S.m := ⟨i.val % S.m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
      have hdm : s.val * S.m + e.val = i.val := by
        dsimp [s, e]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val S.m
      have h1 := htab.2.2.1 s e
      rw [hdm] at h1; exact h1
    rw [maxScan_spec fX raw (21 + 2 * S.n + 3 * S.m) hfX (S.t * S.m) 0 0 (by omega) (by simp)]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      let s : Fin S.t := ⟨i.val / S.m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.m S.t]; exact i.isLt)⟩
      let e : Fin S.m := ⟨i.val % S.m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
      exact (Finset.le_sup (f := fun e' => S.xNum s e') (Finset.mem_univ e)).trans
        (Finset.le_sup (f := fun s' => Finset.univ.sup fun e' => S.xNum s' e') (Finset.mem_univ s))
    · refine Finset.sup_le fun s _ => Finset.sup_le fun e _ => ?_
      have hlt : s.val * S.m + e.val < S.t * S.m := by
        calc s.val * S.m + e.val < s.val * S.m + S.m := Nat.add_lt_add_left e.isLt _
          _ = (s.val + 1) * S.m := by ring
          _ ≤ S.t * S.m := Nat.mul_le_mul_right S.m s.isLt
      let idx : Fin (S.t * S.m) := ⟨s.val * S.m + e.val, hlt⟩
      have hfx_eq : fX idx = S.xNum s e := by
        have hdiv : (s.val * S.m + e.val) / S.m = s.val := by
          rw [Nat.mul_comm s.val S.m, Nat.mul_add_div (Nat.pos_of_ne_zero hm0),
            Nat.div_eq_of_lt e.isLt, Nat.add_zero]
        have hmod : (s.val * S.m + e.val) % S.m = e.val := by
          rw [Nat.mul_comm s.val S.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        simp [fX, idx, hdiv, hmod]
      rw [← hfx_eq]; exact Finset.le_sup (f := fX) (Finset.mem_univ idx)

private theorem sketchPreprocess_dMax_eq (S : SketchInstance) (hV : S.Valid) :
    let raw := Formalgo.Code.encode (Value := ℕ) S.sections
    (Countdown.run maxScanDone maxScanStep (S.t * S.n)
      ((S.t * S.n, 0, 0, 22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m)), raw)).1.2.2.1 = S.dMaxNum := by
  intro raw
  have htab := S.tables_getD
  dsimp only at htab
  have hn0 : S.n ≠ 0 := by have := hV.n_ge2; omega
  let fD : Fin (S.t * S.n) → ℕ := fun idx =>
    S.dNum ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.n S.t]; exact idx.isLt)⟩
           ⟨idx.val % S.n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
  have hfD : ∀ i : Fin (S.t * S.n),
      raw.getD (22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m) + 2 * i.val + 1) 0 = fD i := by
    intro i
    let s : Fin S.t := ⟨i.val / S.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.n S.t]; exact i.isLt)⟩
    let v : Fin S.n := ⟨i.val % S.n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
    have hdm : s.val * S.n + v.val = i.val := by
      dsimp [s, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val S.n
    have h1 := htab.2.2.2 s v
    rw [hdm] at h1; exact h1
  rw [maxScan_spec fD raw (22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m)) hfD
    (S.t * S.n) 0 0 (by omega) (by simp)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    let s : Fin S.t := ⟨i.val / S.n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm S.n S.t]; exact i.isLt)⟩
    let v : Fin S.n := ⟨i.val % S.n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
    exact (Finset.le_sup (f := fun v' => S.dNum s v') (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun s' => Finset.univ.sup fun v' => S.dNum s' v') (Finset.mem_univ s))
  · refine Finset.sup_le fun s _ => Finset.sup_le fun v _ => ?_
    have hlt : s.val * S.n + v.val < S.t * S.n := by
      calc s.val * S.n + v.val < s.val * S.n + S.n := Nat.add_lt_add_left v.isLt _
        _ = (s.val + 1) * S.n := by ring
        _ ≤ S.t * S.n := Nat.mul_le_mul_right S.n s.isLt
    let idx : Fin (S.t * S.n) := ⟨s.val * S.n + v.val, hlt⟩
    have hfd_eq : fD idx = S.dNum s v := by
      have hdiv : (s.val * S.n + v.val) / S.n = s.val := by
        rw [Nat.mul_comm s.val S.n, Nat.mul_add_div (Nat.pos_of_ne_zero hn0),
          Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hmod : (s.val * S.n + v.val) % S.n = v.val := by
        rw [Nat.mul_comm s.val S.n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      simp [fD, idx, hdiv, hmod]
    rw [← hfd_eq]; exact Finset.le_sup (f := fD) (Finset.mem_univ idx)

theorem sketchPreprocess_spec (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid) :
    SketchPreprocSpec a C_tS d_tS S
      (sketchPreprocess a C_tS d_tS (Formalgo.Code.encode (Value := ℕ) S.sections)) := by
  let raw := Formalgo.Code.encode (Value := ℕ) S.sections
  have hhdr := S.header_getD
  have htab := S.tables_getD
  dsimp only at hhdr htab
  have hxMax : (Countdown.output maxScanRem maxScanDone maxScanStep
      ((S.t * S.m, 0, 0, 21 + 2 * S.n + 3 * S.m), raw)).1.2.2.1 = S.xMaxNum :=
    sketchPreprocess_xMax_eq S
  have hdMax : (Countdown.output maxScanRem maxScanDone maxScanStep
      ((S.t * S.n, 0, 0, 22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m)), raw)).1.2.2.1 = S.dMaxNum :=
    sketchPreprocess_dMax_eq S hV
  have hpiL_get : ∀ v : Fin S.n, ((List.range S.n).map (piColWord raw)).getD v.val 0 = S.piNum v := by
    intro v
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    exact htab.1 v
  have hq := qInvLoop_spec S.n S.D_π (mkSketchParams a S).D_q ((List.range S.n).map (piColWord raw))
    (fun v hv => by rw [hpiL_get ⟨v, hv⟩]; exact hV.piNum_pos ⟨v, hv⟩)
    S.n 0 (List.replicate S.n 0) (by omega) (by simp) (fun _ hu => by omega)
  unfold sketchPreprocess
  dsimp only [raw] at hxMax hdMax hpiL_get hq ⊢
  simp only [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2.1,
    hhdr.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.1,
    hhdr.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hhdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hxMax, hdMax, skNatMax_eq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, rfl, rfl, by simp, hpiL_get, ?_, ?_⟩
  · simp only [mkSketchParams, SketchInstance.R, sq, Nat.mul_assoc]
  · simp only [mkSketchParams, SketchInstance.R, sq, SketchInstance.numSegs, Nat.mul_assoc]
  · simp only [mkSketchParams, SketchInstance.R, sq, SketchInstance.numSegs, Nat.mul_assoc]
  · simp only [mkSketchParams, SketchInstance.R, sq, SketchInstance.numSegs, Nat.mul_assoc]
  · simp only [mkSketchParams, SketchInstance.R, SketchInstance.sddDM, sq, SketchInstance.numSegs,
      Nat.mul_assoc]
  · simp only [mkSketchParams, SketchInstance.R, SketchInstance.sddDM, sq, SketchInstance.numSegs,
      Nat.mul_assoc]
  · exact hq.1
  · intro v
    dsimp only [Countdown.output, qInvRem]
    have hDq : (mkSketchParams a S).D_q = 2000 * S.n * S.D_ζ := rfl
    have hqv := hq.2 v.val v.isLt
    rw [hDq] at hqv
    rw [hqv, hpiL_get v, hDq]

-- Helper: general `Countdown.run` spec for `matMeanLoopReg`.
private theorem matMeanLoop_spec (n k : ℕ) (hk : 0 < k) (piL sPos sNeg : List ℕ) :
    ∀ (rem idx : ℕ) (mPos mNeg : List ℕ),
      idx + rem = n * k → mPos.length = k → mNeg.length = k →
      (∀ j : Fin k,
        mPos.getD j.val 0 =
          ∑ v : Fin n, if v.val * k + j.val < idx then piL.getD v.val 0 * sPos.getD (v.val * k + j.val) 0 else 0) →
      (∀ j : Fin k,
        mNeg.getD j.val 0 =
          ∑ v : Fin n, if v.val * k + j.val < idx then piL.getD v.val 0 * sNeg.getD (v.val * k + j.val) 0 else 0) →
      let fin := Countdown.run matMeanDone matMeanStep rem ((rem, idx, k), (mPos, mNeg), (piL, sPos, sNeg))
      fin.2.1.1.length = k ∧ fin.2.1.2.length = k ∧
      (∀ j : Fin k, fin.2.1.1.getD j.val 0 = ∑ v : Fin n, piL.getD v.val 0 * sPos.getD (v.val * k + j.val) 0) ∧
      (∀ j : Fin k, fin.2.1.2.getD j.val 0 = ∑ v : Fin n, piL.getD v.val 0 * sNeg.getD (v.val * k + j.val) 0) := by
  intro rem
  induction rem with
  | zero =>
    intro idx mPos mNeg hsum hlp hln hmp hmn
    have hidx : idx = n * k := by omega
    subst hidx
    refine ⟨hlp, hln, fun j => ?_, fun j => ?_⟩
    · simp only [Countdown.run]; rw [hmp j]; apply Finset.sum_congr rfl; intro v _
      have hlt : v.val * k + j.val < n * k := by
        calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (v.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
      simp [hlt]
    · simp only [Countdown.run]; rw [hmn j]; apply Finset.sum_congr rfl; intro v _
      have hlt : v.val * k + j.val < n * k := by
        calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (v.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
      simp [hlt]
  | succ rem ih =>
    intro idx mPos mNeg hsum hlp hln hmp hmn
    have hlt : idx < n * k := by omega
    have hvlt : idx / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hjlt : idx % k < k := Nat.mod_lt _ hk
    let v0 : Fin n := ⟨idx / k, hvlt⟩
    let j0 : Fin k := ⟨idx % k, hjlt⟩
    have hdm : v0.val * k + j0.val = idx := by dsimp [v0, j0]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx k
    simp only [Countdown.run, matMeanDone, ↓reduceIte, matMeanStep]
    apply ih (idx + 1) _ _ (by omega) (by simp [hlp]) (by simp [hln])
    · intro j
      by_cases hj : j.val = idx % k
      · rw [List.getD_eq_getElem?_getD, hj, List.getElem?_set_self (by omega), Option.getD_some,
          ← hj, hmp j]
        have hstep : ∀ v : Fin n,
            (if v.val * k + j.val < idx + 1 then piL.getD v.val 0 * sPos.getD (v.val * k + j.val) 0 else 0) =
            (if v.val * k + j.val < idx then piL.getD v.val 0 * sPos.getD (v.val * k + j.val) 0 else 0) +
            (if v = v0 then piL.getD v0.val 0 * sPos.getD idx 0 else 0) := by
          intro v
          by_cases hv : v = v0
          · subst hv
            have heq : v0.val * k + j.val = idx := by rw [hj]; exact hdm
            simp [heq]
          · have hne : v.val * k + j.val ≠ idx := by
              intro h; apply hv; apply Fin.ext
              have : (v.val * k + j.val) / k = idx / k := by rw [h]
              rw [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
              exact this
            have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
            simp [hv, hiff]
        simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj),
          ← List.getD_eq_getElem?_getD, hmp j]
        apply Finset.sum_congr rfl; intro v _
        have hne : v.val * k + j.val ≠ idx := by
          intro h; apply hj
          have : (v.val * k + j.val) % k = idx % k := by rw [h]
          rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this; exact this
        have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
        simp [hiff]
    · intro j
      by_cases hj : j.val = idx % k
      · rw [List.getD_eq_getElem?_getD, hj, List.getElem?_set_self (by omega), Option.getD_some,
          ← hj, hmn j]
        have hstep : ∀ v : Fin n,
            (if v.val * k + j.val < idx + 1 then piL.getD v.val 0 * sNeg.getD (v.val * k + j.val) 0 else 0) =
            (if v.val * k + j.val < idx then piL.getD v.val 0 * sNeg.getD (v.val * k + j.val) 0 else 0) +
            (if v = v0 then piL.getD v0.val 0 * sNeg.getD idx 0 else 0) := by
          intro v
          by_cases hv : v = v0
          · subst hv
            have heq : v0.val * k + j.val = idx := by rw [hj]; exact hdm
            simp [heq]
          · have hne : v.val * k + j.val ≠ idx := by
              intro h; apply hv; apply Fin.ext
              have : (v.val * k + j.val) / k = idx / k := by rw [h]
              rw [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
              exact this
            have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
            simp [hv, hiff]
        simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj),
          ← List.getD_eq_getElem?_getD, hmn j]
        apply Finset.sum_congr rfl; intro v _
        have hne : v.val * k + j.val ≠ idx := by
          intro h; apply hj
          have : (v.val * k + j.val) % k = idx % k := by rw [h]
          rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this; exact this
        have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
        simp [hiff]

-- Helper: `cenNormLoopReg` computes exact `∑_{v, j} piL[v] * |rawP - rawN|²`.
private theorem cenNormLoop_spec (n k D_π : ℕ) (hk : 0 < k)
    (piL sPos sNeg mPos mNeg : List ℕ) :
    ∀ (rem idx acc : ℕ), idx + rem = n * k →
      ((acc : ℝ) = ∑ v : Fin n, ∑ j : Fin k,
        if v.val * k + j.val < idx then
          (piL.getD v.val 0 : ℝ) *
            (((D_π : ℝ) * (sPos.getD (v.val * k + j.val) 0 : ℝ) + (mNeg.getD j.val 0 : ℝ)) -
             ((D_π : ℝ) * (sNeg.getD (v.val * k + j.val) 0 : ℝ) + (mPos.getD j.val 0 : ℝ))) ^ 2
        else (0 : ℝ)) →
      ((Countdown.run cenNormDone cenNormStep rem
          ((rem, idx, k, D_π, acc), (piL, sPos, sNeg, mPos, mNeg))).1.2.2.2.2 : ℝ) =
        ∑ v : Fin n, ∑ j : Fin k,
          (piL.getD v.val 0 : ℝ) *
            (((D_π : ℝ) * (sPos.getD (v.val * k + j.val) 0 : ℝ) + (mNeg.getD j.val 0 : ℝ)) -
             ((D_π : ℝ) * (sNeg.getD (v.val * k + j.val) 0 : ℝ) + (mPos.getD j.val 0 : ℝ))) ^ 2 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc hsum hacc
    have hidx : idx = n * k := by omega
    subst hidx
    rw [Countdown.run, hacc]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro j _
    have hlt : v.val * k + j.val < n * k := by
      calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (v.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
    simp [hlt]
  | succ rem ih =>
    intro idx acc hsum hacc
    have hlt : idx < n * k := by omega
    have hvlt : idx / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hjlt : idx % k < k := Nat.mod_lt _ hk
    let v0 : Fin n := ⟨idx / k, hvlt⟩
    let j0 : Fin k := ⟨idx % k, hjlt⟩
    have hdm : v0.val * k + j0.val = idx := by dsimp [v0, j0]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx k
    simp only [Countdown.run, cenNormDone, ↓reduceIte, cenNormStep]
    apply ih (idx + 1) _ (by omega)
    set rawP := D_π * sPos.getD idx 0 + mNeg.getD (idx % k) 0
    set rawN := D_π * sNeg.getD idx 0 + mPos.getD (idx % k) 0
    have hd_sq : ((if rawN ≤ rawP then rawP - rawN else rawN - rawP : ℕ) : ℝ) *
        ((if rawN ≤ rawP then rawP - rawN else rawN - rawP : ℕ) : ℝ) =
        ((rawP : ℝ) - (rawN : ℝ)) ^ 2 := by
      split_ifs with h
      · rw [Nat.cast_sub h, sq]
      · rw [Nat.cast_sub (by omega), ← sq]; ring
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hacc, hd_sq]
    have hterm_eq : ∀ v : Fin n, ∀ j : Fin k,
        (if v.val * k + j.val < idx + 1 then
          (piL.getD v.val 0 : ℝ) *
            (((D_π : ℝ) * (sPos.getD (v.val * k + j.val) 0 : ℝ) + (mNeg.getD j.val 0 : ℝ)) -
             ((D_π : ℝ) * (sNeg.getD (v.val * k + j.val) 0 : ℝ) + (mPos.getD j.val 0 : ℝ))) ^ 2
        else 0) =
        (if v.val * k + j.val < idx then
          (piL.getD v.val 0 : ℝ) *
            (((D_π : ℝ) * (sPos.getD (v.val * k + j.val) 0 : ℝ) + (mNeg.getD j.val 0 : ℝ)) -
             ((D_π : ℝ) * (sNeg.getD (v.val * k + j.val) 0 : ℝ) + (mPos.getD j.val 0 : ℝ))) ^ 2
        else 0) +
        (if v = v0 ∧ j = j0 then (piL.getD v0.val 0 : ℝ) * ((rawP : ℝ) - (rawN : ℝ)) ^ 2 else 0) := by
      intro v j
      by_cases hvj : v = v0 ∧ j = j0
      · obtain ⟨rfl, rfl⟩ := hvj
        simp only [hdm, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add,
          and_self]
        dsimp only [rawP, rawN, j0]; push_cast; rfl
      · have hne : v.val * k + j.val ≠ idx := by
          intro h; apply hvj
          have h1 : v.val = idx / k := by
            have := congrArg (· / k) h
            rwa [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
          have h2 : j.val = idx % k := by
            have := congrArg (· % k) h
            rwa [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
          exact ⟨Fin.ext h1, Fin.ext h2⟩
        have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
        simp [hvj, hiff]
    simp_rw [hterm_eq, Finset.sum_add_distrib]
    congr 1
    have hsing : ∑ v : Fin n, ∑ j : Fin k,
        (if v = v0 ∧ j = j0 then (piL.getD v0.val 0 : ℝ) * ((rawP : ℝ) - (rawN : ℝ)) ^ 2 else 0) =
        (piL.getD v0.val 0 : ℝ) * ((rawP : ℝ) - (rawN : ℝ)) ^ 2 := by
      rw [Finset.sum_eq_single v0]
      · simp [Finset.sum_ite_eq']
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ v0) h
    rw [hsing]

-- Helper: entrywise `piFrobNorm` bound from uniform entry error `ε`.
theorem piFrobNorm_le_of_entry_le {n k : ℕ} (π : ProbMeasure n)
    (E : Matrix (Fin n) (Fin k) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : ∀ v j, |E v j| ≤ ε) :
    piFrobNorm π E ≤ Real.sqrt (k : ℝ) * ε := by
  have hsq : piFrobSq π E ≤ (k : ℝ) * ε ^ 2 := by
    rw [piFrobSq_eq_sum]
    calc ∑ v : Fin n, π v * ∑ j : Fin k, (E v j) ^ 2
        ≤ ∑ v : Fin n, π v * ∑ _j : Fin k, ε ^ 2 := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (le_of_lt (π.pos v))
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (E v j)]) (hE v j)
      _ = (∑ v : Fin n, π v) * ((k : ℝ) * ε ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      _ = (k : ℝ) * ε ^ 2 := by rw [π.sum_eq_one, one_mul]
  calc piFrobNorm π E = Real.sqrt (piFrobSq π E) := rfl
    _ ≤ Real.sqrt ((k : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (k : ℝ) * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg k) _
    _ = Real.sqrt (k : ℝ) * ε := by rw [Real.sqrt_sq hε]

-- Helper: orthogonal complement `(1 - piProj π)` contracts `piFrobNorm`.
private theorem piFrobNorm_one_sub_piProj_mul_le {n k : ℕ} (π : ProbMeasure n)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    piFrobNorm π (((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Z) ≤ piFrobNorm π Z := by
  have hsq : piFrobSq π (((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Z) ≤ piFrobSq π Z := by
    have hP := piSqrt_mul_piProj π
    have h1 : piSqrt π * (((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Z) =
        ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * (piSqrt π * Z) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hP,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    unfold piFrobSq; rw [h1]
    set W := piSqrt π * Z
    have hsplit : frobSq W = frobSq (projU π * W) + frobSq (((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * W) := by
      rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose]
      have hPs : (projU π)ᵀ = projU π := (projU_isSymm π).eq
      have h1s : ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π)ᵀ = 1 - projU π := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hPs]
      have hP2 : projU π * projU π = projU π := projU_mul_self π
      have h12 : ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * (1 - projU π) = 1 - projU π := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2]; abel
      have hA : (projU π * W * (projU π * W)ᵀ).trace = (projU π * (W * Wᵀ)).trace := by
        rw [Matrix.transpose_mul, hPs, Matrix.trace_mul_comm (projU π * W)]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (projU π) (projU π), hP2]
        rw [Matrix.trace_mul_comm Wᵀ]; simp only [Matrix.mul_assoc]
      have hB : (((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * W *
            (((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * W)ᵀ).trace =
          (((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * (W * Wᵀ)).trace := by
        rw [Matrix.transpose_mul, h1s,
          Matrix.trace_mul_comm (((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) * W)]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - projU π) (1 - projU π), h12]
        rw [Matrix.trace_mul_comm Wᵀ]; simp only [Matrix.mul_assoc]
      rw [hA, hB, ← Matrix.trace_add, ← Matrix.add_mul]
      have : projU π + (1 - projU π) = 1 := by abel
      rw [this, Matrix.one_mul]
    have hnn : 0 ≤ frobSq (projU π * W) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  exact Real.sqrt_le_sqrt hsq

-- Helper: entrywise rational bound from `Nat.div` rounding: `|⌊a / d⌋ - a / d| ≤ 1`.
theorem nat_div_real_err {a d : ℕ} (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) ∧ (a : ℝ) / (d : ℝ) - 1 < ((a / d : ℕ) : ℝ) := by
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · rw [le_div_iff₀ hdr]; exact_mod_cast Nat.div_mul_le_self a d
  · have hlt : (a : ℝ) < (d : ℝ) * (((a / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ a hd
    have hdiv : (a : ℝ) / (d : ℝ) < ((a / d : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hdr).mpr (by linarith)
    linarith

/-- Exact specification of `sketchNormKeepFn`:
Whenever `4 ≤ piFrobNorm π (piProj π * S) * D_Y` and `8 * √k ≤ D_Y`:
- `normNum ≥ 4` and `3/4 * ‖piProj π * S‖_Π ≤ normNum / D_Y ≤ ‖piProj π * S‖_Π`,
- `yCap = 10 * D_π * D_Y + 2` is non-binding at every entry,
- `piFrobNorm π ((normNum / D_Y) • Y_out - piProj π * S) ≤ (√k / D_Y) * ‖piProj π * S‖_Π`,
- `piFrobNorm π ((1 - piProj π) * Y_out) ≤ √k / D_Y`,
- `1/2 ≤ piFrobNorm π Y_out ≤ 2` and `1/2 ≤ piFrobNorm π (piProj π * Y_out) ≤ 2`. -/
theorem sketchNormKeep_spec {n k D_π D_Y yCap : ℕ} (hk : 0 < k) (hDπ : 0 < D_π)
    (hDY : 0 < D_Y) (hCap : 10 * D_π * D_Y ≤ yCap)
    (piL sPos sNeg : List ℕ) (π : ProbMeasure n)
    (hpi : ∀ v : Fin n, π v = (piL.getD v.val 0 : ℝ) / D_π)
    (hpi_pos : ∀ v : Fin n, 1 ≤ piL.getD v.val 0)
    (hsLen : sPos.length = n * k)
    (hsqrtk : 8 * Real.sqrt (k : ℝ) ≤ (D_Y : ℝ)) :
    let S : Matrix (Fin n) (Fin k) ℝ := fun v j =>
      ((sPos.getD (v.val * k + j.val) 0 : ℝ) - (sNeg.getD (v.val * k + j.val) 0 : ℝ)) / D_Y
    let nm := sketchNormKeepFn ((n, k, D_π, D_Y, yCap), (piL, sPos, sNeg))
    let Y_out : Matrix (Fin n) (Fin k) ℝ := fun v j =>
      ((nm.1.2.1.getD (v.val * k + j.val) 0 : ℝ) - (nm.1.2.2.getD (v.val * k + j.val) 0 : ℝ)) / D_Y
    let α : ℝ := (nm.1.1 : ℝ) / D_Y
    nm.2 = piL ∧ nm.1.2.1.length = n * k ∧ nm.1.2.2.length = n * k ∧
    ((4 : ℝ) ≤ piFrobNorm π (piProj π * S) * (D_Y : ℝ) →
      4 ≤ nm.1.1 ∧
      (3 / 4 : ℝ) * piFrobNorm π (piProj π * S) ≤ α ∧
      α ≤ piFrobNorm π (piProj π * S) ∧
      piFrobNorm π (α • Y_out - piProj π * S) ≤ (Real.sqrt (k : ℝ) / D_Y) * piFrobNorm π (piProj π * S) ∧
      piFrobNorm π (((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Y_out) ≤ Real.sqrt (k : ℝ) / D_Y ∧
      (1 / 2 : ℝ) ≤ piFrobNorm π Y_out ∧ piFrobNorm π Y_out ≤ 2 ∧
      (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Y_out) ∧ piFrobNorm π (piProj π * Y_out) ≤ 2) := by
  intro S nm Y_out α
  have hDπr : (0 : ℝ) < D_π := Nat.cast_pos.mpr hDπ
  have hDYr : (0 : ℝ) < D_Y := Nat.cast_pos.mpr hDY
  have hmm := matMeanLoop_spec n k hk piL sPos sNeg (n * k) 0 (List.replicate k 0) (List.replicate k 0)
    (by omega) (by simp) (by simp)
    (fun j => by rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp)
    (fun j => by rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp)
  set mm := Countdown.run matMeanDone matMeanStep (n * k)
    ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (piL, sPos, sNeg))
  set mPos := mm.2.1.1; set mNeg := mm.2.1.2
  have hcen_entry : ∀ (v : Fin n) (j : Fin k),
      (piProj π * S) v j =
        (((D_π : ℝ) * (sPos.getD (v.val * k + j.val) 0 : ℝ) + (mNeg.getD j.val 0 : ℝ)) -
         ((D_π : ℝ) * (sNeg.getD (v.val * k + j.val) 0 : ℝ) + (mPos.getD j.val 0 : ℝ))) /
        ((D_π : ℝ) * (D_Y : ℝ)) := by
    intro v j
    rw [piProj, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, S]
    have hsum : ∑ w : Fin n, π w *
        (((sPos.getD (w.val * k + j.val) 0 : ℝ) - (sNeg.getD (w.val * k + j.val) 0 : ℝ)) / D_Y) =
        ((mPos.getD j.val 0 : ℝ) - (mNeg.getD j.val 0 : ℝ)) / ((D_π : ℝ) * (D_Y : ℝ)) := by
      have hmp : (mPos.getD j.val 0 : ℝ) =
          ∑ w : Fin n, (piL.getD w.val 0 : ℝ) * (sPos.getD (w.val * k + j.val) 0 : ℝ) := by
        exact_mod_cast hmm.2.2.1 j
      have hmn : (mNeg.getD j.val 0 : ℝ) =
          ∑ w : Fin n, (piL.getD w.val 0 : ℝ) * (sNeg.getD (w.val * k + j.val) 0 : ℝ) := by
        exact_mod_cast hmm.2.2.2 j
      rw [hmp, hmn, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro w _
      rw [hpi w]; field_simp [ne_of_gt hDπr, ne_of_gt hDYr]
    rw [hsum]; field_simp [ne_of_gt hDπr, ne_of_gt hDYr]; ring
  have hcn := cenNormLoop_spec n k D_π hk piL sPos sNeg mPos mNeg (n * k) 0 0 (by omega) (by simp)
  set acc := (Countdown.run cenNormDone cenNormStep (n * k)
    ((n * k, 0, k, D_π, 0), (piL, sPos, sNeg, mPos, mNeg))).1.2.2.2.2
  have hacc_eq : (acc : ℝ) = piFrobSq π (piProj π * S) * ((D_π : ℝ) ^ 3 * (D_Y : ℝ) ^ 2) := by
    rw [piFrobSq_eq_sum]
    have h1 : (acc : ℝ) = ∑ v : Fin n, ∑ j : Fin k,
        (piL.getD v.val 0 : ℝ) * (((piProj π * S) v j) * ((D_π : ℝ) * (D_Y : ℝ))) ^ 2 := by
      rw [hcn]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro j _
      rw [hcen_entry v j, div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hDπr) (ne_of_gt hDYr))]
    rw [h1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v _
    rw [hpi v, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    field_simp [ne_of_gt hDπr]
  refine ⟨rfl, by simp [nm, sketchNormKeepFn, hsLen], by simp [nm, sketchNormKeepFn, hsLen], ?_⟩
  intro hbig
  have hS_pos : 0 < piFrobNorm π (piProj π * S) := by nlinarith only [hbig, hDYr]
  have hDπ3 : 0 < D_π * D_π * D_π := Nat.mul_pos (Nat.mul_pos hDπ hDπ) hDπ
  have hdiv_real : ((acc / (D_π * D_π * D_π) : ℕ) : ℝ) ≤ (piFrobNorm π (piProj π * S) * D_Y) ^ 2 ∧
      (piFrobNorm π (piProj π * S) * D_Y) ^ 2 - 1 < ((acc / (D_π * D_π * D_π) : ℕ) : ℝ) := by
    have hq_eq : (acc : ℝ) / ((D_π * D_π * D_π : ℕ) : ℝ) = (piFrobNorm π (piProj π * S) * D_Y) ^ 2 := by
      rw [hacc_eq, mul_pow, piFrobNorm, frobNorm_sq]
      push_cast; field_simp [ne_of_gt hDπr]; rfl
    rw [← hq_eq]
    exact nat_div_real_err hDπ3
  set normNum := nm.1.1
  have hnm_def : normNum = Nat.sqrt (acc / (D_π * D_π * D_π)) := rfl
  have hnsq_le : (normNum : ℝ) ^ 2 ≤ (piFrobNorm π (piProj π * S) * D_Y) ^ 2 := by
    have h1 : (normNum : ℝ) ^ 2 ≤ ((acc / (D_π * D_π * D_π) : ℕ) : ℝ) := by
      rw [hnm_def]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le (acc / (D_π * D_π * D_π)))
    exact h1.trans hdiv_real.1
  have hnsq_gt : (piFrobNorm π (piProj π * S) * D_Y) ^ 2 < ((normNum : ℝ) + 1) ^ 2 := by
    -- Exact integer floor property: `⌊X⌋ < (s + 1)² → X < (s + 1)²`!
    have hlt_nat : acc / (D_π * D_π * D_π) < (normNum + 1) ^ 2 := by
      simpa [sq, hnm_def] using Nat.lt_succ_sqrt (acc / (D_π * D_π * D_π))
    have hle_nat : acc / (D_π * D_π * D_π) + 1 ≤ (normNum + 1) ^ 2 := hlt_nat
    have hle_r : ((acc / (D_π * D_π * D_π) : ℕ) : ℝ) + 1 ≤ ((normNum : ℝ) + 1) ^ 2 := by
      exact_mod_cast hle_nat
    linarith [hdiv_real.2]
  have hnorm_le : (normNum : ℝ) ≤ piFrobNorm π (piProj π * S) * D_Y := by
    have := Real.sqrt_le_sqrt hnsq_le
    rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at this
  have hnorm_gt : piFrobNorm π (piProj π * S) * D_Y - 1 < (normNum : ℝ) := by
    have := Real.sqrt_lt_sqrt (by positivity) hnsq_gt
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
    linarith
  have hnm_ge4 : 4 ≤ normNum := by
    have : (3 : ℝ) < (normNum : ℝ) := by linarith
    have : 3 < normNum := by exact_mod_cast this
    omega
  have hα_le : α ≤ piFrobNorm π (piProj π * S) := by
    dsimp only [α]; rw [div_le_iff₀ hDYr]; exact hnorm_le
  have hα_ge : (3 / 4 : ℝ) * piFrobNorm π (piProj π * S) ≤ α := by
    dsimp only [α]; rw [le_div_iff₀ hDYr]; linarith
  have hα_pos : 0 < α := by nlinarith
  -- Show `yCap` is non-binding at every `(v, j)` and bound entrywise rounding error by `α / D_Y`!
  have hent_err : ∀ (v : Fin n) (j : Fin k),
      |α * Y_out v j - (piProj π * S) v j| ≤ α / (D_Y : ℝ) ∧
      |Y_out v j - (α⁻¹ * (piProj π * S) v j)| ≤ 1 / (D_Y : ℝ) := by
    intro v j
    have hlt : v.val * k + j.val < n * k := by
      calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (v.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
    have hmod : (v.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    set idx := v.val * k + j.val
    set rawP := D_π * sPos.getD idx 0 + mNeg.getD j.val 0
    set rawN := D_π * sNeg.getD idx 0 + mPos.getD j.val 0
    set c := if rawP ≤ rawN then rawP else rawN
    have hval_exact : (piProj π * S) v j =
        (((rawP - c : ℕ) : ℝ) - ((rawN - c : ℕ) : ℝ)) / ((D_π : ℝ) * (D_Y : ℝ)) := by
      rw [hcen_entry v j]
      dsimp only [c, rawP, rawN, idx]
      split_ifs with h
      · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; push_cast; ring
      · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; push_cast; ring
    -- Bound `|(piProj π * S) v j| ≤ ‖piProj π * S‖_Π * √D_π ≤ ‖piProj π * S‖_Π * D_π`.
    have hpi_v_ge : (1 : ℝ) / D_π ≤ π v := by
      rw [hpi v]; exact div_le_div_of_nonneg_right (by exact_mod_cast hpi_pos v) (le_of_lt hDπr)
    have hcent_bound : |(piProj π * S) v j| ≤ piFrobNorm π (piProj π * S) * (D_π : ℝ) := by
      have hsq1 : π v * ((piProj π * S) v j) ^ 2 ≤ piFrobSq π (piProj π * S) := by
        rw [piFrobSq_eq_sum]
        have h1 : ((piProj π * S) v j) ^ 2 ≤ ∑ j' : Fin k, ((piProj π * S) v j') ^ 2 :=
          Finset.single_le_sum (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
        have h2 : π v * ((piProj π * S) v j) ^ 2 ≤ π v * ∑ j' : Fin k, ((piProj π * S) v j') ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (π.pos v))
        exact h2.trans (Finset.single_le_sum (fun w _ =>
          mul_nonneg (le_of_lt (π.pos w)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.mem_univ v))
      have hDπ_ge1 : (1 : ℝ) ≤ D_π := by exact_mod_cast hDπ
      have hsq2 : ((piProj π * S) v j) ^ 2 ≤ (piFrobNorm π (piProj π * S) * (D_π : ℝ)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hsq1 (le_of_lt hDπr)
        have hge1 : ((piProj π * S) v j) ^ 2 ≤ π v * ((piProj π * S) v j) ^ 2 * D_π := by
          have : 1 ≤ π v * D_π := (div_le_iff₀ hDπr).mp hpi_v_ge
          nlinarith [sq_nonneg ((piProj π * S) v j)]
        have hDπsq : (D_π : ℝ) ≤ (D_π : ℝ) ^ 2 := by nlinarith only [hDπ_ge1]
        rw [mul_pow, piFrobNorm, frobNorm_sq]
        have hfnn : 0 ≤ piFrobSq π (piProj π * S) := by
          unfold piFrobSq frobSq
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        change ((piProj π * S) v j) ^ 2 ≤ piFrobSq π (piProj π * S) * (D_π : ℝ) ^ 2
        nlinarith only [hmul, hge1, hDπsq, hfnn]
      have hrt := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
    have hdiv_bound : |((piProj π * S) v j) / α| ≤ 2 * (D_π : ℝ) := by
      rw [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos]
      nlinarith only [hcent_bound, hα_ge, hS_pos, hDπr]
    have hDπnm_pos : 0 < D_π * normNum := Nat.mul_pos hDπ (by omega)
    have hP_lt_cap : ((rawP - c) * D_Y) / (D_π * normNum) ≤ yCap := by
      have hle_r : ((((rawP - c) * D_Y) / (D_π * normNum) : ℕ) : ℝ) ≤ (yCap : ℝ) := by
        have h1 := (nat_div_real_err (a := (rawP - c) * D_Y) hDπnm_pos).1
        have h2 : (((rawP - c) * D_Y : ℕ) : ℝ) / ((D_π * normNum : ℕ) : ℝ) ≤ 2 * (D_π : ℝ) * (D_Y : ℝ) := by
          have hrc : (((rawP - c : ℕ) : ℝ)) / ((D_π : ℝ) * (D_Y : ℝ)) ≤ |(piProj π * S) v j| := by
            rw [hval_exact]; dsimp only [c]; split_ifs with h
            · simp only [Nat.sub_self, Nat.cast_zero, zero_div]; exact abs_nonneg _
            · simp only [Nat.sub_self, Nat.cast_zero, sub_zero]
              exact le_abs_self _
          have hrc2 : ((rawP - c : ℕ) : ℝ) ≤ |(piProj π * S) v j| * ((D_π : ℝ) * (D_Y : ℝ)) :=
            (div_le_iff₀ (by positivity)).mp hrc
          push_cast
          rw [div_le_iff₀ (by positivity)]
          have hdb : |(piProj π * S) v j| ≤ 2 * (D_π : ℝ) * α := by
            rwa [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos] at hdiv_bound
          have hα_eq : α * (D_Y : ℝ) = (normNum : ℝ) := div_mul_cancel₀ _ (ne_of_gt hDYr)
          calc ((rawP - c : ℕ) : ℝ) * (D_Y : ℝ)
              ≤ |(piProj π * S) v j| * ((D_π : ℝ) * (D_Y : ℝ)) * (D_Y : ℝ) :=
                mul_le_mul_of_nonneg_right hrc2 (le_of_lt hDYr)
            _ ≤ (2 * (D_π : ℝ) * α) * ((D_π : ℝ) * (D_Y : ℝ)) * (D_Y : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdb (by positivity)) (le_of_lt hDYr)
            _ = 2 * (D_π : ℝ) * (D_Y : ℝ) * ((D_π : ℝ) * (α * (D_Y : ℝ))) := by ring
            _ = 2 * (D_π : ℝ) * (D_Y : ℝ) * ((D_π : ℝ) * (normNum : ℝ)) := by rw [hα_eq]
        have hCapr : 10 * (D_π : ℝ) * (D_Y : ℝ) ≤ (yCap : ℝ) := by exact_mod_cast hCap
        nlinarith only [h1, h2, hCapr, hDπr, hDYr]
      exact_mod_cast hle_r
    have hN_lt_cap : ((rawN - c) * D_Y) / (D_π * normNum) ≤ yCap := by
      have hle_r : ((((rawN - c) * D_Y) / (D_π * normNum) : ℕ) : ℝ) ≤ (yCap : ℝ) := by
        have h1 := (nat_div_real_err (a := (rawN - c) * D_Y) hDπnm_pos).1
        have h2 : (((rawN - c) * D_Y : ℕ) : ℝ) / ((D_π * normNum : ℕ) : ℝ) ≤ 2 * (D_π : ℝ) * (D_Y : ℝ) := by
          have hrc : (((rawN - c : ℕ) : ℝ)) / ((D_π : ℝ) * (D_Y : ℝ)) ≤ |(piProj π * S) v j| := by
            rw [hval_exact]; dsimp only [c]; split_ifs with h
            · simp only [Nat.sub_self, Nat.cast_zero, zero_sub, neg_div, abs_neg]
              exact le_abs_self _
            · simp only [Nat.sub_self, Nat.cast_zero, zero_div]; exact abs_nonneg _
          have hrc2 : ((rawN - c : ℕ) : ℝ) ≤ |(piProj π * S) v j| * ((D_π : ℝ) * (D_Y : ℝ)) :=
            (div_le_iff₀ (by positivity)).mp hrc
          push_cast
          rw [div_le_iff₀ (by positivity)]
          have hdb : |(piProj π * S) v j| ≤ 2 * (D_π : ℝ) * α := by
            rwa [abs_div, abs_of_pos hα_pos, div_le_iff₀ hα_pos] at hdiv_bound
          have hα_eq : α * (D_Y : ℝ) = (normNum : ℝ) := div_mul_cancel₀ _ (ne_of_gt hDYr)
          calc ((rawN - c : ℕ) : ℝ) * (D_Y : ℝ)
              ≤ |(piProj π * S) v j| * ((D_π : ℝ) * (D_Y : ℝ)) * (D_Y : ℝ) :=
                mul_le_mul_of_nonneg_right hrc2 (le_of_lt hDYr)
            _ ≤ (2 * (D_π : ℝ) * α) * ((D_π : ℝ) * (D_Y : ℝ)) * (D_Y : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdb (by positivity)) (le_of_lt hDYr)
            _ = 2 * (D_π : ℝ) * (D_Y : ℝ) * ((D_π : ℝ) * (α * (D_Y : ℝ))) := by ring
            _ = 2 * (D_π : ℝ) * (D_Y : ℝ) * ((D_π : ℝ) * (normNum : ℝ)) := by rw [hα_eq]
        have hCapr : 10 * (D_π : ℝ) * (D_Y : ℝ) ≤ (yCap : ℝ) := by exact_mod_cast hCap
        nlinarith only [h1, h2, hCapr, hDπr, hDYr]
      exact_mod_cast hle_r
    have hYp : nm.1.2.1.getD idx 0 = ((rawP - c) * D_Y) / (D_π * normNum) := by
      dsimp only [nm, sketchNormKeepFn]
      rw [List.getD_eq_getElem _ _ (by simp [hsLen, hlt]), List.getElem_map, List.getElem_range]
      unfold cenRescalePosWord; dsimp only [Countdown.output, matMeanRem, cenNormRem]
      rw [hmod]
      change (if yCap ≤ ((rawP - c) * D_Y) / (D_π * normNum) then yCap else ((rawP - c) * D_Y) / (D_π * normNum)) = _
      split_ifs <;> omega
    have hYn : nm.1.2.2.getD idx 0 = ((rawN - c) * D_Y) / (D_π * normNum) := by
      dsimp only [nm, sketchNormKeepFn]
      rw [List.getD_eq_getElem _ _ (by simp [hsLen, hlt]), List.getElem_map, List.getElem_range]
      unfold cenRescaleNegWord; dsimp only [Countdown.output, matMeanRem, cenNormRem]
      rw [hmod]
      change (if yCap ≤ ((rawN - c) * D_Y) / (D_π * normNum) then yCap else ((rawN - c) * D_Y) / (D_π * normNum)) = _
      split_ifs <;> omega
    have hY_err : |Y_out v j - α⁻¹ * (piProj π * S) v j| ≤ 1 / (D_Y : ℝ) := by
      have hnm_ne : (nm.1.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hα_inv_eq : α⁻¹ * (piProj π * S) v j =
          ((((rawP - c) * D_Y : ℕ) : ℝ) / ((D_π * normNum : ℕ) : ℝ) -
           (((rawN - c) * D_Y : ℕ) : ℝ) / ((D_π * normNum : ℕ) : ℝ)) / (D_Y : ℝ) := by
        rw [hval_exact]; dsimp only [α, normNum]; push_cast
        field_simp [ne_of_gt hDπr, ne_of_gt hDYr, hnm_ne]
      dsimp only [Y_out]; rw [hYp, hYn, hα_inv_eq, ← sub_div, abs_div, abs_of_pos hDYr]
      apply div_le_div_of_nonneg_right _ (le_of_lt hDYr)
      have hP := nat_div_real_err (a := (rawP - c) * D_Y) hDπnm_pos
      have hN := nat_div_real_err (a := (rawN - c) * D_Y) hDπnm_pos
      by_cases h : rawP ≤ rawN
      · simp only [c, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
          Nat.cast_zero, zero_div, zero_sub] at hP hN ⊢
        rw [abs_le]; constructor <;> linarith only [hN.1, hN.2]
      · simp only [c, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
          Nat.cast_zero, zero_div, sub_zero] at hP hN ⊢
        rw [abs_le]; constructor <;> linarith only [hP.1, hP.2]
    refine ⟨?_, hY_err⟩
    have hmul : α * Y_out v j - (piProj π * S) v j = α * (Y_out v j - α⁻¹ * (piProj π * S) v j) := by
      rw [mul_sub, mul_inv_cancel_left₀ (ne_of_gt hα_pos)]
    rw [hmul, abs_mul, abs_of_pos hα_pos, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hY_err (le_of_lt hα_pos)
  have hY_diff : piFrobNorm π (Y_out - α⁻¹ • (piProj π * S)) ≤ Real.sqrt (k : ℝ) / (D_Y : ℝ) := by
    have h := piFrobNorm_le_of_entry_le π (Y_out - α⁻¹ • (piProj π * S)) (ε := 1 / (D_Y : ℝ))
      (by positivity) (fun v j => by simpa using (hent_err v j).2)
    rwa [mul_one_div] at h
  have hαY_diff : piFrobNorm π (α • Y_out - piProj π * S) ≤
      (Real.sqrt (k : ℝ) / (D_Y : ℝ)) * piFrobNorm π (piProj π * S) := by
    have h1 := piFrobNorm_le_of_entry_le π (α • Y_out - piProj π * S) (ε := α / (D_Y : ℝ))
      (by positivity) (fun v j => by simpa using (hent_err v j).1)
    calc piFrobNorm π (α • Y_out - piProj π * S) ≤ Real.sqrt (k : ℝ) * (α / (D_Y : ℝ)) := h1
      _ = (Real.sqrt (k : ℝ) / (D_Y : ℝ)) * α := by ring
      _ ≤ (Real.sqrt (k : ℝ) / (D_Y : ℝ)) * piFrobNorm π (piProj π * S) :=
          mul_le_mul_of_nonneg_left hα_le (by positivity)
  have h1mP : piFrobNorm π (((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Y_out) ≤
      Real.sqrt (k : ℝ) / (D_Y : ℝ) := by
    have hzero : ((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * (α⁻¹ • (piProj π * S)) = 0 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, piProj_mul_self,
        sub_self, Matrix.zero_mul, smul_zero]
    have heq : ((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Y_out =
        ((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * (Y_out - α⁻¹ • (piProj π * S)) := by
      rw [Matrix.mul_sub, hzero, sub_zero]
    rw [heq]
    exact (piFrobNorm_one_sub_piProj_mul_le π _).trans hY_diff
  have hbase_norm : piFrobNorm π (α⁻¹ • (piProj π * S)) = α⁻¹ * piFrobNorm π (piProj π * S) := by
    unfold piFrobNorm; rw [Matrix.mul_smul, frobNorm_smul, abs_of_pos (inv_pos.mpr hα_pos)]
  have hbase_lo : (1 : ℝ) ≤ α⁻¹ * piFrobNorm π (piProj π * S) := by
    rw [inv_mul_eq_div, one_le_div hα_pos]; exact hα_le
  have hbase_hi : α⁻¹ * piFrobNorm π (piProj π * S) ≤ 4 / 3 := by
    rw [inv_mul_eq_div, div_le_iff₀ hα_pos]; linarith
  have hsk8 : Real.sqrt (k : ℝ) / (D_Y : ℝ) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hDYr (by norm_num)]; linarith
  have hY_tri := abs_frobNorm_sub_le (piSqrt π * Y_out) (piSqrt π * (α⁻¹ • (piProj π * S)))
  have hY_sub_eq : piSqrt π * Y_out - piSqrt π * (α⁻¹ • (piProj π * S)) =
      piSqrt π * (Y_out - α⁻¹ • (piProj π * S)) := (Matrix.mul_sub _ _ _).symm
  rw [hY_sub_eq] at hY_tri
  have hY_lo : (1 / 2 : ℝ) ≤ piFrobNorm π Y_out := by
    have h1 := (abs_le.mp hY_tri).1
    unfold piFrobNorm at hY_diff hbase_norm hbase_lo ⊢
    linarith only [h1, hY_diff, hbase_norm, hbase_lo, hsk8]
  have hY_hi : piFrobNorm π Y_out ≤ 2 := by
    have h2 := (abs_le.mp hY_tri).2
    unfold piFrobNorm at hY_diff hbase_norm hbase_hi ⊢
    linarith only [h2, hY_diff, hbase_norm, hbase_hi, hsk8]
  have hPY_hi : piFrobNorm π (piProj π * Y_out) ≤ 2 :=
    (piFrobNorm_piProj_mul_le π Y_out).trans hY_hi
  have hPY_lo : (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Y_out) := by
    have hsplit : Y_out = piProj π * Y_out + ((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Y_out := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    have htri : piFrobNorm π Y_out ≤ piFrobNorm π (piProj π * Y_out) +
        piFrobNorm π (((1 : Matrix (Fin n) (Fin n) ℝ) - piProj π) * Y_out) := by
      unfold piFrobNorm; conv_lhs => rw [hsplit]; rw [Matrix.mul_add]
      exact frobNorm_add_le _ _
    have h1 := (abs_le.mp hY_tri).1
    unfold piFrobNorm at hY_diff hbase_norm hbase_lo htri h1mP ⊢
    linarith only [h1, hY_diff, hbase_norm, hbase_lo, htri, h1mP, hsk8]
  exact ⟨hnm_ge4, hα_ge, hα_le, hαY_diff, h1mP, hY_lo, hY_hi, hPY_lo, hPY_hi⟩

-- Helper: `initMeanLoopReg` exact spec.
private theorem initMeanLoop_spec (n k : ℕ) (hk : 0 < k) (piL qL tape : List ℕ) :
    ∀ (rem idx : ℕ) (mPos mNeg : List ℕ),
      idx + rem = n * k → mPos.length = k → mNeg.length = k →
      (∀ j : Fin k, mPos.getD j.val 0 =
        ∑ v : Fin n, if v.val * k + j.val < idx ∧ tape.getD (j.val * n + v.val) 0 = 1
          then piL.getD v.val 0 * qL.getD v.val 0 else 0) →
      (∀ j : Fin k, mNeg.getD j.val 0 =
        ∑ v : Fin n, if v.val * k + j.val < idx ∧ tape.getD (j.val * n + v.val) 0 ≠ 1
          then piL.getD v.val 0 * qL.getD v.val 0 else 0) →
      let fin := Countdown.run initMeanDone initMeanStep rem ((rem, idx, n, k), (mPos, mNeg), (piL, qL, tape))
      (∀ j : Fin k, fin.2.1.1.getD j.val 0 =
        ∑ v : Fin n, if tape.getD (j.val * n + v.val) 0 = 1
          then piL.getD v.val 0 * qL.getD v.val 0 else 0) ∧
      (∀ j : Fin k, fin.2.1.2.getD j.val 0 =
        ∑ v : Fin n, if tape.getD (j.val * n + v.val) 0 ≠ 1
          then piL.getD v.val 0 * qL.getD v.val 0 else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro idx mPos mNeg hsum _ _ hmp hmn
    have hidx : idx = n * k := by omega
    subst hidx
    constructor <;> intro j
    · simp only [Countdown.run]; rw [hmp j]; apply Finset.sum_congr rfl; intro v _
      have hlt : v.val * k + j.val < n * k := by
        calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (v.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
      simp [hlt]
    · simp only [Countdown.run]; rw [hmn j]; apply Finset.sum_congr rfl; intro v _
      have hlt : v.val * k + j.val < n * k := by
        calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
          _ = (v.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
      simp [hlt]
  | succ rem ih =>
    intro idx mPos mNeg hsum hlp hln hmp hmn
    have hlt : idx < n * k := by omega
    have hvlt : idx / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    have hjlt : idx % k < k := Nat.mod_lt _ hk
    let v0 : Fin n := ⟨idx / k, hvlt⟩
    let j0 : Fin k := ⟨idx % k, hjlt⟩
    have hdm : v0.val * k + j0.val = idx := by dsimp [v0, j0]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx k
    simp only [Countdown.run, initMeanDone, ↓reduceIte, initMeanStep]
    split_ifs with hbit
    · apply ih (idx + 1) _ _ (by omega) (by simp [hlp]) hln
      · intro j
        by_cases hj : j.val = idx % k
        · rw [List.getD_eq_getElem?_getD, hj, List.getElem?_set_self (by omega), Option.getD_some,
            ← hj, hmp j]
          have hstep : ∀ v : Fin n,
              (if v.val * k + j.val < idx + 1 ∧ tape.getD (j.val * n + v.val) 0 = 1
                then piL.getD v.val 0 * qL.getD v.val 0 else 0) =
              (if v.val * k + j.val < idx ∧ tape.getD (j.val * n + v.val) 0 = 1
                then piL.getD v.val 0 * qL.getD v.val 0 else 0) +
              (if v = v0 then piL.getD v0.val 0 * qL.getD v0.val 0 else 0) := by
            intro v
            by_cases hv : v = v0
            · subst hv
              have heq : v0.val * k + j.val = idx := by rw [hj]; exact hdm
              have hbe : tape.getD (j.val * n + v0.val) 0 = 1 := by rw [hj]; exact hbit
              simp only [heq, hbe, lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false,
                false_and, and_self, ↓reduceIte, zero_add]
            · have hne : v.val * k + j.val ≠ idx := by
                intro h; apply hv; apply Fin.ext
                have := congrArg (· / k) h
                rwa [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
              have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
              simp [hv, hiff]
          simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD, hmp j]
          apply Finset.sum_congr rfl; intro v _
          have hne : v.val * k + j.val ≠ idx := by
            intro h; apply hj
            have := congrArg (· % k) h
            rwa [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
          have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
          simp [hiff]
      · intro j; rw [hmn j]; apply Finset.sum_congr rfl; intro v _
        by_cases hvi : v.val * k + j.val = idx
        · have hj : j.val = idx % k := by
            have := congrArg (· % k) hvi
            rwa [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
          have hv : v.val = idx / k := by
            have := congrArg (· / k) hvi
            rwa [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
          have hbe : tape.getD (j.val * n + v.val) 0 = 1 := by rw [hj, hv]; exact hbit
          simp only [hvi, hbe, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        · have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
          simp [hiff]
    · apply ih (idx + 1) _ _ (by omega) hlp (by simp [hln])
      · intro j; rw [hmp j]; apply Finset.sum_congr rfl; intro v _
        by_cases hvi : v.val * k + j.val = idx
        · have hj : j.val = idx % k := by
            have := congrArg (· % k) hvi
            rwa [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
          have hv : v.val = idx / k := by
            have := congrArg (· / k) hvi
            rwa [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
          have hbe : tape.getD (j.val * n + v.val) 0 ≠ 1 := by rw [hj, hv]; exact hbit
          simp only [hvi, hbe, and_false, ↓reduceIte]
        · have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
          simp [hiff]
      · intro j
        by_cases hj : j.val = idx % k
        · rw [List.getD_eq_getElem?_getD, hj, List.getElem?_set_self (by omega), Option.getD_some,
            ← hj, hmn j]
          have hstep : ∀ v : Fin n,
              (if v.val * k + j.val < idx + 1 ∧ tape.getD (j.val * n + v.val) 0 ≠ 1
                then piL.getD v.val 0 * qL.getD v.val 0 else 0) =
              (if v.val * k + j.val < idx ∧ tape.getD (j.val * n + v.val) 0 ≠ 1
                then piL.getD v.val 0 * qL.getD v.val 0 else 0) +
              (if v = v0 then piL.getD v0.val 0 * qL.getD v0.val 0 else 0) := by
            intro v
            by_cases hv : v = v0
            · subst hv
              have heq : v0.val * k + j.val = idx := by rw [hj]; exact hdm
              have hbe : tape.getD (j.val * n + v0.val) 0 ≠ 1 := by rw [hj]; exact hbit
              simp only [heq, lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false,
                false_and, ↓reduceIte, zero_add, true_and]
              exact if_pos hbe
            · have hne : v.val * k + j.val ≠ idx := by
                intro h; apply hv; apply Fin.ext
                have := congrArg (· / k) h
                rwa [Nat.mul_comm v.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero] at this
              have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
              simp [hv, hiff]
          simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj), ← List.getD_eq_getElem?_getD, hmn j]
          apply Finset.sum_congr rfl; intro v _
          have hne : v.val * k + j.val ≠ idx := by
            intro h; apply hj
            have := congrArg (· % k) h
            rwa [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at this
          have hiff : v.val * k + j.val < idx + 1 ↔ v.val * k + j.val < idx := by omega
          simp [hiff]

/-- Exact specification of `sketchPackFn`: when `fl = 0`, outputs `(1, D_π * D_Y, [(k, 0)], outPairs)`
whose decoded matrix is **EXACTLY** `piProj π * Y` (zero rounding error!). -/
theorem sketchPack_spec {n k D_π D_Y : ℕ} (hk : 0 < k) (hDπ : 0 < D_π) (hDY : 0 < D_Y)
    (s : SegState) (π : ProbMeasure n)
    (hfl : s.1.2.2 = 0)
    (hn : s.2.2.1.1.1.1.1 = n) (hDπ_eq : s.2.2.1.1.1.2.1 = D_π)
    (hk_eq : s.2.2.1.1.2.1.1.1 = k) (hDY_eq : s.2.2.1.1.2.1.2.1 = D_Y)
    (hpi : ∀ v : Fin n, π v = (s.2.2.1.2.2.1.getD v.val 0 : ℝ) / D_π) :
    let y := sketchPackFn s
    let Y_in : Matrix (Fin n) (Fin k) ℝ := fun v j =>
      ((s.2.1.1.getD (v.val * k + j.val) 0 : ℝ) - (s.2.1.2.getD (v.val * k + j.val) 0 : ℝ)) / D_Y
    y.1 = 1 ∧ y.2.1 = D_π * D_Y ∧ (y.2.2.1.getD 0 (0, 0)).1 = k ∧
    y.2.2.2.length = n * k ∧
    (∀ (v : Fin n) (j : Fin k),
      readNumber y.2.1 (y.2.2.2.getD (v.val * k + j.val) (0, 0)) = (piProj π * Y_in) v j) := by
  intro y Y_in
  have hDπr : (0 : ℝ) < D_π := Nat.cast_pos.mpr hDπ
  have hDYr : (0 : ℝ) < D_Y := Nat.cast_pos.mpr hDY
  have hmm := matMeanLoop_spec n k hk s.2.2.1.2.2.1 s.2.1.1 s.2.1.2
    (n * k) 0 (List.replicate k 0) (List.replicate k 0) (by omega) (by simp) (by simp)
    (fun j => by rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp)
    (fun j => by rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp)
  dsimp only [y, sketchPackFn]
  rw [if_pos hfl, hn, hDπ_eq, hk_eq, hDY_eq]
  refine ⟨rfl, rfl, rfl, by simp [zipPairs], ?_⟩
  intro v j
  dsimp only
  have hlt : v.val * k + j.val < n * k := by
    calc v.val * k + j.val < v.val * k + k := Nat.add_lt_add_left j.isLt _
      _ = (v.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k v.isLt
  have hmod : (v.val * k + j.val) % k = j.val := by
    rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  set mm := Countdown.run matMeanDone matMeanStep (n * k)
    ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (s.2.2.1.2.2.1, s.2.1.1, s.2.1.2))
  set pIn : PackIn := ((n * k, k, D_π, 0), (s.2.1.1, s.2.1.2, mm.2.1.1, mm.2.1.2))
  set idx := v.val * k + j.val
  set rawP := D_π * s.2.1.1.getD idx 0 + mm.2.1.2.getD j.val 0
  set rawN := D_π * s.2.1.2.getD idx 0 + mm.2.1.1.getD j.val 0
  set c := if rawP ≤ rawN then rawP else rawN
  have hget : (zipPairs ((List.range (n * k)).map (packPosWord pIn),
      (List.range (n * k)).map (packNegWord pIn))).getD idx (0, 0) = (rawP - c, rawN - c) := by
    rw [List.getD_eq_getElem _ _ (by simp [zipPairs, hlt])]
    simp only [zipPairs, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getD_eq_getElem _ _ (by simp [hlt])]
    simp only [List.getElem_map, List.getElem_range]
    unfold packPosWord packNegWord
    dsimp only [pIn]
    rw [hmod]
  change readNumber (D_π * D_Y) ((zipPairs ((List.range (n * k)).map (packPosWord pIn),
      (List.range (n * k)).map (packNegWord pIn))).getD idx (0, 0)) = _
  rw [hget]
  unfold readNumber
  have hdiff : (((rawP - c : ℕ) : ℝ) - ((rawN - c : ℕ) : ℝ)) = (rawP : ℝ) - (rawN : ℝ) := by
    dsimp only [c]; split_ifs with h
    · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; ring
    · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; ring
  rw [hdiff]
  rw [piProj, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Y_in]
  have hmp : (mm.2.1.1.getD j.val 0 : ℝ) =
      ∑ w : Fin n, (s.2.2.1.2.2.1.getD w.val 0 : ℝ) * (s.2.1.1.getD (w.val * k + j.val) 0 : ℝ) := by
    exact_mod_cast hmm.2.2.1 j
  have hmn : (mm.2.1.2.getD j.val 0 : ℝ) =
      ∑ w : Fin n, (s.2.2.1.2.2.1.getD w.val 0 : ℝ) * (s.2.1.2.getD (w.val * k + j.val) 0 : ℝ) := by
    exact_mod_cast hmm.2.2.2 j
  have hsum : ∑ w : Fin n, π w *
      (((s.2.1.1.getD (w.val * k + j.val) 0 : ℝ) - (s.2.1.2.getD (w.val * k + j.val) 0 : ℝ)) / D_Y) =
      ((mm.2.1.1.getD j.val 0 : ℝ) - (mm.2.1.2.getD j.val 0 : ℝ)) / ((D_π : ℝ) * (D_Y : ℝ)) := by
    rw [hmp, hmn, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro w _
    rw [hpi w]; field_simp [ne_of_gt hDπr, ne_of_gt hDYr]
  rw [hsum]
  dsimp only [rawP, rawN, idx]; push_cast
  field_simp [ne_of_gt hDπr, ne_of_gt hDYr]; ring

private theorem sketchInitY_raw_err (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (bs : List Bool) (hbs : (mkSketchParams a S).k_JL * S.n ≤ bs.length) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let xs := bs.map fun b => if b then 1 else 0
    let G : Fin P.k_JL → Fin S.n → Bool := fun j v => bs.getD (j.val * S.n + v.val) false
    let q : Fin S.n → ℝ := fun v => (approxInvSqrtPiNum S.D_π (S.piNum v) P.D_q : ℝ) / P.D_q
    let Y_exact0 : Matrix (Fin S.n) (Fin P.k_JL) ℝ := piProj π * (Matrix.diagonal q * radMatrix G)
    let im := Countdown.run initMeanDone initMeanStep (S.n * P.k_JL)
      ((S.n * P.k_JL, 0, S.n, P.k_JL), (List.replicate P.k_JL 0, List.replicate P.k_JL 0),
       (prep.2.2.1, prep.2.2.2, xs))
    let tIn : InitTabIn := ((S.n, P.k_JL, S.D_π, P.D_q, P.D_Y, P.yCap),
      (prep.2.2.2, im.2.1.1, im.2.1.2, xs))
    let rPos := (List.range (S.n * P.k_JL)).map (initTabPosWord tIn)
    let rNeg := (List.range (S.n * P.k_JL)).map (initTabNegWord tIn)
    let Y_raw : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((rPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (rNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    ∀ (v : Fin S.n) (j : Fin P.k_JL), |Y_raw v j - Y_exact0 v j| ≤ 1 / (P.D_Y : ℝ) := by
  intro P π xs G q Y_exact0 im tIn rPos rNeg Y_raw v j
  have hn2 : 2 ≤ S.n := hV.n_ge2
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have h1 : 1 ≤ S.D_ζ ^ 2 := by nlinarith only [hDζ_ge4]
    have h2 : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith only [h1, h2]
  have hDq_pos : 0 < P.D_q := by dsimp [P, mkSketchParams]; nlinarith only [hn2, hDζ_ge4]
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by omega)) (by omega)
  have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
  have hDY_pos : 0 < P.D_Y := by
    have : 0 < 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hk_pos) hDseg_pos
    omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  have hDπr : (0 : ℝ) < S.D_π := Nat.cast_pos.mpr hDπ_pos
  have hDqr : (0 : ℝ) < P.D_q := Nat.cast_pos.mpr hDq_pos
  have hbit_eq : ∀ (j' : Fin P.k_JL) (v' : Fin S.n),
      xs.getD (j'.val * S.n + v'.val) 0 = if G j' v' then 1 else 0 := by
    intro j' v'
    have hlt : j'.val * S.n + v'.val < bs.length := by
      have h1 : j'.val * S.n + v'.val < P.k_JL * S.n := by
        calc j'.val * S.n + v'.val < j'.val * S.n + S.n := Nat.add_lt_add_left v'.isLt _
          _ = (j'.val + 1) * S.n := by ring
          _ ≤ P.k_JL * S.n := Nat.mul_le_mul_right S.n j'.isLt
      have hbs' : P.k_JL * S.n ≤ bs.length := hbs
      omega
    dsimp only [xs, G]
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
    simp only [List.getD_eq_getElem _ _ hlt]
  have him := initMeanLoop_spec S.n P.k_JL hk_pos prep.2.2.1 prep.2.2.2 xs (S.n * P.k_JL) 0
    (List.replicate P.k_JL 0) (List.replicate P.k_JL 0) (by omega) (by simp) (by simp)
    (fun j' => by rw [List.getD_eq_getElem _ _ (by simp [j'.isLt])]; simp)
    (fun j' => by rw [List.getD_eq_getElem _ _ (by simp [j'.isLt])]; simp)
  have hlt : v.val * P.k_JL + j.val < S.n * P.k_JL := by
    calc v.val * P.k_JL + j.val < v.val * P.k_JL + P.k_JL := Nat.add_lt_add_left j.isLt _
      _ = (v.val + 1) * P.k_JL := by ring
      _ ≤ S.n * P.k_JL := Nat.mul_le_mul_right P.k_JL v.isLt
  have hdiv : (v.val * P.k_JL + j.val) / P.k_JL = v.val := by
    rw [Nat.mul_comm v.val P.k_JL, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (v.val * P.k_JL + j.val) % P.k_JL = j.val := by
    rw [Nat.mul_comm v.val P.k_JL, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hrP_eq : rPos.getD (v.val * P.k_JL + j.val) 0 =
      initTabPosWord tIn (v.val * P.k_JL + j.val) := by
    dsimp only [rPos]; rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  have hrN_eq : rNeg.getD (v.val * P.k_JL + j.val) 0 =
      initTabNegWord tIn (v.val * P.k_JL + j.val) := by
    dsimp only [rNeg]; rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
  set qv := prep.2.2.2.getD v.val 0
  set mp := im.2.1.1.getD j.val 0
  set mn := im.2.1.2.getD j.val 0
  set bit := xs.getD (j.val * S.n + v.val) 0
  set rawP := (if bit = 1 then qv * S.D_π else 0) + mn
  set rawN := (if bit = 1 then 0 else qv * S.D_π) + mp
  set c := if rawP ≤ rawN then rawP else rawN
  have hYex_eq : Y_exact0 v j =
      ((((rawP - c) * P.D_Y : ℕ) : ℝ) / ((S.D_π * P.D_q : ℕ) : ℝ) -
       (((rawN - c) * P.D_Y : ℕ) : ℝ) / ((S.D_π * P.D_q : ℕ) : ℝ)) / (P.D_Y : ℝ) := by
    have hdiff : (((rawP - c : ℕ) : ℝ) - ((rawN - c : ℕ) : ℝ)) = (rawP : ℝ) - (rawN : ℝ) := by
      dsimp only [c]; split_ifs with h
      · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub h]; ring
      · rw [Nat.sub_self, Nat.cast_zero, Nat.cast_sub (by omega)]; ring
    have hRHS : ((((rawP - c) * P.D_Y : ℕ) : ℝ) / ((S.D_π * P.D_q : ℕ) : ℝ) -
        (((rawN - c) * P.D_Y : ℕ) : ℝ) / ((S.D_π * P.D_q : ℕ) : ℝ)) / (P.D_Y : ℝ) =
        ((rawP : ℝ) - (rawN : ℝ)) / ((S.D_π : ℝ) * (P.D_q : ℝ)) := by
      push_cast; rw [← sub_div, ← sub_mul, hdiff]
      field_simp [ne_of_gt hDπr, ne_of_gt hDqr, ne_of_gt hDYr]
    rw [hRHS]
    have hYex_exp : Y_exact0 v j =
        q v * radSign (G j v) - ∑ w : Fin S.n, π w * (q w * radSign (G j w)) := by
      dsimp only [Y_exact0]
      rw [piProj, Matrix.sub_mul, Matrix.one_mul]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, radMatrix]
      congr 1
      · rw [Finset.sum_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (fun h => absurd (Finset.mem_univ v) h)]
        simp
      · apply Finset.sum_congr rfl; intro w _
        rw [Finset.sum_eq_single w (fun u _ hu => by simp [Ne.symm hu]) (fun h => absurd (Finset.mem_univ w) h)]
        simp
    rw [hYex_exp]
    have hmp_mn : ((mp : ℝ) - (mn : ℝ)) / ((S.D_π : ℝ) * (P.D_q : ℝ)) =
        ∑ w : Fin S.n, π w * (q w * radSign (G j w)) := by
      have hmp_r : (mp : ℝ) = ∑ w : Fin S.n,
          if xs.getD (j.val * S.n + w.val) 0 = 1 then
            (prep.2.2.1.getD w.val 0 : ℝ) * (prep.2.2.2.getD w.val 0 : ℝ)
          else 0 := by
        have := him.1 j; dsimp only [mp]; rw [this]; push_cast
        apply Finset.sum_congr rfl; intro w _; split_ifs <;> simp
      have hmn_r : (mn : ℝ) = ∑ w : Fin S.n,
          if xs.getD (j.val * S.n + w.val) 0 ≠ 1 then
            (prep.2.2.1.getD w.val 0 : ℝ) * (prep.2.2.2.getD w.val 0 : ℝ)
          else 0 := by
        have := him.2 j; dsimp only [mn]; rw [this]; push_cast
        apply Finset.sum_congr rfl; intro w _; split_ifs <;> simp
      rw [hmp_r, hmn_r, ← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro w _
      have hq_w : prep.2.2.2.getD w.val 0 = approxInvSqrtPiNum S.D_π (S.piNum w) P.D_q :=
        hprep.qL_get w
      simp only [hbit_eq j w, hprep.piL_get w, hq_w]
      change _ = ((S.piNum w : ℝ) / S.D_π) *
        (((approxInvSqrtPiNum S.D_π (S.piNum w) P.D_q : ℝ) / P.D_q) * radSign (G j w))
      cases G j w <;> simp [radSign] <;> field_simp [ne_of_gt hDπr, ne_of_gt hDqr]
    rw [← hmp_mn]
    have hqv_eq : q v * radSign (G j v) =
        (((if bit = 1 then qv * S.D_π else 0 : ℕ) : ℝ) -
         ((if bit = 1 then 0 else qv * S.D_π : ℕ) : ℝ)) / ((S.D_π : ℝ) * (P.D_q : ℝ)) := by
      dsimp only [q, qv, bit]
      have hq_v : prep.2.2.2.getD v.val 0 = approxInvSqrtPiNum S.D_π (S.piNum v) P.D_q :=
        hprep.qL_get v
      simp only [hbit_eq j v, hq_v]
      cases G j v <;> simp [radSign] <;> field_simp [ne_of_gt hDπr, ne_of_gt hDqr]
    rw [hqv_eq]
    dsimp only [rawP, rawN]; push_cast
    field_simp [ne_of_gt hDπr, ne_of_gt hDqr]; ring
  have hDπDq_pos : 0 < S.D_π * P.D_q := Nat.mul_pos hDπ_pos hDq_pos
  have hP_err := nat_div_real_err (a := (rawP - c) * P.D_Y) hDπDq_pos
  have hN_err := nat_div_real_err (a := (rawN - c) * P.D_Y) hDπDq_pos
  dsimp only [Y_raw]
  rw [hrP_eq, hrN_eq, hYex_eq, ← sub_div, abs_div, abs_of_pos hDYr]
  apply div_le_div_of_nonneg_right _ (le_of_lt hDYr)
  unfold initTabPosWord initTabNegWord
  dsimp only [tIn]
  rw [hdiv, hmod]
  change |((((rawP - c) * P.D_Y) / (S.D_π * P.D_q) : ℕ) : ℝ) -
      ((((rawN - c) * P.D_Y) / (S.D_π * P.D_q) : ℕ) : ℝ) -
      ((((rawP - c) * P.D_Y : ℕ) : ℝ) / ((S.D_π * P.D_q : ℕ) : ℝ) -
       (((rawN - c) * P.D_Y : ℕ) : ℝ) / ((S.D_π * P.D_q : ℕ) : ℝ))| ≤ 1
  by_cases h : rawP ≤ rawN
  · simp only [c, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
      Nat.cast_zero, zero_div, zero_sub] at hP_err hN_err ⊢
    rw [abs_le]; constructor <;> linarith only [hN_err.1, hN_err.2]
  · simp only [c, h, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.zero_div,
      Nat.cast_zero, zero_div, sub_zero] at hP_err hN_err ⊢
    rw [abs_le]; constructor <;> linarith only [hP_err.1, hP_err.2]

private theorem piFrobNorm_tri_sub {n k : ℕ} (π : ProbMeasure n)
    (A B C : Matrix (Fin n) (Fin k) ℝ) :
    piFrobNorm π (A - C) ≤ piFrobNorm π (A - B) + piFrobNorm π (B - C) := by
  unfold piFrobNorm
  have h : piSqrt π * (A - C) = piSqrt π * (A - B) + piSqrt π * (B - C) := by
    rw [← Matrix.mul_add]; congr 1; abel
  rw [h]
  exact frobNorm_add_le _ _

/-- Exact specification of `sketchInitYFn` on a tape `xs = bs.map (fun b => if b then 1 else 0)`. -/
theorem sketchInitY_spec (a C_tS d_tS : ℕ) (S : SketchInstance) (hV : S.Valid)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS S prep)
    (bs : List Bool) (hbs : (mkSketchParams a S).k_JL * S.n ≤ bs.length) :
    let P := mkSketchParams a S
    let π := S.probMeasure hV
    let xs := bs.map fun b => if b then 1 else 0
    let G : Fin P.k_JL → Fin S.n → Bool := fun j v => bs.getD (j.val * S.n + v.val) false
    let q : Fin S.n → ℝ := fun v => (approxInvSqrtPiNum S.D_π (S.piNum v) P.D_q : ℝ) / P.D_q
    let Y_exact0 : Matrix (Fin S.n) (Fin P.k_JL) ℝ := piProj π * (Matrix.diagonal q * radMatrix G)
    let init := sketchInitYFn (prep, xs)
    let Y0 : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
      ((init.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (init.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
    init.2 = (prep, xs) ∧
    init.1.2.1.length = S.n * P.k_JL ∧ init.1.2.2.length = S.n * P.k_JL ∧
    (∀ w ∈ init.1.2.1, w ≤ P.yCap) ∧ (∀ w ∈ init.1.2.2, w ≤ P.yCap) ∧
    ((1 / 8 : ℝ) ≤ piFrobNorm π Y_exact0 →
      init.1.1 = 0 ∧
      ∃ α0 : ℝ, 0 < α0 ∧
        piFrobNorm π (α0 • Y0 - Y_exact0) ≤ (16 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 ∧
        piFrobNorm π (((1 : Matrix (Fin S.n) (Fin S.n) ℝ) - piProj π) * Y0) ≤ Real.sqrt (P.k_JL : ℝ) / P.D_Y ∧
        (1 / 2 : ℝ) ≤ piFrobNorm π Y0 ∧ piFrobNorm π Y0 ≤ 2 ∧
        (1 / 2 : ℝ) ≤ piFrobNorm π (piProj π * Y0) ∧ piFrobNorm π (piProj π * Y0) ≤ 2) := by
  intro P π xs G q Y_exact0 init Y0
  have hn2 : 2 ≤ S.n := hV.n_ge2
  have hDπ_pos : 0 < S.D_π := hV.D_π_pos
  have hDζ_ge4 : 4 ≤ S.D_ζ := hV.D_ζ_ge4
  have hb_pos : 0 < P.b := by dsimp [P, mkSketchParams, SketchInstance.numSegs]; omega
  have hk_pos : 0 < P.k_JL := by
    dsimp [P, mkSketchParams]
    have h1 : 1 ≤ S.D_ζ ^ 2 := by nlinarith only [hDζ_ge4]
    have h2 : 4 ≤ Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 := by omega
    nlinarith only [h1, h2]
  have hDseg_pos : 0 < P.D_seg_inv := by
    dsimp [P, mkSketchParams]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb_pos) (by omega)) (by omega)
  have hDY_ge : 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv ≤ P.D_Y := le_max_left _ _
  have hDY_pos : 0 < P.D_Y := by
    have : 0 < 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hk_pos) hDseg_pos
    omega
  have hDYr : (0 : ℝ) < P.D_Y := Nat.cast_pos.mpr hDY_pos
  have h64_nat : 64 * P.k_JL ≤ P.D_Y := by
    have h1 : 1 ≤ P.d_Tay + 1 := Nat.succ_pos _
    have h2 : 1 ≤ P.D_seg_inv := hDseg_pos
    calc 64 * P.k_JL = 64 * 1 * P.k_JL * 1 := by ring
      _ ≤ 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv :=
          Nat.mul_le_mul (Nat.mul_le_mul_right P.k_JL (Nat.mul_le_mul_left 64 h1)) h2
      _ ≤ P.D_Y := hDY_ge
  have h64sqrt : 64 * Real.sqrt (P.k_JL : ℝ) ≤ (P.D_Y : ℝ) := by
    have hsq : Real.sqrt (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) := by
      have hk1 : (1 : ℝ) ≤ P.k_JL := by exact_mod_cast hk_pos
      have : (P.k_JL : ℝ) ≤ (P.k_JL : ℝ) ^ 2 := by nlinarith only [hk1]
      simpa [Real.sqrt_sq (Nat.cast_nonneg P.k_JL)] using Real.sqrt_le_sqrt this
    have h64 : 64 * (P.k_JL : ℝ) ≤ (P.D_Y : ℝ) := by exact_mod_cast h64_nat
    linarith only [hsq, h64]
  have hsqrtk : 8 * Real.sqrt (P.k_JL : ℝ) ≤ (P.D_Y : ℝ) := by
    have hnn : 0 ≤ Real.sqrt (P.k_JL : ℝ) := Real.sqrt_nonneg _
    linarith only [h64sqrt, hnn]
  set im := Countdown.run initMeanDone initMeanStep (S.n * P.k_JL)
    ((S.n * P.k_JL, 0, S.n, P.k_JL), (List.replicate P.k_JL 0, List.replicate P.k_JL 0),
     (prep.2.2.1, prep.2.2.2, xs))
  set tIn : InitTabIn := ((S.n, P.k_JL, S.D_π, P.D_q, P.D_Y, P.yCap),
    (prep.2.2.2, im.2.1.1, im.2.1.2, xs))
  set rPos := (List.range (S.n * P.k_JL)).map (initTabPosWord tIn)
  set rNeg := (List.range (S.n * P.k_JL)).map (initTabNegWord tIn)
  set nm := sketchNormKeepFn ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap), (prep.2.2.1, rPos, rNeg))
  have hinit_eq : init = ((if nm.1.1 = 0 then 1 else 0, nm.1.2), (prep, xs)) := by
    dsimp only [init, sketchInitYFn]
    rw [hprep.n_eq, hprep.Dπ_eq, hprep.k_eq, hprep.Dq_eq, hprep.DY_eq, hprep.yCap_eq]
    rfl
  have hcap_all : (∀ w ∈ nm.1.2.1, w ≤ P.yCap) ∧ (∀ w ∈ nm.1.2.2, w ≤ P.yCap) := by
    constructor <;> intro w hw
    · dsimp only [nm, sketchNormKeepFn] at hw
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨idx, _, rfl⟩ := hw; unfold cenRescalePosWord; dsimp only; split_ifs <;> omega
    · dsimp only [nm, sketchNormKeepFn] at hw
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨idx, _, rfl⟩ := hw; unfold cenRescaleNegWord; dsimp only; split_ifs <;> omega
  have hnm_spec := sketchNormKeep_spec (yCap := P.yCap) hk_pos hDπ_pos hDY_pos
    (by dsimp [P, mkSketchParams]; omega)
    prep.2.2.1 rPos rNeg π
    (fun v => by rw [hprep.piL_get v]; rfl)
    (fun v => by rw [hprep.piL_get v]; exact hV.piNum_pos v)
    (by simp [rPos]) hsqrtk
  dsimp only at hnm_spec
  refine ⟨by rw [hinit_eq], by rw [hinit_eq]; exact hnm_spec.2.1, by rw [hinit_eq]; exact hnm_spec.2.2.1,
    by rw [hinit_eq]; exact hcap_all.1, by rw [hinit_eq]; exact hcap_all.2, ?_⟩
  intro hYex_lo
  set Y_raw : Matrix (Fin S.n) (Fin P.k_JL) ℝ := fun v j =>
    ((rPos.getD (v.val * P.k_JL + j.val) 0 : ℝ) - (rNeg.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y
  have hraw_err : ∀ (v : Fin S.n) (j : Fin P.k_JL), |Y_raw v j - Y_exact0 v j| ≤ 1 / (P.D_Y : ℝ) :=
    sketchInitY_raw_err a C_tS d_tS S hV prep hprep bs hbs
  have hraw_frob : piFrobNorm π (Y_raw - Y_exact0) ≤ Real.sqrt (P.k_JL : ℝ) / (P.D_Y : ℝ) := by
    have h := piFrobNorm_le_of_entry_le π (Y_raw - Y_exact0) (by positivity) hraw_err
    rwa [mul_one_div] at h
  have hPraw_diff : piFrobNorm π (piProj π * Y_raw - Y_exact0) ≤ Real.sqrt (P.k_JL : ℝ) / (P.D_Y : ℝ) := by
    have hP0 : piProj π * Y_exact0 = Y_exact0 := by
      simp only [Y_exact0, ← Matrix.mul_assoc, piProj_mul_self]
    calc piFrobNorm π (piProj π * Y_raw - Y_exact0)
        = piFrobNorm π (piProj π * (Y_raw - Y_exact0)) := by rw [Matrix.mul_sub, hP0]
      _ ≤ piFrobNorm π (Y_raw - Y_exact0) := piFrobNorm_piProj_mul_le π _
      _ ≤ _ := hraw_frob
  have hsk16 : Real.sqrt (P.k_JL : ℝ) / (P.D_Y : ℝ) ≤ 1 / 64 := by
    rw [div_le_div_iff₀ hDYr (by norm_num)]; linarith only [h64sqrt]
  have hPraw_tri := abs_frobNorm_sub_le (piSqrt π * (piProj π * Y_raw)) (piSqrt π * Y_exact0)
  have hsub_eq : piSqrt π * (piProj π * Y_raw) - piSqrt π * Y_exact0 =
      piSqrt π * (piProj π * Y_raw - Y_exact0) := (Matrix.mul_sub _ _ _).symm
  rw [hsub_eq] at hPraw_tri
  have hPraw_lo : (1 / 16 : ℝ) ≤ piFrobNorm π (piProj π * Y_raw) := by
    have h1 := (abs_le.mp hPraw_tri).1
    unfold piFrobNorm at hPraw_diff hYex_lo ⊢
    linarith only [h1, hPraw_diff, hYex_lo, hsk16]
  have hPraw_hi : piFrobNorm π (piProj π * Y_raw) ≤ 2 * piFrobNorm π Y_exact0 := by
    have h2 := (abs_le.mp hPraw_tri).2
    unfold piFrobNorm at hPraw_diff hYex_lo ⊢
    linarith only [h2, hPraw_diff, hYex_lo, hsk16]
  have hbig : (4 : ℝ) ≤ piFrobNorm π (piProj π * Y_raw) * (P.D_Y : ℝ) := by
    have h64 : (64 : ℝ) ≤ P.D_Y := by
      have : 64 ≤ P.D_Y := by
        calc 64 = 64 * 1 := (Nat.mul_one 64).symm
          _ ≤ 64 * P.k_JL := Nat.mul_le_mul_left 64 hk_pos
          _ ≤ P.D_Y := h64_nat
      exact_mod_cast this
    nlinarith only [hPraw_lo, h64]
  have hgood := hnm_spec.2.2.2 hbig
  have hnm_ge4 : 4 ≤ nm.1.1 := hgood.1
  have hfl0 : init.1.1 = 0 := by
    rw [hinit_eq]; dsimp only; rw [if_neg (by omega)]
  have hY0_eq : Y0 = fun v j =>
      ((nm.1.2.1.getD (v.val * P.k_JL + j.val) 0 : ℝ) -
       (nm.1.2.2.getD (v.val * P.k_JL + j.val) 0 : ℝ)) / P.D_Y := by
    ext v j; dsimp only [Y0]; rw [hinit_eq]
  have hα0_pos : (0 : ℝ) < (nm.1.1 : ℝ) / P.D_Y := by
    have h4 : (4 : ℝ) ≤ (nm.1.1 : ℝ) := by exact_mod_cast hnm_ge4
    exact div_pos (by linarith only [h4]) hDYr
  refine ⟨hfl0, (nm.1.1 : ℝ) / P.D_Y, hα0_pos,
    ?_, by rw [hY0_eq]; exact hgood.2.2.2.2.1,
    by rw [hY0_eq]; exact hgood.2.2.2.2.2.1, by rw [hY0_eq]; exact hgood.2.2.2.2.2.2.1,
    by rw [hY0_eq]; exact hgood.2.2.2.2.2.2.2.1, by rw [hY0_eq]; exact hgood.2.2.2.2.2.2.2.2⟩
  have htri : piFrobNorm π (((nm.1.1 : ℝ) / P.D_Y) • Y0 - Y_exact0) ≤
      piFrobNorm π (((nm.1.1 : ℝ) / P.D_Y) • Y0 - piProj π * Y_raw) +
      piFrobNorm π (piProj π * Y_raw - Y_exact0) :=
    piFrobNorm_tri_sub π (((nm.1.1 : ℝ) / P.D_Y) • Y0) (piProj π * Y_raw) Y_exact0
  have hpart1 : (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π (piProj π * Y_raw) ≤
      (2 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 := by
    calc (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π (piProj π * Y_raw)
        ≤ (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * (2 * piFrobNorm π Y_exact0) :=
          mul_le_mul_of_nonneg_left hPraw_hi (by positivity)
      _ = (2 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 := by ring
  have hpart2 : Real.sqrt (P.k_JL : ℝ) / P.D_Y ≤
      (8 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 := by
    have h8 : (1 : ℝ) ≤ 8 * piFrobNorm π Y_exact0 := by linarith only [hYex_lo]
    calc Real.sqrt (P.k_JL : ℝ) / P.D_Y
        = (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * (8 * piFrobNorm π Y_exact0) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (8 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 := by ring
  have hgd4 : piFrobNorm π (((nm.1.1 : ℝ) / P.D_Y) • Y0 - piProj π * Y_raw) ≤
      (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π (piProj π * Y_raw) := by
    rw [hY0_eq]; exact hgood.2.2.2.1
  have hnn : 0 ≤ (Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 :=
    mul_nonneg (by positivity) (frobNorm_nonneg _)
  have h16 : (2 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 +
      (8 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 +
      6 * ((Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0) =
      (16 * Real.sqrt (P.k_JL : ℝ) / P.D_Y) * piFrobNorm π Y_exact0 := by ring
  linarith only [htri, hgd4, hPraw_diff, hpart1, hpart2, hnn, h16]


theorem sketchInitY_tape_prefix (prep : SketchPreproc) {M : ℕ} {xs1 xs2 : List ℕ}
    (hle : prep.1.2.1.1.1 * prep.1.1.1.1 ≤ M) (htk : xs1.take M = xs2.take M) :
    (sketchInitYFn (prep, xs1)).1 = (sketchInitYFn (prep, xs2)).1 := by
  have hbit : ∀ idx < prep.1.2.1.1.1 * prep.1.1.1.1, xs1.getD idx 0 = xs2.getD idx 0 := by
    intro idx hidx
    have hlt : idx < M := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      ← List.getElem?_take_of_lt hlt (l := xs1), ← List.getElem?_take_of_lt hlt (l := xs2), htk]
  have him_eq : ∀ (rem idx : ℕ) (mp mn : List ℕ), idx + rem = prep.1.1.1.1 * prep.1.2.1.1.1 →
      (Countdown.run initMeanDone initMeanStep rem
        ((rem, idx, prep.1.1.1.1, prep.1.2.1.1.1), (mp, mn), (prep.2.2.1, prep.2.2.2, xs1))).2.1 =
      (Countdown.run initMeanDone initMeanStep rem
        ((rem, idx, prep.1.1.1.1, prep.1.2.1.1.1), (mp, mn), (prep.2.2.1, prep.2.2.2, xs2))).2.1 := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _; rfl
    | succ rem ih =>
      intro idx mp mn hsum
      simp only [Countdown.run, initMeanDone, ↓reduceIte, initMeanStep]
      have hk_pos : 0 < prep.1.2.1.1.1 := by
        by_contra h0; have : prep.1.2.1.1.1 = 0 := by omega
        rw [this, Nat.mul_zero] at hsum; omega
      have hvlt : idx / prep.1.2.1.1.1 < prep.1.1.1.1 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hjlt : idx % prep.1.2.1.1.1 < prep.1.2.1.1.1 := Nat.mod_lt _ hk_pos
      have hblt : (idx % prep.1.2.1.1.1) * prep.1.1.1.1 + idx / prep.1.2.1.1.1 <
          prep.1.2.1.1.1 * prep.1.1.1.1 := by
        calc _ < (idx % prep.1.2.1.1.1) * prep.1.1.1.1 + prep.1.1.1.1 := Nat.add_lt_add_left hvlt _
          _ = (idx % prep.1.2.1.1.1 + 1) * prep.1.1.1.1 := by ring
          _ ≤ prep.1.2.1.1.1 * prep.1.1.1.1 := Nat.mul_le_mul_right _ hjlt
      rw [hbit _ hblt]
      split_ifs <;> exact ih (idx + 1) _ _ (by omega)
  set im1 := Countdown.run initMeanDone initMeanStep (prep.1.1.1.1 * prep.1.2.1.1.1)
    ((prep.1.1.1.1 * prep.1.2.1.1.1, 0, prep.1.1.1.1, prep.1.2.1.1.1),
     (List.replicate prep.1.2.1.1.1 0, List.replicate prep.1.2.1.1.1 0),
     (prep.2.2.1, prep.2.2.2, xs1))
  set im2 := Countdown.run initMeanDone initMeanStep (prep.1.1.1.1 * prep.1.2.1.1.1)
    ((prep.1.1.1.1 * prep.1.2.1.1.1, 0, prep.1.1.1.1, prep.1.2.1.1.1),
     (List.replicate prep.1.2.1.1.1 0, List.replicate prep.1.2.1.1.1 0),
     (prep.2.2.1, prep.2.2.2, xs2))
  have him0 : im1.2.1 = im2.2.1 := him_eq (prep.1.1.1.1 * prep.1.2.1.1.1) 0
    (List.replicate prep.1.2.1.1.1 0) (List.replicate prep.1.2.1.1.1 0) (by omega)
  have htabP : (List.range (prep.1.1.1.1 * prep.1.2.1.1.1)).map
      (initTabPosWord ((prep.1.1.1.1, prep.1.2.1.1.1, prep.1.1.2.1, prep.1.2.1.1.2.2,
        prep.1.2.1.2.1, prep.1.2.1.2.2.1), (prep.2.2.2, im1.2.1.1, im1.2.1.2, xs1))) =
      (List.range (prep.1.1.1.1 * prep.1.2.1.1.1)).map
      (initTabPosWord ((prep.1.1.1.1, prep.1.2.1.1.1, prep.1.1.2.1, prep.1.2.1.1.2.2,
        prep.1.2.1.2.1, prep.1.2.1.2.2.1), (prep.2.2.2, im2.2.1.1, im2.2.1.2, xs2))) := by
    apply List.map_congr_left; intro idx hi
    simp only [List.mem_range] at hi
    have hk_pos : 0 < prep.1.2.1.1.1 := by
      by_contra h0; have : prep.1.2.1.1.1 = 0 := by omega
      rw [this, Nat.mul_zero] at hi; omega
    have hvlt : idx / prep.1.2.1.1.1 < prep.1.1.1.1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have hjlt : idx % prep.1.2.1.1.1 < prep.1.2.1.1.1 := Nat.mod_lt _ hk_pos
    have hblt : (idx % prep.1.2.1.1.1) * prep.1.1.1.1 + idx / prep.1.2.1.1.1 <
        prep.1.2.1.1.1 * prep.1.1.1.1 := by
      calc _ < (idx % prep.1.2.1.1.1) * prep.1.1.1.1 + prep.1.1.1.1 := Nat.add_lt_add_left hvlt _
        _ = (idx % prep.1.2.1.1.1 + 1) * prep.1.1.1.1 := by ring
        _ ≤ prep.1.2.1.1.1 * prep.1.1.1.1 := Nat.mul_le_mul_right _ hjlt
    unfold initTabPosWord; dsimp only
    rw [congrArg Prod.fst him0, congrArg Prod.snd him0, hbit _ hblt]
  have htabN : (List.range (prep.1.1.1.1 * prep.1.2.1.1.1)).map
      (initTabNegWord ((prep.1.1.1.1, prep.1.2.1.1.1, prep.1.1.2.1, prep.1.2.1.1.2.2,
        prep.1.2.1.2.1, prep.1.2.1.2.2.1), (prep.2.2.2, im1.2.1.1, im1.2.1.2, xs1))) =
      (List.range (prep.1.1.1.1 * prep.1.2.1.1.1)).map
      (initTabNegWord ((prep.1.1.1.1, prep.1.2.1.1.1, prep.1.1.2.1, prep.1.2.1.1.2.2,
        prep.1.2.1.2.1, prep.1.2.1.2.2.1), (prep.2.2.2, im2.2.1.1, im2.2.1.2, xs2))) := by
    apply List.map_congr_left; intro idx hi
    simp only [List.mem_range] at hi
    have hk_pos : 0 < prep.1.2.1.1.1 := by
      by_contra h0; have : prep.1.2.1.1.1 = 0 := by omega
      rw [this, Nat.mul_zero] at hi; omega
    have hvlt : idx / prep.1.2.1.1.1 < prep.1.1.1.1 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    have hjlt : idx % prep.1.2.1.1.1 < prep.1.2.1.1.1 := Nat.mod_lt _ hk_pos
    have hblt : (idx % prep.1.2.1.1.1) * prep.1.1.1.1 + idx / prep.1.2.1.1.1 <
        prep.1.2.1.1.1 * prep.1.1.1.1 := by
      calc _ < (idx % prep.1.2.1.1.1) * prep.1.1.1.1 + prep.1.1.1.1 := Nat.add_lt_add_left hvlt _
        _ = (idx % prep.1.2.1.1.1 + 1) * prep.1.1.1.1 := by ring
        _ ≤ prep.1.2.1.1.1 * prep.1.1.1.1 := Nat.mul_le_mul_right _ hjlt
    unfold initTabNegWord; dsimp only
    rw [congrArg Prod.fst him0, congrArg Prod.snd him0, hbit _ hblt]
  unfold sketchInitYFn; dsimp only [Countdown.output, initMeanRem]
  rw [htabP, htabN]



theorem list_mem_set_le {l : List ℕ} {i v B : ℕ}
    (hl : ∀ w ∈ l, w ≤ B) (hv : v ≤ B) : ∀ w ∈ l.set i v, w ≤ B := by
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
  rw [List.getElem_set]
  split_ifs
  · exact hv
  · exact hl _ (List.getElem_mem (by simpa using hj))

private theorem matMeanLoopReg_cost (s : MatMeanState) :
    matMeanLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' matMeanDone matMeanStep s.1.1 s

private theorem cenNormLoopReg_cost (s : CenNormState) :
    cenNormLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' cenNormDone cenNormStep s.1.1 s

private theorem cenRescalePosTabReg_cost (x : CenRescaleIn) :
    cenRescalePosTabReg.plan.cost x = 6 * x.2.1.length + 4 :=
  ownedTabulate_action_cost cenRescaleLen cenRescalePosWord cenRescalePosKeepReg.plan (fun _ => rfl) x

private theorem cenRescaleNegTabReg_cost (x : CenRescaleIn) :
    cenRescaleNegTabReg.plan.cost x = 6 * x.2.1.length + 4 :=
  ownedTabulate_action_cost cenRescaleLen cenRescaleNegWord cenRescaleNegKeepReg.plan (fun _ => rfl) x

private theorem maxScanLoopReg_cost (s : MaxScanState) :
    maxScanLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' maxScanDone maxScanStep s.1.1 s

private theorem initMeanLoopReg_cost (s : InitMeanState) :
    initMeanLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one' initMeanDone initMeanStep s.1.1 s

private theorem initTabPosReg_cost (x : InitTabIn) :
    initTabPosReg.plan.cost x = 6 * (x.1.1 * x.1.2.1) + 4 :=
  ownedTabulate_action_cost initTabLen initTabPosWord initTabPosKeepReg.plan (fun _ => rfl) x

private theorem initTabNegReg_cost (x : InitTabIn) :
    initTabNegReg.plan.cost x = 6 * (x.1.1 * x.1.2.1) + 4 :=
  ownedTabulate_action_cost initTabLen initTabNegWord initTabNegKeepReg.plan (fun _ => rfl) x

private theorem packPosTabReg_cost (x : PackIn) :
    packPosTabReg.plan.cost x = 6 * x.1.1 + 4 :=
  ownedTabulate_action_cost packLen packPosWord packPosKeepReg.plan (fun _ => rfl) x

private theorem packNegTabReg_cost (x : PackIn) :
    packNegTabReg.plan.cost x = 6 * x.1.1 + 4 :=
  ownedTabulate_action_cost packLen packNegWord packNegKeepReg.plan (fun _ => rfl) x

-- Cost bounds for all compiled helper regions.
theorem sketchNormKeepRegion_cost (x : NormIn) (M_val : ℕ)
    (hCap : ∀ w ∈ x.2.2.1, w ≤ M_val) (hCapN : ∀ w ∈ x.2.2.2, w ≤ M_val)
    (hpiB : ∀ w ∈ x.2.1, w ≤ x.1.2.2.1) (hLen : x.2.2.1.length = x.1.1 * x.1.2.1) :
    let n := x.1.1; let k := x.1.2.1; let D_π := x.1.2.2.1
    sketchNormKeepRegion.plan.cost x ≤
      20 * (n * k) + 12 * k + 12 * Nat.clog 2 ((n * k) * D_π * ((n * k + 1) * D_π * M_val) ^ 2 + 2) + 80 := by
  intro n k D_π
  have hz := zeroNatListRegion_cost k
  have hm_ub : ∀ (rem idx : ℕ) (mPos mNeg : List ℕ) (B : ℕ),
      (∀ w ∈ mPos, w ≤ B) → (∀ w ∈ mNeg, w ≤ B) →
      let fin := Countdown.run matMeanDone matMeanStep rem ((rem, idx, k), (mPos, mNeg), x.2)
      (∀ w ∈ fin.2.1.1, w ≤ B + rem * (D_π * M_val)) ∧
      (∀ w ∈ fin.2.1.2, w ≤ B + rem * (D_π * M_val)) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h1 h2; simp [Countdown.run]; exact ⟨h1, h2⟩
    | succ rem ih =>
      intro idx mPos mNeg B h1 h2
      simp only [Countdown.run, matMeanDone, ↓reduceIte, matMeanStep]
      have hpi_le : x.2.1.getD (idx / k) 0 ≤ D_π := by
        by_cases h : idx / k < x.2.1.length
        · rw [List.getD_eq_getElem _ _ h]; exact hpiB _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hsp_le : x.2.2.1.getD idx 0 ≤ M_val := by
        by_cases h : idx < x.2.2.1.length
        · rw [List.getD_eq_getElem _ _ h]; exact hCap _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hsn_le : x.2.2.2.getD idx 0 ≤ M_val := by
        by_cases h : idx < x.2.2.2.length
        · rw [List.getD_eq_getElem _ _ h]; exact hCapN _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hmp_le : mPos.getD (idx % k) 0 ≤ B := by
        by_cases h : idx % k < mPos.length
        · rw [List.getD_eq_getElem _ _ h]; exact h1 _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hmn_le : mNeg.getD (idx % k) 0 ≤ B := by
        by_cases h : idx % k < mNeg.length
        · rw [List.getD_eq_getElem _ _ h]; exact h2 _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have htp : x.2.1.getD (idx / k) 0 * x.2.2.1.getD idx 0 ≤ D_π * M_val := Nat.mul_le_mul hpi_le hsp_le
      have htn : x.2.1.getD (idx / k) 0 * x.2.2.2.getD idx 0 ≤ D_π * M_val := Nat.mul_le_mul hpi_le hsn_le
      have hsetP : ∀ w ∈ mPos.set (idx % k) (mPos.getD (idx % k) 0 + x.2.1.getD (idx / k) 0 * x.2.2.1.getD idx 0),
          w ≤ B + D_π * M_val :=
        list_mem_set_le (fun w hm => (h1 w hm).trans (Nat.le_add_right _ _)) (by omega)
      have hsetN : ∀ w ∈ mNeg.set (idx % k) (mNeg.getD (idx % k) 0 + x.2.1.getD (idx / k) 0 * x.2.2.2.getD idx 0),
          w ≤ B + D_π * M_val :=
        list_mem_set_le (fun w hm => (h2 w hm).trans (Nat.le_add_right _ _)) (by omega)
      have hih := ih (idx + 1) _ _ (B + D_π * M_val) hsetP hsetN
      have hring : B + D_π * M_val + rem * (D_π * M_val) = B + (rem + 1) * (D_π * M_val) := by ring
      rw [hring] at hih; exact hih
  have hmm_ub := hm_ub (n * k) 0 (List.replicate k 0) (List.replicate k 0) 0
    (fun w hw => by simp [List.mem_replicate] at hw; omega)
    (fun w hw => by simp [List.mem_replicate] at hw; omega)
  simp only [Nat.zero_add] at hmm_ub
  have hacc_bound : ∀ (rem idx acc : ℕ) (mPos mNeg : List ℕ),
      (∀ w ∈ mPos, w ≤ (n * k) * (D_π * M_val)) → (∀ w ∈ mNeg, w ≤ (n * k) * (D_π * M_val)) →
      (Countdown.run cenNormDone cenNormStep rem
        ((rem, idx, k, D_π, acc), (x.2.1, x.2.2.1, x.2.2.2, mPos, mNeg))).1.2.2.2.2 ≤
        acc + rem * D_π * ((n * k + 1) * D_π * M_val) ^ 2 := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _; simp [Countdown.run]
    | succ rem ih =>
      intro idx acc mPos mNeg hmp hmn
      simp only [Countdown.run, cenNormDone, ↓reduceIte, cenNormStep, Nat.add_sub_cancel]
      set rawP := D_π * x.2.2.1.getD idx 0 + mNeg.getD (idx % k) 0
      set rawN := D_π * x.2.2.2.getD idx 0 + mPos.getD (idx % k) 0
      set d := if rawN ≤ rawP then rawP - rawN else rawN - rawP
      have h1 := ih (idx + 1) (acc + x.2.1.getD (idx / k) 0 * (d * d)) mPos mNeg hmp hmn
      have hpi_le : x.2.1.getD (idx / k) 0 ≤ D_π := by
        by_cases h : idx / k < x.2.1.length
        · rw [List.getD_eq_getElem _ _ h]; exact hpiB _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hsp_le : x.2.2.1.getD idx 0 ≤ M_val := by
        by_cases h : idx < x.2.2.1.length
        · rw [List.getD_eq_getElem _ _ h]; exact hCap _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hsn_le : x.2.2.2.getD idx 0 ≤ M_val := by
        by_cases h : idx < x.2.2.2.length
        · rw [List.getD_eq_getElem _ _ h]; exact hCapN _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hmp_le : mPos.getD (idx % k) 0 ≤ (n * k) * (D_π * M_val) := by
        by_cases h : idx % k < mPos.length
        · rw [List.getD_eq_getElem _ _ h]; exact hmp _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hmn_le : mNeg.getD (idx % k) 0 ≤ (n * k) * (D_π * M_val) := by
        by_cases h : idx % k < mNeg.length
        · rw [List.getD_eq_getElem _ _ h]; exact hmn _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hsum_eq : D_π * M_val + (n * k) * (D_π * M_val) = (n * k + 1) * D_π * M_val := by ring
      have hd_le : d ≤ (n * k + 1) * D_π * M_val := by
        have hP : rawP ≤ (n * k + 1) * D_π * M_val := by
          have := Nat.add_le_add (Nat.mul_le_mul_left D_π hsp_le) hmn_le; omega
        have hN : rawN ≤ (n * k + 1) * D_π * M_val := by
          have := Nat.add_le_add (Nat.mul_le_mul_left D_π hsn_le) hmp_le; omega
        dsimp only [d]; split_ifs <;> omega
      have hterm : x.2.1.getD (idx / k) 0 * (d * d) ≤ D_π * ((n * k + 1) * D_π * M_val) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hpi_le (Nat.mul_le_mul hd_le hd_le)
      have hadd : (rem + 1) * D_π * ((n * k + 1) * D_π * M_val) ^ 2 =
          D_π * ((n * k + 1) * D_π * M_val) ^ 2 + rem * D_π * ((n * k + 1) * D_π * M_val) ^ 2 := by ring
      omega
  set mm := Countdown.run matMeanDone matMeanStep (n * k)
    ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), x.2)
  have hacc_le : (Countdown.run cenNormDone cenNormStep (n * k)
      ((n * k, 0, k, D_π, 0), (x.2.1, x.2.2.1, x.2.2.2, mm.2.1.1, mm.2.1.2))).1.2.2.2.2 / (D_π * D_π * D_π) ≤
      (n * k) * D_π * ((n * k + 1) * D_π * M_val) ^ 2 := by
    have h1 := Nat.div_le_self (Countdown.run cenNormDone cenNormStep (n * k)
      ((n * k, 0, k, D_π, 0), (x.2.1, x.2.2.1, x.2.2.2, mm.2.1.1, mm.2.1.2))).1.2.2.2.2 (D_π * D_π * D_π)
    have h2 := hacc_bound (n * k) 0 0 mm.2.1.1 mm.2.1.2 hmm_ub.1 hmm_ub.2
    omega
  have hsq_c := natSqrtRegion_cost_clog ((Countdown.run cenNormDone cenNormStep (n * k)
      ((n * k, 0, k, D_π, 0), (x.2.1, x.2.2.1, x.2.2.2, mm.2.1.1, mm.2.1.2))).1.2.2.2.2 / (D_π * D_π * D_π))
  have hcl_le : Nat.clog 2 ((Countdown.run cenNormDone cenNormStep (n * k)
      ((n * k, 0, k, D_π, 0), (x.2.1, x.2.2.1, x.2.2.2, mm.2.1.1, mm.2.1.2))).1.2.2.2.2 / (D_π * D_π * D_π) + 1) ≤
      Nat.clog 2 ((n * k) * D_π * ((n * k + 1) * D_π * M_val) ^ 2 + 2) :=
    Nat.clog_mono_right 2 (by omega)
  dsimp only [sketchNormKeepRegion, skNormStage1Reg, skNormStage2Reg,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, Countdown.output, matMeanRem, cenNormRem]
  have hmp := matMeanStep_preserves_env (n * k)
    ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), x.2)
  have hcp := cenNormStep_preserves_env (n * k)
    ((n * k, 0, k, D_π, 0), (x.2.1, x.2.2.1, x.2.2.2, mm.2.1.1, mm.2.1.2))
  have hm := matMeanLoopReg_cost ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), x.2)
  have hc := cenNormLoopReg_cost ((n * k, 0, k, D_π, 0),
    (x.2.1, x.2.2.1, x.2.2.2, mm.2.1.1, mm.2.1.2))
  dsimp only [n, k, D_π, mm] at hmp hcp hm hc hsq_c hcl_le hz ⊢
  rw [hmp, hcp]
  rw [cenRescalePosTabReg_cost, cenRescaleNegTabReg_cost]
  dsimp only at hm hc ⊢
  rw [hLen]
  omega

theorem nat_clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

/-- Logarithmic transfer lemma: `y ≤ C * (R + 2)^d` with `R ≥ 2` implies `clog 2 y + 1 ≤ (C + 2 * d + 3) * (clog 2 R + 1)`. -/
private theorem sk_clog_le_mul_of_poly {y R C d : ℕ} (hR : 2 ≤ R)
    (hy : y ≤ C * (R + 2) ^ d) :
    Nat.clog 2 y + 1 ≤ (C + 2 * d + 3) * (Nat.clog 2 R + 1) := by
  have h1 : R + 2 ≤ 2 * R := by omega
  have hR_le : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have h2R : 2 * R ≤ 2 ^ (Nat.clog 2 R + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_left 2 hR_le
  have hC_le : C ≤ 2 ^ C := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpow : (R + 2) ^ d ≤ 2 ^ (d * (Nat.clog 2 R + 1)) := by
    calc (R + 2) ^ d ≤ (2 * R) ^ d := Nat.pow_le_pow_left h1 d
      _ ≤ (2 ^ (Nat.clog 2 R + 1)) ^ d := Nat.pow_le_pow_left h2R d
      _ = 2 ^ (d * (Nat.clog 2 R + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hy2 : y ≤ 2 ^ (C + d * (Nat.clog 2 R + 1)) := by
    calc y ≤ C * (R + 2) ^ d := hy
      _ ≤ 2 ^ C * 2 ^ (d * (Nat.clog 2 R + 1)) := Nat.mul_le_mul hC_le hpow
      _ = 2 ^ (C + d * (Nat.clog 2 R + 1)) := (pow_add 2 _ _).symm
  have hcl : Nat.clog 2 y ≤ C + d * (Nat.clog 2 R + 1) :=
    (Nat.clog_mono_right 2 hy2).trans (by rw [Nat.clog_pow _ _ (by decide)])
  have hlog1 : 1 ≤ Nat.clog 2 R + 1 := by omega
  nlinarith

-- Polynomial bounds on all `SketchParams` and `R_sdd_max` in terms of `S.R` and `logScale x`.
theorem sketchParams_poly_bounds (a C_tS d_tS : ℕ) (x : SketchInput) :
    let S := x.1
    let P := mkSketchParams a S
    let L := logScale x
    let sddIt := 2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2
    let R_sdd_max := sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap sddIt
    P.b ≤ S.R ^ 2 + 1 ∧
    P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L ∧
    P.d_Tay ≤ 30 * L ∧
    P.D_seg_inv ≤ 2000 * S.R ^ 4 ∧
    P.N_sdd ≤ (3000 * (a + 12)) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) * L ^ 2 ∧
    P.D_Y ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 8 ∧
    P.yCap ≤ (5000000000 * (a + 12)) * (S.R + 2) ^ 9 ∧
    sddIt ≤ (4000000000 * (a + 12) + 500) * L ∧
    R_sdd_max ≤ (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 ∧
    Nat.clog 2 R_sdd_max + 1 ≤ (12000000000 * (a + 12) + 2100) * L := by
  intro S P L sddIt R_sdd_max
  have hV : S.Valid := x.2
  have hR2 : 2 ≤ S.R := hV.R_ge_two
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hR_parts : S.n ≤ S.R ∧ S.m ≤ S.R ∧ S.t ≤ S.R ∧ S.D_π ≤ S.R ∧ S.D_ζ ≤ S.R ∧
      S.ηNum ≤ S.R ∧ S.ηDen ≤ S.R ∧ S.σNum ≤ S.R ∧ S.σDen ≤ S.R ∧
      S.ε₀Num ≤ S.R ∧ S.ε₀Den ≤ S.R ∧ S.κNum ≤ S.R ∧ S.κDen ≤ S.R ∧
      S.D_x ≤ S.R ∧ S.D_d ≤ S.R ∧ S.xMaxNum ≤ S.R ∧ S.dMaxNum ≤ S.R := by
    unfold SketchInstance.R; omega
  have hb_le : P.b ≤ S.R ^ 2 + 1 := by
    change max 1 ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen)) ≤ S.R ^ 2 + 1
    apply max_le (by omega)
    have h1 : (S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen) ≤ S.ηNum * S.t + 1 := by
      have hpos : 0 < 2 * S.ηDen := by have := hV.ηDen_pos; omega
      have hmul : S.ηNum * S.t + 2 * S.ηDen - 1 ≤ (2 * S.ηDen) * (S.ηNum * S.t + 1) := by
        calc S.ηNum * S.t + 2 * S.ηDen - 1
            ≤ S.ηNum * S.t + 2 * S.ηDen := Nat.sub_le _ _
          _ ≤ (2 * S.ηDen) * (S.ηNum * S.t) + 2 * S.ηDen :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hpos) _
          _ = (2 * S.ηDen) * (S.ηNum * S.t + 1) := by ring
      exact Nat.div_le_of_le_mul hmul
    have h2 : S.ηNum * S.t ≤ S.R ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hR_parts.2.2.2.2.2.1 hR_parts.2.2.1
    omega
  have hcl_R : Nat.clog 2 S.R ≤ L := by omega
  have h10n2 : Nat.clog 2 (10 * S.n ^ 2) ≤ 4 + 2 * Nat.clog 2 S.R := by
    have h1 : 10 * S.n ^ 2 ≤ 2 ^ (4 + 2 * Nat.clog 2 S.R) := by
      have hRle : S.R ≤ 2 ^ Nat.clog 2 S.R := Nat.le_pow_clog (by decide) S.R
      have hnle : S.n ^ 2 ≤ 2 ^ (2 * Nat.clog 2 S.R) := by
        calc S.n ^ 2 ≤ S.R ^ 2 := Nat.pow_le_pow_left hR_parts.1 2
          _ ≤ (2 ^ Nat.clog 2 S.R) ^ 2 := Nat.pow_le_pow_left hRle 2
          _ = 2 ^ (2 * Nat.clog 2 S.R) := by rw [← pow_mul, Nat.mul_comm]
      rw [pow_add]
      calc 10 * S.n ^ 2 ≤ 16 * 2 ^ (2 * Nat.clog 2 S.R) := Nat.mul_le_mul (by decide) hnle
        _ = 2 ^ 4 * 2 ^ (2 * Nat.clog 2 S.R) := by norm_num
    exact (Nat.clog_mono_right 2 h1).trans (by rw [Nat.clog_pow _ _ (by decide)])
  have hk_le : P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := by
    have hsum : Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4 ≤ (a + 12) * L := by
      have h1 : (a + 2) * Nat.clog 2 S.R ≤ (a + 2) * L := Nat.mul_le_mul_left _ hcl_R
      nlinarith only [h10n2, hcl_R, hL1, h1]
    change 100 * S.D_ζ ^ 2 * (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4) ≤ _
    calc 100 * S.D_ζ ^ 2 * (Nat.clog 2 (10 * S.n ^ 2) + (a + 2) * Nat.clog 2 S.R + 4)
        ≤ 100 * S.D_ζ ^ 2 * ((a + 12) * L) := Nat.mul_le_mul_left _ hsum
      _ = (100 * (a + 12)) * S.D_ζ ^ 2 * L := by ring
  have hDseg_le : P.D_seg_inv ≤ 2000 * S.R ^ 4 := by
    have hR2_1 : 1 ≤ S.R ^ 2 := Nat.one_le_pow 2 S.R (by omega)
    have hb2 : P.b ≤ 2 * S.R ^ 2 := by omega
    have h1 : P.b * S.n ≤ 2 * S.R ^ 3 := by
      calc P.b * S.n ≤ (2 * S.R ^ 2) * S.R := Nat.mul_le_mul hb2 hR_parts.1
        _ = 2 * S.R ^ 3 := by ring
    have h2 : P.b * S.n * S.D_ζ ≤ 2 * S.R ^ 4 := by
      calc P.b * S.n * S.D_ζ ≤ (2 * S.R ^ 3) * S.R := Nat.mul_le_mul h1 hR_parts.2.2.2.2.1
        _ = 2 * S.R ^ 4 := by ring
    change 1000 * P.b * S.n * S.D_ζ ≤ 2000 * S.R ^ 4
    have h3 : 1000 * (P.b * S.n * S.D_ζ) ≤ 1000 * (2 * S.R ^ 4) := Nat.mul_le_mul_left 1000 h2
    calc 1000 * P.b * S.n * S.D_ζ = 1000 * (P.b * S.n * S.D_ζ) := by ring
      _ ≤ 1000 * (2 * S.R ^ 4) := h3
      _ = 2000 * S.R ^ 4 := by ring
  have hd_le : P.d_Tay ≤ 30 * L := by
    have h8000 : 8000 * P.b * S.n * S.D_ζ ≤ 2 ^ (14 + 4 * Nat.clog 2 S.R) := by
      have h1 : 8000 * P.b * S.n * S.D_ζ = 8 * P.D_seg_inv := by
        change 8000 * P.b * S.n * S.D_ζ = 8 * (1000 * P.b * S.n * S.D_ζ); ring
      have h2 : 8 * P.D_seg_inv ≤ 16000 * S.R ^ 4 := by
        calc 8 * P.D_seg_inv ≤ 8 * (2000 * S.R ^ 4) := Nat.mul_le_mul_left 8 hDseg_le
          _ = 16000 * S.R ^ 4 := by ring
      have hRle : S.R ≤ 2 ^ Nat.clog 2 S.R := Nat.le_pow_clog (by decide) S.R
      have hR4 : S.R ^ 4 ≤ 2 ^ (4 * Nat.clog 2 S.R) := by
        calc S.R ^ 4 ≤ (2 ^ Nat.clog 2 S.R) ^ 4 := Nat.pow_le_pow_left hRle 4
          _ = 2 ^ (4 * Nat.clog 2 S.R) := by rw [← pow_mul, Nat.mul_comm]
      rw [pow_add]
      calc 8000 * P.b * S.n * S.D_ζ = 8 * P.D_seg_inv := h1
        _ ≤ 16000 * S.R ^ 4 := h2
        _ ≤ 16384 * S.R ^ 4 := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 16384 * 2 ^ (4 * Nat.clog 2 S.R) := Nat.mul_le_mul_left _ hR4
        _ = 2 ^ 14 * 2 ^ (4 * Nat.clog 2 S.R) := by norm_num
    have hcl := (Nat.clog_mono_right 2 h8000).trans (by rw [Nat.clog_pow _ _ (by decide)])
    change Nat.clog 2 (8000 * P.b * S.n * S.D_ζ) + 2 ≤ 30 * L
    omega
  have hN_le : P.N_sdd ≤ (3000 * (a + 12)) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) * L ^ 2 := by
    change P.b * P.d_Tay * P.k_JL * S.t ≤ _
    have hb1 : P.b ≤ P.b + 1 := Nat.le_succ _
    have ht1 : S.t ≤ S.t + 1 := Nat.le_succ _
    calc P.b * P.d_Tay * P.k_JL * S.t
        ≤ (P.b + 1) * (30 * L) * ((100 * (a + 12)) * S.D_ζ ^ 2 * L) * (S.t + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hd_le) hk_le) ht1
      _ = (3000 * (a + 12)) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) * L ^ 2 := by ring
  have hL_le_R : L ≤ S.R + 2 := by
    have : Nat.clog 2 S.R ≤ S.R := nat_clog_two_le_self S.R
    omega
  have hRp : S.R ≤ S.R + 2 := by omega
  have hRp1 : 1 ≤ S.R + 2 := by omega
  have hRle_2L : S.R + 2 ≤ 2 ^ L := by
    rw [hL_def, pow_succ']; have := Nat.le_pow_clog (by decide : 1 < 2) S.R; omega
  have hDY_le : P.D_Y ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 8 := by
    change max (64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv) (2 * P.N_sdd + S.R + 2) ≤ _
    apply max_le
    · have hd1 : P.d_Tay + 1 ≤ 31 * (S.R + 2) := by omega
      have hkR : P.k_JL ≤ (100 * (a + 12)) * (S.R + 2) ^ 3 := by
        have h1 : S.D_ζ ^ 2 ≤ (S.R + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hk_le
          _ ≤ (100 * (a + 12)) * (S.R + 2) ^ 2 * (S.R + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hL_le_R
          _ = (100 * (a + 12)) * (S.R + 2) ^ 3 := by ring
      have hDsR : P.D_seg_inv ≤ 2000 * (S.R + 2) ^ 4 :=
        hDseg_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRp 4))
      calc 64 * (P.d_Tay + 1) * P.k_JL * P.D_seg_inv
          ≤ 64 * (31 * (S.R + 2)) * ((100 * (a + 12)) * (S.R + 2) ^ 3) * (2000 * (S.R + 2) ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd1) hkR) hDsR
        _ = (396800000 * (a + 12)) * (S.R + 2) ^ 8 := by ring
        _ ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 8 :=
            Nat.mul_le_mul_right _ (by omega)
    · have hNR : P.N_sdd ≤ (3000 * (a + 12)) * (S.R + 2) ^ 7 := by
        have h1 : S.D_ζ ^ 2 ≤ (S.R + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : P.b + 1 ≤ (S.R + 2) ^ 2 := by
          have hexp : (S.R + 2) ^ 2 = S.R ^ 2 + 4 * S.R + 4 := by ring
          omega
        have h3 : S.t + 1 ≤ S.R + 2 := by omega
        have h4 : L ^ 2 ≤ (S.R + 2) ^ 2 := Nat.pow_le_pow_left hL_le_R 2
        calc P.N_sdd ≤ (3000 * (a + 12)) * S.D_ζ ^ 2 * (P.b + 1) * (S.t + 1) * L ^ 2 := hN_le
          _ ≤ (3000 * (a + 12)) * (S.R + 2) ^ 2 * (S.R + 2) ^ 2 * (S.R + 2) * (S.R + 2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3) h4
          _ = (3000 * (a + 12)) * (S.R + 2) ^ 7 := by ring
      have h78 : (S.R + 2) ^ 7 ≤ (S.R + 2) ^ 8 := Nat.pow_le_pow_right hRp1 (by decide)
      have h18 : (S.R + 2) ≤ (S.R + 2) ^ 8 := by simpa using Nat.pow_le_pow_right hRp1 (show 1 ≤ 8 by decide)
      have h2N : 2 * P.N_sdd ≤ (6000 * (a + 12)) * (S.R + 2) ^ 8 := by
        calc 2 * P.N_sdd ≤ 2 * ((3000 * (a + 12)) * (S.R + 2) ^ 7) := Nat.mul_le_mul_left 2 hNR
          _ = (6000 * (a + 12)) * (S.R + 2) ^ 7 := by ring
          _ ≤ (6000 * (a + 12)) * (S.R + 2) ^ 8 := Nat.mul_le_mul_left _ h78
      calc 2 * P.N_sdd + S.R + 2
          = 2 * P.N_sdd + (S.R + 2) := by ring
        _ ≤ (6000 * (a + 12)) * (S.R + 2) ^ 8 + 1 * (S.R + 2) ^ 8 :=
            Nat.add_le_add h2N (by simpa using h18)
        _ = (6000 * (a + 12) + 1) * (S.R + 2) ^ 8 := by ring
        _ ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 8 := Nat.mul_le_mul_right _ (by omega)
  have hyCap_le : P.yCap ≤ (5000000000 * (a + 12)) * (S.R + 2) ^ 9 := by
    change 10 * S.D_π * P.D_Y + 2 ≤ _
    have h19 : 2 ≤ (S.R + 2) ^ 9 := by
      have : 2 ≤ S.R + 2 := by omega
      exact this.trans (by simpa using Nat.pow_le_pow_right hRp1 (show 1 ≤ 9 by decide))
    calc 10 * S.D_π * P.D_Y + 2
        ≤ 10 * (S.R + 2) * ((400000000 * (a + 12)) * (S.R + 2) ^ 8) + (S.R + 2) ^ 9 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (show S.D_π ≤ S.R + 2 by omega)) hDY_le
          omega
      _ = (4000000000 * (a + 12) + 1) * (S.R + 2) ^ 9 := by ring
      _ ≤ (5000000000 * (a + 12)) * (S.R + 2) ^ 9 := Nat.mul_le_mul_right _ (by omega)
  have hsddDM_le : S.sddDM ≤ (S.R + 2) ^ 6 := by
    unfold SketchInstance.sddDM
    have h1 : S.D_π ≤ S.R + 2 := by omega
    have h2 : S.σNum ≤ S.R + 2 := by omega
    have h3 : S.κNum ≤ S.R + 2 := by omega
    have h4 : S.ε₀Den ≤ S.R + 2 := by omega
    have h5 : S.D_x ≤ S.R + 2 := by omega
    have h6 : S.D_d ≤ S.R + 2 := by omega
    calc _ ≤ (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
      _ = (S.R + 2) ^ 6 := by ring
  have hit_arg : 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2 ≤
      (5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26 := by
    have h1 : 2 * S.D_π * S.D_π * P.yCap + 1 ≤ (11000000000 * (a + 12)) * (S.R + 2) ^ 11 := by
      have hD2 : S.D_π * S.D_π ≤ (S.R + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h11 : 1 ≤ (S.R + 2) ^ 11 := Nat.one_le_pow _ _ hRp1
      have hmul : 2 * S.D_π * S.D_π * P.yCap ≤ (10000000000 * (a + 12)) * (S.R + 2) ^ 11 := by
        calc 2 * S.D_π * S.D_π * P.yCap = 2 * (S.D_π * S.D_π) * P.yCap := by ring
          _ ≤ 2 * (S.R + 2) ^ 2 * ((5000000000 * (a + 12)) * (S.R + 2) ^ 9) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD2) hyCap_le
          _ = (10000000000 * (a + 12)) * (S.R + 2) ^ 11 := by ring
      calc 2 * S.D_π * S.D_π * P.yCap + 1
          ≤ (10000000000 * (a + 12)) * (S.R + 2) ^ 11 + 1 * (S.R + 2) ^ 11 :=
            Nat.add_le_add hmul (by simpa using h11)
        _ = (10000000000 * (a + 12) + 1) * (S.R + 2) ^ 11 := by ring
        _ ≤ (11000000000 * (a + 12)) * (S.R + 2) ^ 11 := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y ≤
        (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12))) * (S.R + 2) ^ 26 := by
      calc 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y
          ≤ 2 * (S.R + 2) * ((11000000000 * (a + 12)) * (S.R + 2) ^ 11) * (S.R + 2) ^ 6 *
              ((400000000 * (a + 12)) * (S.R + 2) ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) h1) hsddDM_le) hDY_le
        _ = (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12))) * (S.R + 2) ^ 26 := by ring
    have h26 : 2 ≤ (S.R + 2) ^ 26 :=
      (show 2 ≤ S.R + 2 by omega).trans (by simpa using Nat.pow_le_pow_right hRp1 (show 1 ≤ 26 by decide))
    have hcoef : 2 * (11000000000 * (a + 12)) * (400000000 * (a + 12)) + 1 ≤
        (5000000000 * (a + 12)) ^ 2 := by nlinarith only
    calc 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2
        ≤ (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12))) * (S.R + 2) ^ 26 + 1 * (S.R + 2) ^ 26 :=
          Nat.add_le_add h2 (by simpa using h26)
      _ = (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12)) + 1) * (S.R + 2) ^ 26 := by ring
      _ ≤ (5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26 := Nat.mul_le_mul_right _ hcoef
  have hcl_it_tight : sddIt ≤ (4 * a + 500) * L := by
    have hcl_lin : Nat.clog 2 (5000000000 * (a + 12)) ≤ 33 + (a + 12) := by
      have h1 : 5000000000 * (a + 12) ≤ 2 ^ (33 + (a + 12)) := by
        rw [pow_add]
        exact Nat.mul_le_mul (by norm_num : 5000000000 ≤ 2 ^ 33) (Nat.le_of_lt Nat.lt_two_pow_self)
      exact (Nat.clog_mono_right 2 h1).trans (by rw [Nat.clog_pow _ _ (by decide)])
    have hcl_sq : Nat.clog 2 ((5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26) ≤
        2 * Nat.clog 2 (5000000000 * (a + 12)) + 26 * L + 2 := by
      have h1 : (5000000000 * (a + 12)) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (5000000000 * (a + 12))) := by
        calc _ ≤ (2 ^ Nat.clog 2 (5000000000 * (a + 12))) ^ 2 :=
              Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2
          _ = _ := by rw [← pow_mul, Nat.mul_comm]
      have h2 : (S.R + 2) ^ 26 ≤ 2 ^ (26 * L) := by
        calc _ ≤ (2 ^ L) ^ 26 := Nat.pow_le_pow_left hRle_2L 26
          _ = 2 ^ (26 * L) := by rw [← pow_mul, Nat.mul_comm]
      have hprod : (5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26 ≤
          2 ^ (2 * Nat.clog 2 (5000000000 * (a + 12)) + 26 * L) := by
        rw [pow_add]; exact Nat.mul_le_mul h1 h2
      have := (Nat.clog_mono_right 2 hprod).trans (by rw [Nat.clog_pow _ _ (by decide)])
      omega
    have hcl_it := (Nat.clog_mono_right 2 hit_arg).trans hcl_sq
    dsimp only [sddIt]
    nlinarith only [hcl_it, hcl_lin, hL1]
  have hit_le : sddIt ≤ (4000000000 * (a + 12) + 500) * L :=
    hcl_it_tight.trans (Nat.mul_le_mul_right L (by omega))
  have hRsdd_le : R_sdd_max ≤ (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 := by
    unfold sketchSDDRBound at *
    dsimp only [R_sdd_max]
    have hp12 : ∀ j ≤ 12, (S.R + 2) ^ j ≤ (S.R + 2) ^ 12 := fun j hj => Nat.pow_le_pow_right hRp1 hj
    have hDπ2DY : S.D_π * S.D_π * P.D_Y ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 12 := by
      have h1 : S.D_π * S.D_π ≤ (S.R + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      calc S.D_π * S.D_π * P.D_Y ≤ (S.R + 2) ^ 2 * ((400000000 * (a + 12)) * (S.R + 2) ^ 8) :=
            Nat.mul_le_mul h1 hDY_le
        _ = (400000000 * (a + 12)) * (S.R + 2) ^ 10 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hp12 10 (by decide))
    have hbMax : 2 * S.D_π * S.D_π * P.yCap ≤ (10000000000 * (a + 12)) * (S.R + 2) ^ 12 := by
      have h1 : S.D_π * S.D_π ≤ (S.R + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      calc 2 * S.D_π * S.D_π * P.yCap
          = 2 * (S.D_π * S.D_π) * P.yCap := by ring
        _ ≤ 2 * (S.R + 2) ^ 2 * ((5000000000 * (a + 12)) * (S.R + 2) ^ 9) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) hyCap_le
        _ = (10000000000 * (a + 12)) * (S.R + 2) ^ 11 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hp12 11 (by decide))
    have hgMax : S.D_π * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d) +
        S.dMaxNum * (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x) ≤ 2 * (S.R + 2) ^ 12 := by
      have h1 : S.D_π * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d) ≤ (S.R + 2) ^ 6 := by
        calc S.D_π * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
            ≤ (S.R + 2) * ((S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2)) :=
              Nat.mul_le_mul (by omega)
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (by omega) (by omega)) (by omega)) (by omega)) (by omega))
          _ = (S.R + 2) ^ 6 := by ring
      have h2 : S.dMaxNum * (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x) ≤ (S.R + 2) ^ 6 := by
        calc S.dMaxNum * (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
            ≤ (S.R + 2) * ((S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2)) :=
              Nat.mul_le_mul (by omega)
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (by omega) (by omega)) (by omega)) (by omega)) (by omega))
          _ = (S.R + 2) ^ 6 := by ring
      have := hp12 6 (by decide); omega
    have hwMax : S.xMaxNum * (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) ≤ (S.R + 2) ^ 12 := by
      have h1 : S.xMaxNum * (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) ≤ (S.R + 2) ^ 6 := by
        calc S.xMaxNum * (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
            ≤ (S.R + 2) * ((S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2)) :=
              Nat.mul_le_mul (by omega)
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (by omega) (by omega)) (by omega)) (by omega)) (by omega))
          _ = (S.R + 2) ^ 6 := by ring
      exact h1.trans (hp12 6 (by decide))
    have hDY12 : P.D_Y ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 12 :=
      hDY_le.trans (Nat.mul_le_mul_left _ (hp12 8 (by decide)))
    have h2_12 : 2 + S.n + S.m + S.sddDM ≤ 4 * (S.R + 2) ^ 12 := by
      have h1 : S.R + 2 ≤ (S.R + 2) ^ 12 := by simpa using hp12 1 (by decide)
      have h6 : S.sddDM ≤ (S.R + 2) ^ 12 := hsddDM_le.trans (hp12 6 (by decide))
      omega
    have hit12' : sddIt ≤ (4 * a + 500) * (S.R + 2) ^ 12 :=
      hcl_it_tight.trans (Nat.mul_le_mul_left _ (hL_le_R.trans (by simpa using hp12 1 (by decide))))
    calc 2 + S.n + S.m + S.sddDM + (S.D_π * S.D_π * P.D_Y) + P.D_Y + sddIt +
          (S.D_π * (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d) +
           S.dMaxNum * (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)) +
          S.xMaxNum * (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d) +
          2 * S.D_π * S.D_π * P.yCap
        ≤ 4 * (S.R + 2) ^ 12 + (400000000 * (a + 12)) * (S.R + 2) ^ 12 +
          (400000000 * (a + 12)) * (S.R + 2) ^ 12 + (4 * a + 500) * (S.R + 2) ^ 12 +
          2 * (S.R + 2) ^ 12 + (S.R + 2) ^ 12 + (10000000000 * (a + 12)) * (S.R + 2) ^ 12 := by omega
      _ = (10800000000 * (a + 12) + 4 * a + 507) * (S.R + 2) ^ 12 := by ring
      _ ≤ (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 := Nat.mul_le_mul_right _ (by omega)
  have hcl_Rsdd : Nat.clog 2 R_sdd_max + 1 ≤ (12000000000 * (a + 12) + 2100) * L := by
    have h := sk_clog_le_mul_of_poly hR2 hRsdd_le
    rw [← hL_def] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  exact ⟨hb_le, hk_le, hd_le, hDseg_le, hN_le, hDY_le, hyCap_le, hit_le, hRsdd_le, hcl_Rsdd⟩

-- Unconditional length & `yCap` invariants of `matColLoop`, `taylorLoop`, `segLoop` on ANY tape `xs`.

private theorem sketchPreprocess_log_bounds (a C_tS d_tS : ℕ) (x : SketchInput) :
    let S := x.1; let P := mkSketchParams a S; let L := logScale x
    Nat.clog 2 (P.D_q * P.D_q * S.D_π + 1) ≤ 30 * L ∧
    Nat.clog 2 (10 * S.n * S.n + 1) ≤ 6 * L ∧
    Nat.clog 2 (S.R + 1) ≤ 2 * L ∧
    Nat.clog 2 (8000 * P.b * S.n * S.D_ζ + 1) ≤ 30 * L ∧
    Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2 + 1) ≤
      (4 * a + 500) * L ∧
    Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) + 1) ≤
      (4 * a + 200) * L := by
  intro S P L
  have hV : S.Valid := x.2
  have hR2 : 2 ≤ S.R := hV.R_ge_two
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hRle : S.R + 2 ≤ 2 ^ L := by
    rw [hL_def, pow_succ']; have := Nat.le_pow_clog (by decide : 1 < 2) S.R; omega
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hDseg_le : P.D_seg_inv ≤ 2000 * S.R ^ 4 := hpb.2.2.2.1
  have hDY_le : P.D_Y ≤ (400000000 * (a + 12)) * (S.R + 2) ^ 8 := hpb.2.2.2.2.2.1
  have hyCap_le : P.yCap ≤ (5000000000 * (a + 12)) * (S.R + 2) ^ 9 := hpb.2.2.2.2.2.2.1
  have hRs : sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) ≤
      (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 := hpb.2.2.2.2.2.2.2.2.1
  have hDq_le : P.D_q ≤ 2000 * (S.R + 2) ^ 2 := by
    change 2000 * S.n * S.D_ζ ≤ 2000 * (S.R + 2) ^ 2
    have h1 : S.n ≤ S.R + 2 := by unfold SketchInstance.R; omega
    have h2 : S.D_ζ ≤ S.R + 2 := by unfold SketchInstance.R; omega
    calc 2000 * S.n * S.D_ζ = 2000 * (S.n * S.D_ζ) := by ring
      _ ≤ 2000 * ((S.R + 2) * (S.R + 2)) := Nat.mul_le_mul_left 2000 (Nat.mul_le_mul h1 h2)
      _ = 2000 * (S.R + 2) ^ 2 := by ring
  have hcl_qArg : Nat.clog 2 (P.D_q * P.D_q * S.D_π + 1) ≤ 30 * L := by
    have hqArg_le : P.D_q * P.D_q * S.D_π + 1 ≤ 5000000 * (S.R + 2) ^ 5 := by
      have h1 : P.D_q * P.D_q ≤ 4000000 * (S.R + 2) ^ 4 := by
        calc P.D_q * P.D_q ≤ (2000 * (S.R + 2) ^ 2) * (2000 * (S.R + 2) ^ 2) :=
              Nat.mul_le_mul hDq_le hDq_le
          _ = 4000000 * (S.R + 2) ^ 4 := by ring
      have h2 : S.D_π ≤ S.R + 2 := by unfold SketchInstance.R; omega
      have h3 : 1 ≤ (S.R + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
      calc P.D_q * P.D_q * S.D_π + 1
          ≤ 4000000 * (S.R + 2) ^ 4 * (S.R + 2) + (S.R + 2) ^ 5 :=
            Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
        _ = 4000001 * (S.R + 2) ^ 5 := by ring
        _ ≤ 5000000 * (S.R + 2) ^ 5 := Nat.mul_le_mul_right _ (by decide)
    have h1 : 5000000 * (S.R + 2) ^ 5 ≤ 2 ^ (23 + 5 * L) := by
      have h5 : (S.R + 2) ^ 5 ≤ 2 ^ (5 * L) := by
        calc _ ≤ (2 ^ L) ^ 5 := Nat.pow_le_pow_left hRle 5
          _ = 2 ^ (5 * L) := by rw [← pow_mul, Nat.mul_comm]
      rw [pow_add]; exact Nat.mul_le_mul (by norm_num : 5000000 ≤ 2 ^ 23) h5
    have hcl := (Nat.clog_mono_right 2 (hqArg_le.trans h1)).trans (by rw [Nat.clog_pow _ _ (by decide)])
    omega
  have hcl_10n2 : Nat.clog 2 (10 * S.n * S.n + 1) ≤ 6 * L := by
    have h1 : 10 * S.n * S.n + 1 ≤ 2 ^ (4 + 2 * L) := by
      have hn : S.n ≤ S.R := by unfold SketchInstance.R; omega
      have h2 : S.n * S.n ≤ 2 ^ (2 * L) := by
        calc S.n * S.n ≤ (S.R + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hRle 2
          _ = 2 ^ (2 * L) := by rw [← pow_mul, Nat.mul_comm]
      rw [pow_add]; have h2p : 1 ≤ 2 ^ (2 * L) := Nat.one_le_pow _ _ (by decide)
      calc 10 * S.n * S.n + 1 = 10 * (S.n * S.n) + 1 := by ring
        _ ≤ 10 * 2 ^ (2 * L) + 2 ^ (2 * L) := by omega
        _ ≤ 2 ^ 4 * 2 ^ (2 * L) := by norm_num; omega
    have hcl := (Nat.clog_mono_right 2 h1).trans (by rw [Nat.clog_pow _ _ (by decide)])
    omega
  have hcl_R : Nat.clog 2 (S.R + 1) ≤ 2 * L := by
    have h1 : S.R + 1 ≤ 2 ^ L := by omega
    have hcl := (Nat.clog_mono_right 2 h1).trans (by rw [Nat.clog_pow _ _ (by decide)])
    omega
  have hcl_8000 : Nat.clog 2 (8000 * P.b * S.n * S.D_ζ + 1) ≤ 30 * L := by
    have h1 : 8000 * P.b * S.n * S.D_ζ = 8 * P.D_seg_inv := by
      change 8000 * P.b * S.n * S.D_ζ = 8 * (1000 * P.b * S.n * S.D_ζ); ring
    have h2 : 8000 * P.b * S.n * S.D_ζ + 1 ≤ 2 ^ (15 + 4 * L) := by
      have h4 : S.R ^ 4 ≤ 2 ^ (4 * L) := by
        calc S.R ^ 4 ≤ (S.R + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          _ ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left hRle 4
          _ = 2 ^ (4 * L) := by rw [← pow_mul, Nat.mul_comm]
      have h4p : 1 ≤ 2 ^ (4 * L) := Nat.one_le_pow _ _ (by decide)
      rw [pow_add]
      calc 8000 * P.b * S.n * S.D_ζ + 1 = 8 * P.D_seg_inv + 1 := by rw [h1]
        _ ≤ 8 * (2000 * S.R ^ 4) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 8 hDseg_le) 1
        _ = 16000 * S.R ^ 4 + 1 := by ring
        _ ≤ 16000 * 2 ^ (4 * L) + 2 ^ (4 * L) := Nat.add_le_add (Nat.mul_le_mul_left 16000 h4) h4p
        _ = 16001 * 2 ^ (4 * L) := by ring
        _ ≤ 2 ^ 15 * 2 ^ (4 * L) := Nat.mul_le_mul_right _ (by norm_num)
    have hcl := (Nat.clog_mono_right 2 h2).trans (by rw [Nat.clog_pow _ _ (by decide)])
    omega
  have hcl_itArg : Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2 + 1) ≤
      (4 * a + 500) * L := by
    have hcl_lin : Nat.clog 2 (5000000000 * (a + 12)) ≤ 33 + (a + 12) := by
      have : 5000000000 * (a + 12) ≤ 2 ^ (33 + (a + 12)) := by
        rw [pow_add]; exact Nat.mul_le_mul (by norm_num : 5000000000 ≤ 2 ^ 33) (Nat.le_of_lt Nat.lt_two_pow_self)
      exact (Nat.clog_mono_right 2 this).trans (by rw [Nat.clog_pow _ _ (by decide)])
    have hD2 : S.D_π * S.D_π ≤ (S.R + 2) ^ 2 := by
      rw [sq]; unfold SketchInstance.R; exact Nat.mul_le_mul (by omega) (by omega)
    have hDM6 : S.sddDM ≤ (S.R + 2) ^ 6 := by
      have h1 : S.D_π ≤ S.R + 2 := by unfold SketchInstance.R; omega
      have h2 : S.σNum ≤ S.R + 2 := by unfold SketchInstance.R; omega
      have h3 : S.κNum ≤ S.R + 2 := by unfold SketchInstance.R; omega
      have h4 : S.ε₀Den ≤ S.R + 2 := by unfold SketchInstance.R; omega
      have h5 : S.D_x ≤ S.R + 2 := by unfold SketchInstance.R; omega
      have h6 : S.D_d ≤ S.R + 2 := by unfold SketchInstance.R; omega
      unfold SketchInstance.sddDM
      calc S.D_π * S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d
          ≤ (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) * (S.R + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              h1 h2) h3) h4) h5) h6
        _ = (S.R + 2) ^ 6 := by ring
    have harg_poly : 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 3 ≤
        (5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26 := by
      have hRp1 : 1 ≤ S.R + 2 := by omega
      have h11 : 1 ≤ (S.R + 2) ^ 11 := Nat.one_le_pow _ _ hRp1
      have h26 : 3 ≤ (S.R + 2) ^ 26 :=
        (show 3 ≤ S.R + 2 by omega).trans (by simpa using Nat.pow_le_pow_right hRp1 (show 1 ≤ 26 by decide))
      have hpa : 2 * S.D_π * S.D_π * P.yCap + 1 ≤ (11000000000 * (a + 12)) * (S.R + 2) ^ 11 := by
        have hm : 2 * S.D_π * S.D_π * P.yCap ≤ (10000000000 * (a + 12)) * (S.R + 2) ^ 11 := by
          calc 2 * S.D_π * S.D_π * P.yCap = 2 * (S.D_π * S.D_π) * P.yCap := by ring
            _ ≤ 2 * (S.R + 2) ^ 2 * ((5000000000 * (a + 12)) * (S.R + 2) ^ 9) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hD2) hyCap_le
            _ = (10000000000 * (a + 12)) * (S.R + 2) ^ 11 := by ring
        calc 2 * S.D_π * S.D_π * P.yCap + 1
            ≤ (10000000000 * (a + 12)) * (S.R + 2) ^ 11 + 1 * (S.R + 2) ^ 11 :=
              Nat.add_le_add hm (by simpa using h11)
          _ = (10000000000 * (a + 12) + 1) * (S.R + 2) ^ 11 := by ring
          _ ≤ (11000000000 * (a + 12)) * (S.R + 2) ^ 11 := Nat.mul_le_mul_right _ (by omega)
      have hprod : 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y ≤
          (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12))) * (S.R + 2) ^ 26 := by
        calc 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y
            ≤ 2 * (S.R + 2) * ((11000000000 * (a + 12)) * (S.R + 2) ^ 11) * (S.R + 2) ^ 6 *
                ((400000000 * (a + 12)) * (S.R + 2) ^ 8) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left 2 (show S.n ≤ S.R + 2 by unfold SketchInstance.R; omega)) hpa) hDM6) hDY_le
          _ = (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12))) * (S.R + 2) ^ 26 := by ring
      have hcoef : 2 * (11000000000 * (a + 12)) * (400000000 * (a + 12)) + 1 ≤
          (5000000000 * (a + 12)) ^ 2 := by nlinarith only
      calc 2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 3
          ≤ (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12))) * (S.R + 2) ^ 26 + 1 * (S.R + 2) ^ 26 :=
            Nat.add_le_add hprod (by simpa using h26)
        _ = (2 * (11000000000 * (a + 12)) * (400000000 * (a + 12)) + 1) * (S.R + 2) ^ 26 := by ring
        _ ≤ (5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26 := Nat.mul_le_mul_right _ hcoef
    have hcl_pow : Nat.clog 2 ((5000000000 * (a + 12)) ^ 2 * (S.R + 2) ^ 26) ≤
        2 * (33 + (a + 12)) + 26 * L := by
      have h1 : (5000000000 * (a + 12)) ^ 2 ≤ 2 ^ (2 * (33 + (a + 12))) := by
        calc _ ≤ (2 ^ (33 + (a + 12))) ^ 2 :=
              Nat.pow_le_pow_left ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) hcl_lin)) 2
          _ = _ := by rw [← pow_mul, Nat.mul_comm]
      have h2 : (S.R + 2) ^ 26 ≤ 2 ^ (26 * L) := by
        calc _ ≤ (2 ^ L) ^ 26 := Nat.pow_le_pow_left hRle 26
          _ = 2 ^ (26 * L) := by rw [← pow_mul, Nat.mul_comm]
      have := Nat.mul_le_mul h1 h2; rw [← pow_add] at this
      exact (Nat.clog_mono_right 2 this).trans (by rw [Nat.clog_pow _ _ (by decide)])
    have hcl := (Nat.clog_mono_right 2 harg_poly).trans hcl_pow
    nlinarith only [hcl, hL1]
  have hcl_Rsdd : Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) + 1) ≤
      (4 * a + 200) * L := by
    have h1 : (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 + 1 ≤
        (13000000000 * (a + 12)) * (S.R + 2) ^ 12 := by
      have h12 : 1 ≤ (S.R + 2) ^ 12 := Nat.one_le_pow _ _ (by omega)
      calc (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 + 1
          ≤ (12000000000 * (a + 12) + 2000) * (S.R + 2) ^ 12 + 1 * (S.R + 2) ^ 12 :=
            Nat.add_le_add_left (by simpa using h12) _
        _ = (12000000000 * (a + 12) + 2001) * (S.R + 2) ^ 12 := by ring
        _ ≤ (13000000000 * (a + 12)) * (S.R + 2) ^ 12 := Nat.mul_le_mul_right _ (by omega)
    have hcl_c : 13000000000 * (a + 12) ≤ 2 ^ (34 + (a + 12)) := by
      rw [pow_add]; exact Nat.mul_le_mul (by norm_num : 13000000000 ≤ 2 ^ 34) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h12 : (S.R + 2) ^ 12 ≤ 2 ^ (12 * L) := by
      calc _ ≤ (2 ^ L) ^ 12 := Nat.pow_le_pow_left hRle 12
        _ = 2 ^ (12 * L) := by rw [← pow_mul, Nat.mul_comm]
    have hprod : (13000000000 * (a + 12)) * (S.R + 2) ^ 12 ≤ 2 ^ (34 + (a + 12) + 12 * L) := by
      rw [pow_add]; exact Nat.mul_le_mul hcl_c h12
    have hle := (Nat.clog_mono_right 2 ((Nat.add_le_add_right hRs 1).trans (h1.trans hprod))).trans
      (by rw [Nat.clog_pow _ _ (by decide)])
    nlinarith only [hle, hL1]
  exact ⟨hcl_qArg, hcl_10n2, hcl_R, hcl_8000, hcl_itArg, hcl_Rsdd⟩

private theorem skPreStage1Reg_cost (raw : List ℕ) :
    let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
    skPreStage1Reg.plan.cost raw ≤ (6 * n + 4) + (3 * (t * m) + 1) + (3 * (t * n) + 1) + 4 := by
  intro n m t
  dsimp only [skPreStage1Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, Countdown.output, maxScanRem]
  have hm1_raw := maxScanStep_preserves_raw (t * m)
    ((t * m, 0, 0, 21 + 2 * n + 3 * m), raw)
  have hm1 := maxScanLoopReg_cost ((t * m, 0, 0, 21 + 2 * n + 3 * m), raw)
  have hm2 := maxScanLoopReg_cost
    ((t * n, 0, 0, 22 + 2 * n + 3 * m + 2 * (t * m)), raw)
  dsimp only [n, m, t] at hm1_raw hm1 hm2 ⊢
  rw [piColTabReg_cost, hm1_raw]
  dsimp only [piColTabLen]
  omega

private theorem skPreStage2Reg_cost (a : ℕ) (a0 xMax dMax : ℕ) (raw piL : List ℕ) :
    let n := raw.getD 3 0; let m := raw.getD 4 0; let t := raw.getD 5 0
    let D_π := raw.getD 6 0
    let σNum := raw.getD 7 0; let σDen := raw.getD 8 0
    let ε₀Num := raw.getD 9 0; let ε₀Den := raw.getD 10 0
    let κNum := raw.getD 11 0; let κDen := raw.getD 12 0
    let ηNum := raw.getD 13 0; let ηDen := raw.getD 14 0
    let D_x := raw.getD 15 0; let D_d := raw.getD 16 0; let D_ζ := raw.getD 17 0
    let R_pub := 2 + n + m + t + D_π + σNum + σDen + ε₀Num + ε₀Den +
      κNum + κDen + ηNum + ηDen + D_x + D_d + D_ζ + xMax + dMax
    let b := skNatMax 1 ((ηNum * t + 2 * ηDen - 1) / (2 * ηDen))
    (skPreStage2Reg a).plan.cost (a0, (xMax, dMax, raw, piL)) ≤
      ceilLogRegion.plan.cost a0 + ceilLogRegion.plan.cost R_pub +
      (a + 4) + ceilLogRegion.plan.cost (8000 * b * n * D_ζ) + 4 := by
  intro n m t D_π σNum σDen ε₀Num ε₀Den κNum κDen ηNum ηDen D_x D_d D_ζ R_pub b
  dsimp only [skPreStage2Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have hscA := skFixedScale_cost_le (a + 2) (Nat.clog 2 R_pub)
  dsimp only [n, m, t, D_π, σNum, σDen, ε₀Num, ε₀Den, κNum, κDen, ηNum, ηDen, D_x, D_d, D_ζ,
    R_pub, b] at hscA ⊢
  omega

private theorem skPreStage3Reg_cost (C_tS d_tS : ℕ)
    (arg0 : ℕ) (hd : SkHead) (gr : SkGrid) (sc : SkScale) (xm : ℕ × ℕ × ℕ) (raw piL : List ℕ) :
    let n := hd.1.1; let m := hd.1.2.1; let D_π := hd.2.1
    let D_q := gr.1.2.2; let D_Y := gr.2.1; let yCap := gr.2.2.1
    let sddDM := sc.1.2.2; let gScaleP := sc.2.1; let gScaleD := sc.2.2.1; let wScale := sc.2.2.2
    let sddIters := 2 * Nat.clog 2 arg0 + 2
    let R_sdd_max := sketchSDDRBound n m D_π sddDM gScaleP gScaleD wScale xm.1 xm.2.1 D_Y yCap sddIters
    (skPreStage3Reg C_tS d_tS).plan.cost (arg0, ((hd, gr, sc, xm), (raw, piL))) ≤
      ceilLogRegion.plan.cost arg0 + ceilLogRegion.plan.cost R_sdd_max +
      (2 * d_tS + 10) + (C_tS + 2) + (6 * n + 5) +
      approxInvSqrtPiLoopRegion.plan.cost ((n, 0, D_π, D_q), (piL, List.replicate n 0)) + 10 := by
  intro n m D_π D_q D_Y yCap sddDM gScaleP gScaleD wScale sddIters R_sdd_max
  dsimp only [skPreStage3Reg, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost]
  have hpw := skFixedPower_cost d_tS (Nat.clog 2 R_sdd_max + 1)
  have hscC := skFixedScale_cost_le C_tS
    ((n + m + 1) * (sddIters + 1) * (Nat.clog 2 R_sdd_max + 1) ^ d_tS)
  have hz := zeroNatListRegion_cost n
  dsimp only [n, m, D_π, D_q, D_Y, yCap, sddDM, gScaleP, gScaleD, wScale, sddIters, R_sdd_max]
    at hpw hscC hz ⊢
  omega

theorem sketchPreprocessRegion_cost (a C_tS d_tS : ℕ) (x : SketchInput) :
    let S := x.1; let L := logScale x
    let raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
    (sketchPreprocessRegion a C_tS d_tS).plan.cost raw ≤
      (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * (S.n + S.m + 1) * (S.t + 1) * L ^ 2 := by
  intro S L raw
  have hV : S.Valid := x.2
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hhdr := S.header_getD
  dsimp only at hhdr
  set P := mkSketchParams a S
  have hlogs := sketchPreprocess_log_bounds a C_tS d_tS x
  dsimp only at hlogs
  have hcl_qArg : Nat.clog 2 (P.D_q * P.D_q * S.D_π + 1) ≤ 30 * L := hlogs.1
  have hcl_10n2 : Nat.clog 2 (10 * S.n * S.n + 1) ≤ 6 * L := hlogs.2.1
  have hcl_R : Nat.clog 2 (S.R + 1) ≤ 2 * L := hlogs.2.2.1
  have hcl_8000 : Nat.clog 2 (8000 * P.b * S.n * S.D_ζ + 1) ≤ 30 * L := hlogs.2.2.2.1
  have hcl_itArg : Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2 + 1) ≤
      (4 * a + 500) * L := hlogs.2.2.2.2.1
  have hcl_Rsdd : Nat.clog 2 (sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2) + 1) ≤
      (4 * a + 200) * L := hlogs.2.2.2.2.2
  have hqStep_c : ∀ st : QInvState, st.1.2.2.1 = S.D_π ∧ st.1.2.2.2 = P.D_q →
      qInvStepRegion.plan.cost st ≤ 360 * L + 60 := by
    intro st ⟨hDp, hDq⟩
    dsimp only [qInvStepRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost]
    have harg_le : (if 0 < st.2.1.getD st.1.2.1 0 then (st.1.2.2.2 * st.1.2.2.2 * st.1.2.2.1) / st.2.1.getD st.1.2.1 0 else 0) ≤
        P.D_q * P.D_q * S.D_π := by
      rw [hDp, hDq]; split_ifs
      · exact Nat.div_le_self _ _
      · exact Nat.zero_le _
    have hns := natSqrtRegion_cost_clog (if 0 < st.2.1.getD st.1.2.1 0 then
      (st.1.2.2.2 * st.1.2.2.2 * st.1.2.2.1) / st.2.1.getD st.1.2.1 0 else 0)
    have hcl := Nat.clog_mono_right 2 (Nat.add_le_add_right harg_le 1)
    omega
  have hqLoop_c : approxInvSqrtPiLoopRegion.plan.cost
      ((S.n, 0, S.D_π, P.D_q), ((List.range S.n).map (piColWord raw), List.replicate S.n 0)) ≤
      S.n * (360 * L + 60 + 2) + 1 :=
    countdown_charge_le_of_bound' qInvDone qInvStepFn qInvStepRegion.plan.cost
      (360 * L + 60) (fun st => st.1.2.2.1 = S.D_π ∧ st.1.2.2.2 = P.D_q)
      (fun st h _ => h) (fun st h _ => hqStep_c st h) S.n
      ((S.n, 0, S.D_π, P.D_q), ((List.range S.n).map (piColWord raw), List.replicate S.n 0)) ⟨rfl, rfl⟩
  have hcl_c : ∀ y, ceilLogRegion.plan.cost y ≤ 3 * Nat.clog 2 (y + 1) + 10 := by
    intro y
    rw [skCeilLogRegion_cost]
    have hlg : y.log2 ≤ Nat.clog 2 (y + 1) := by
      rw [Nat.log2_eq_log_two]; exact (Nat.log_le_clog 2 y).trans (Nat.clog_mono_right 2 (Nat.le_succ y))
    omega
  have hxMax : (Countdown.run maxScanDone maxScanStep (S.t * S.m)
      ((S.t * S.m, 0, 0, 21 + 2 * S.n + 3 * S.m), raw)).1.2.2.1 = S.xMaxNum :=
    sketchPreprocess_xMax_eq S
  have hdMax : (Countdown.run maxScanDone maxScanStep (S.t * S.n)
      ((S.t * S.n, 0, 0, 22 + 2 * S.n + 3 * S.m + 2 * (S.t * S.m)), raw)).1.2.2.1 = S.dMaxNum :=
    sketchPreprocess_dMax_eq S hV
  have hraw_eq : raw = Formalgo.Code.encode (Value := ℕ) S.sections := rfl
  -- Stage 1 value and cost on `raw`:
  have hSt1_c : skPreStage1Reg.plan.cost raw ≤
      (6 * S.n + 4) + (3 * (S.t * S.m) + 1) + (3 * (S.t * S.n) + 1) + 4 := by
    have h := skPreStage1Reg_cost raw
    dsimp only at h
    rw [hraw_eq, hhdr.1, hhdr.2.1, hhdr.2.2.1] at h
    exact h
  have hSt1_v : skPreStage1Fn raw =
      (10 * S.n * S.n, (S.xMaxNum, S.dMaxNum, raw, (List.range S.n).map (piColWord raw))) := by
    unfold skPreStage1Fn
    dsimp only
    rw [hraw_eq] at hxMax hdMax ⊢
    rw [hhdr.1, hhdr.2.1, hhdr.2.2.1, hxMax, hdMax]
  -- Stage 2 cost and value on Stage 1 output:
  have hS_rew : 2 + S.n + S.m + S.t + S.D_π + S.σNum + S.σDen + S.ε₀Num + S.ε₀Den +
      S.κNum + S.κDen + S.ηNum + S.ηDen + S.D_x + S.D_d + S.D_ζ + S.xMaxNum + S.dMaxNum = S.R := rfl
  have hP_b : max 1 ((S.ηNum * S.t + 2 * S.ηDen - 1) / (2 * S.ηDen)) = P.b := rfl
  have hP_Dq : 2000 * S.n * S.D_ζ = P.D_q := rfl
  have hP_DY : max (64 * (Nat.clog 2 (8000 * P.b * S.n * S.D_ζ) + 2 + 1) *
        (100 * S.D_ζ * S.D_ζ * (Nat.clog 2 (10 * S.n * S.n) + (a + 2) * Nat.clog 2 S.R + 4)) *
        (1000 * P.b * S.n * S.D_ζ))
      (2 * (P.b * (Nat.clog 2 (8000 * P.b * S.n * S.D_ζ) + 2) *
        (100 * S.D_ζ * S.D_ζ * (Nat.clog 2 (10 * S.n * S.n) + (a + 2) * Nat.clog 2 S.R + 4)) * S.t) +
        S.R + 2) = P.D_Y := by
    simp only [P, mkSketchParams, SketchInstance.numSegs, sq, Nat.mul_assoc]
  have hP_yCap : 10 * S.D_π * P.D_Y + 2 = P.yCap := rfl
  have hP_sddDM : S.D_π * S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d = S.sddDM := rfl
  have hSt2_c : (skPreStage2Reg a).plan.cost
      (10 * S.n * S.n, (S.xMaxNum, S.dMaxNum, raw, (List.range S.n).map (piColWord raw))) ≤
      (3 * (6 * L) + 10) + (3 * (2 * L) + 10) + (a + 4) + (3 * (30 * L) + 10) + 4 := by
    have h := skPreStage2Reg_cost a (10 * S.n * S.n) S.xMaxNum S.dMaxNum raw
      ((List.range S.n).map (piColWord raw))
    dsimp only at h
    rw [hraw_eq] at h ⊢
    simp only [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2.1,
      hhdr.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.1,
      hhdr.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hhdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      skNatMax_eq, hS_rew, hP_b] at h
    have h1 := hcl_c (10 * S.n * S.n)
    have h2 := hcl_c S.R
    have h3 := hcl_c (8000 * P.b * S.n * S.D_ζ)
    omega
  have hSt2_v : skPreStage2Fn a
      (10 * S.n * S.n, (S.xMaxNum, S.dMaxNum, raw, (List.range S.n).map (piColWord raw))) =
      (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2,
       (((((S.n, S.m, S.t), (S.D_π, S.D_ζ, P.b)) : SkHead),
         (((P.k_JL, P.d_Tay, P.D_q), (P.D_Y, P.yCap, (S.t + 1) * P.yCap + 2)) : SkGrid),
         (((S.ηNum, S.ηDen, S.sddDM),
           (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d,
            S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x,
            S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)) : SkScale),
         (S.xMaxNum, S.dMaxNum, P.D_seg_inv)),
        (raw, (List.range S.n).map (piColWord raw)))) := by
    unfold skPreStage2Fn
    dsimp only
    rw [hraw_eq]
    simp only [hhdr.1, hhdr.2.1, hhdr.2.2.1, hhdr.2.2.2.1, hhdr.2.2.2.2.1, hhdr.2.2.2.2.2.1,
      hhdr.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.1,
      hhdr.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hhdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hhdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      skNatMax_eq, hS_rew, hP_b, hP_Dq, hP_DY, hP_yCap, hP_sddDM]
    have hPk : 100 * S.D_ζ * S.D_ζ * (Nat.clog 2 (10 * S.n * S.n) + (a + 2) * Nat.clog 2 S.R + 4) =
        P.k_JL := by simp only [P, mkSketchParams, sq, Nat.mul_assoc]
    have hPd : Nat.clog 2 (8000 * P.b * S.n * S.D_ζ) + 2 = P.d_Tay := rfl
    have hPds : 1000 * P.b * S.n * S.D_ζ = P.D_seg_inv := rfl
    rw [hPk, hPd, hPds]
  -- Stage 3 cost on Stage 2 output:
  have hSt3_c : (skPreStage3Reg C_tS d_tS).plan.cost
      (skPreStage2Fn a
        (10 * S.n * S.n, (S.xMaxNum, S.dMaxNum, raw, (List.range S.n).map (piColWord raw)))) ≤
      (3 * ((4 * a + 500) * L) + 10) + (3 * ((4 * a + 200) * L) + 10) +
      (2 * d_tS + 10) + (C_tS + 2) + (6 * S.n + 5) + (S.n * (360 * L + 60 + 2) + 1) + 10 := by
    rw [hSt2_v]
    have h := skPreStage3Reg_cost C_tS d_tS
      (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2)
      ((S.n, S.m, S.t), (S.D_π, S.D_ζ, P.b))
      ((P.k_JL, P.d_Tay, P.D_q), (P.D_Y, P.yCap, (S.t + 1) * P.yCap + 2))
      ((S.ηNum, S.ηDen, S.sddDM),
       (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d,
        S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x,
        S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d))
      (S.xMaxNum, S.dMaxNum, P.D_seg_inv) raw ((List.range S.n).map (piColWord raw))
    dsimp only at h
    have h4 := hcl_c (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2)
    have h5 := hcl_c (sketchSDDRBound S.n S.m S.D_π S.sddDM
      (S.σNum * S.κNum * S.ε₀Den * S.D_x * S.D_d)
      (S.D_π * S.σNum * S.ε₀Num * S.κDen * S.D_x)
      (S.D_π * S.σDen * S.κNum * S.ε₀Den * S.D_d)
      S.xMaxNum S.dMaxNum P.D_Y P.yCap
      (2 * Nat.clog 2 (2 * S.n * (2 * S.D_π * S.D_π * P.yCap + 1) * S.sddDM * P.D_Y + 2) + 2))
    omega
  -- Combine all 3 stages cleanly!
  have hsum_terms :
      ((6 * S.n + 4) + (3 * (S.t * S.m) + 1) + (3 * (S.t * S.n) + 1) + 4) +
      ((3 * (6 * L) + 10) + (3 * (2 * L) + 10) + (a + 4) + (3 * (30 * L) + 10) + 4) +
      ((3 * ((4 * a + 500) * L) + 10) + (3 * ((4 * a + 200) * L) + 10) +
       (2 * d_tS + 10) + (C_tS + 2) + (6 * S.n + 5) + (S.n * (360 * L + 60 + 2) + 1) + 10) ≤
      (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * (S.n + S.m + 1) * (S.t + 1) * L ^ 2 := by
    set B := (S.n + S.m + 1) * (S.t + 1) * L ^ 2
    have hL2 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right L hL1
    have h1L : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL1
    have h1n : 1 ≤ S.n + S.m + 1 := by omega
    have h1t : 1 ≤ S.t + 1 := by omega
    have htm : S.t * S.m + S.t * S.n ≤ B := by
      have h1 : S.t * S.m + S.t * S.n ≤ (S.n + S.m + 1) * (S.t + 1) := by nlinarith only
      exact h1.trans (Nat.le_mul_of_pos_right _ h1L)
    have hnL : S.n * L ≤ B := by
      calc S.n * L ≤ (S.n + S.m + 1) * L := Nat.mul_le_mul_right L (by omega)
        _ ≤ ((S.n + S.m + 1) * (S.t + 1)) * L ^ 2 :=
            Nat.mul_le_mul (Nat.le_mul_of_pos_right _ h1t) hL2
    have hL_tot : L ≤ B := by
      calc L = 1 * L := (Nat.one_mul _).symm
        _ ≤ ((S.n + S.m + 1) * (S.t + 1)) * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1n h1t) hL2
    have h1_tot : 1 ≤ B := hL1.trans hL_tot
    have hnm_tot : S.n + S.m + 1 ≤ B := by
      calc S.n + S.m + 1 = (S.n + S.m + 1) * 1 * 1 := by ring
        _ ≤ (S.n + S.m + 1) * (S.t + 1) * L ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1t) h1L
    have haL_tot : a * L ≤ a * B := Nat.mul_le_mul_left a hL_tot
    have ha_tot : a ≤ a * B := Nat.le_mul_of_pos_right a h1_tot
    have hd_tot : d_tS ≤ d_tS * B := Nat.le_mul_of_pos_right d_tS h1_tot
    have hC_tot : C_tS ≤ C_tS * B := Nat.le_mul_of_pos_right C_tS h1_tot
    have hlin :
        ((6 * S.n + 4) + (3 * (S.t * S.m) + 1) + (3 * (S.t * S.n) + 1) + 4) +
        ((3 * (6 * L) + 10) + (3 * (2 * L) + 10) + (a + 4) + (3 * (30 * L) + 10) + 4) +
        ((3 * ((4 * a + 500) * L) + 10) + (3 * ((4 * a + 200) * L) + 10) +
         (2 * d_tS + 10) + (C_tS + 2) + (6 * S.n + 5) + (S.n * (360 * L + 60 + 2) + 1) + 10) =
        74 * S.n + 3 * (S.t * S.m + S.t * S.n) + 2214 * L + a + 24 * (a * L) +
        2 * d_tS + C_tS + 360 * (S.n * L) + 96 := by ring
    have hrhs : (500 * (a + 12) + 20 * d_tS + C_tS + 1000) * (S.n + S.m + 1) * (S.t + 1) * L ^ 2 =
        500 * (a * B) + 20 * (d_tS * B) + C_tS * B + 7000 * B := by
      dsimp only [B]; ring
    rw [hlin, hrhs]
    omega
  have htot_c : (sketchPreprocessRegion a C_tS d_tS).plan.cost raw =
      skPreStage1Reg.plan.cost raw +
      (skPreStage2Reg a).plan.cost (skPreStage1Fn raw) +
      (skPreStage3Reg C_tS d_tS).plan.cost (skPreStage2Fn a (skPreStage1Fn raw)) := by
    dsimp only [sketchPreprocessRegion, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  rw [htot_c, hSt1_v]
  omega

private theorem sketchInitY_clog_arith (a R L n k D_π D_Y : ℕ)
    (hR2 : 2 ≤ R) (hL_def : L = Nat.clog 2 R + 1)
    (hn : n ≤ R + 2) (hDπ : D_π ≤ R + 2)
    (hkR : k ≤ (100 * (a + 12)) * (R + 2) ^ 3)
    (hDY : D_Y ≤ (400000000 * (a + 12)) * (R + 2) ^ 8) :
    let M_init := (n * k + 1) * D_π * D_Y
    Nat.clog 2 ((n * k) * D_π * ((n * k + 1) * D_π * M_init) ^ 2 + 2) ≤
      (20 * (a + 12) + 200) * L := by
  intro M_init
  have hL1 : 1 ≤ L := by omega
  have hRle : R + 2 ≤ 2 ^ L := by
    rw [hL_def, pow_succ']; have := Nat.le_pow_clog (by decide : 1 < 2) R; omega
  have hpow_R : ∀ e : ℕ, (R + 2) ^ e ≤ 2 ^ (e * L) := fun e => by
    calc (R + 2) ^ e ≤ (2 ^ L) ^ e := Nat.pow_le_pow_left hRle e
      _ = 2 ^ (L * e) := (pow_mul 2 L e).symm
      _ = 2 ^ (e * L) := congrArg (2 ^ ·) (Nat.mul_comm L e)
  have hmul_pow : ∀ {x y p q : ℕ}, x ≤ 2 ^ p → y ≤ 2 ^ q → x * y ≤ 2 ^ (p + q) :=
    fun hx hy => (Nat.mul_le_mul hx hy).trans (by rw [pow_add])
  have h100 : 100 * (a + 12) ≤ 2 ^ (7 + (a + 12)) :=
    hmul_pow (by decide : 100 ≤ 2 ^ 7) (Nat.le_of_lt Nat.lt_two_pow_self)
  have h400 : 400000000 * (a + 12) ≤ 2 ^ (29 + (a + 12)) := by
    have h400c : 400000000 ≤ 2 ^ 29 := by norm_num
    exact hmul_pow h400c (Nat.le_of_lt Nat.lt_two_pow_self)
  have hk2 : k ≤ 2 ^ (7 + (a + 12) + 3 * L) :=
    hkR.trans (hmul_pow h100 (hpow_R 3))
  have hn2 : n ≤ 2 ^ L := hn.trans hRle
  have hDπ2 : D_π ≤ 2 ^ L := hDπ.trans hRle
  have hnk2 : n * k ≤ 2 ^ (L + (7 + (a + 12) + 3 * L)) := hmul_pow hn2 hk2
  have hnk1_2 : n * k + 1 ≤ 2 ^ (1 + (L + (7 + (a + 12) + 3 * L))) := by
    have h1 : 1 ≤ 2 ^ (L + (7 + (a + 12) + 3 * L)) := Nat.one_le_pow _ _ (by decide)
    rw [pow_add, pow_one]; omega
  have hDY2 : D_Y ≤ 2 ^ (29 + (a + 12) + 8 * L) :=
    hDY.trans (hmul_pow h400 (hpow_R 8))
  have hM2 : M_init ≤ 2 ^ ((1 + (L + (7 + (a + 12) + 3 * L)) + L) + (29 + (a + 12) + 8 * L)) :=
    hmul_pow (hmul_pow hnk1_2 hDπ2) hDY2
  have hbase2 : (n * k + 1) * D_π * M_init ≤
      2 ^ ((1 + (L + (7 + (a + 12) + 3 * L)) + L) +
        ((1 + (L + (7 + (a + 12) + 3 * L)) + L) + (29 + (a + 12) + 8 * L))) :=
    hmul_pow (hmul_pow hnk1_2 hDπ2) hM2
  set E := (1 + (L + (7 + (a + 12) + 3 * L)) + L) +
    ((1 + (L + (7 + (a + 12) + 3 * L)) + L) + (29 + (a + 12) + 8 * L))
  have hsq2 : ((n * k + 1) * D_π * M_init) ^ 2 ≤ 2 ^ (E * 2) :=
    (Nat.pow_le_pow_left hbase2 2).trans (by rw [← pow_mul])
  have hmain : (n * k) * D_π * ((n * k + 1) * D_π * M_init) ^ 2 ≤
      2 ^ ((L + (7 + (a + 12) + 3 * L) + L) + E * 2) :=
    hmul_pow (hmul_pow hnk2 hDπ2) hsq2
  have htot2 : (n * k) * D_π * ((n * k + 1) * D_π * M_init) ^ 2 + 2 ≤
      2 ^ (1 + ((L + (7 + (a + 12) + 3 * L) + L) + E * 2)) := by
    have h2 : 2 ≤ 2 ^ ((L + (7 + (a + 12) + 3 * L) + L) + E * 2) :=
      (show 2 = 2 ^ 1 from rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add, pow_one]; omega
  have hcl := (Nat.clog_mono_right 2 htot2).trans (by rw [Nat.clog_pow _ _ (by decide)])
  have hE_eq : 1 + ((L + (7 + (a + 12) + 3 * L) + L) + E * 2) = 98 + 7 * (a + 12) + 41 * L := by
    dsimp only [E]; omega
  rw [hE_eq] at hcl
  have haL : a + 12 ≤ (a + 12) * L := Nat.le_mul_of_pos_right _ hL1
  have h1L : 1 ≤ L := hL1
  have hfac : (20 * (a + 12) + 200) * L = 20 * ((a + 12) * L) + 200 * L := by ring
  rw [hfac]; omega

private theorem sketchInitY_clog_bound (a C_tS d_tS : ℕ) (x : SketchInput) :
    let S := x.1; let P := mkSketchParams a S; let L := logScale x
    let M_init := (S.n * P.k_JL + 1) * S.D_π * P.D_Y
    Nat.clog 2 ((S.n * P.k_JL) * S.D_π * ((S.n * P.k_JL + 1) * S.D_π * M_init) ^ 2 + 2) ≤
      (20 * (a + 12) + 200) * L := by
  intro S P L M_init
  have hV : S.Valid := x.2
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hL_le_R : L ≤ S.R + 2 := by have := nat_clog_two_le_self S.R; change Nat.clog 2 S.R + 1 ≤ _; omega
  have hkR : P.k_JL ≤ (100 * (a + 12)) * (S.R + 2) ^ 3 := by
    have h1 : S.D_ζ ^ 2 ≤ (S.R + 2) ^ 2 := Nat.pow_le_pow_left (by unfold SketchInstance.R; omega) 2
    calc P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hpb.2.1
      _ ≤ (100 * (a + 12)) * (S.R + 2) ^ 2 * (S.R + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hL_le_R
      _ = (100 * (a + 12)) * (S.R + 2) ^ 3 := by ring
  exact sketchInitY_clog_arith a S.R L S.n P.k_JL S.D_π P.D_Y hV.R_ge_two rfl
    (by unfold SketchInstance.R; omega) (by unfold SketchInstance.R; omega) hkR hpb.2.2.2.2.2.1

-- Cost bound of `sketchInitYRegion`.
theorem sketchInitYRegion_cost (a C_tS d_tS : ℕ) (x : SketchInput)
    (prep : SketchPreproc) (hprep : SketchPreprocSpec a C_tS d_tS x.1 prep) (xs : List ℕ) :
    let S := x.1; let P := mkSketchParams a S; let L := logScale x
    sketchInitYRegion.plan.cost (prep, xs) ≤
      (6000 * (a + 12) + 5000) * (S.n + 1) * S.D_ζ ^ 2 * L ^ 2 := by
  intro S P L
  have hV : S.Valid := x.2
  have hL_def : L = Nat.clog 2 S.R + 1 := rfl
  have hL1 : 1 ≤ L := by omega
  have hpb := sketchParams_poly_bounds a C_tS d_tS x
  dsimp only at hpb
  have hk_pb : P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hpb.2.1
  have hz := zeroNatListRegion_cost P.k_JL
  -- Bound max entry of `rPos`, `rNeg` by `M_init := (S.n * P.k_JL + 1) * S.D_π * P.D_Y`!
  have hpiB : ∀ w ∈ prep.2.2.1, w ≤ S.D_π := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hw
    have hvlt : v < S.n := by rw [← hprep.piL_len]; exact hv
    have hget : prep.2.2.1[v]'hv = S.piNum ⟨v, hvlt⟩ := by
      rw [← List.getD_eq_getElem _ 0 hv]; exact hprep.piL_get ⟨v, hvlt⟩
    rw [hget, ← hV.piNum_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨v, hvlt⟩ : Fin S.n))
  have hqB : ∀ w ∈ prep.2.2.2, w ≤ P.D_q * S.D_π := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hw
    have hvlt : v < S.n := by rw [← hprep.qL_len]; exact hv
    have hget : prep.2.2.2[v]'hv = approxInvSqrtPiNum S.D_π (S.piNum ⟨v, hvlt⟩) P.D_q := by
      rw [← List.getD_eq_getElem _ 0 hv]; exact hprep.qL_get ⟨v, hvlt⟩
    rw [hget]; exact approxInvSqrtPi_cap_nonbinding (hV.piNum_pos ⟨v, hvlt⟩)
  have him_ub : ∀ (rem idx : ℕ) (mp mn : List ℕ) (B : ℕ),
      (∀ w ∈ mp, w ≤ B) → (∀ w ∈ mn, w ≤ B) →
      let fin := Countdown.run initMeanDone initMeanStep rem
        ((rem, idx, S.n, P.k_JL), (mp, mn), (prep.2.2.1, prep.2.2.2, xs))
      (∀ w ∈ fin.2.1.1, w ≤ B + rem * (S.D_π * (P.D_q * S.D_π))) ∧
      (∀ w ∈ fin.2.1.2, w ≤ B + rem * (S.D_π * (P.D_q * S.D_π))) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h1 h2; simp [Countdown.run]; exact ⟨h1, h2⟩
    | succ rem ih =>
      intro idx mp mn B h1 h2
      simp only [Countdown.run, initMeanDone, ↓reduceIte, initMeanStep]
      have hpi_le : prep.2.2.1.getD (idx / P.k_JL) 0 ≤ S.D_π := by
        by_cases h : idx / P.k_JL < prep.2.2.1.length
        · rw [List.getD_eq_getElem _ _ h]; exact hpiB _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have hq_le : prep.2.2.2.getD (idx / P.k_JL) 0 ≤ P.D_q * S.D_π := by
        by_cases h : idx / P.k_JL < prep.2.2.2.length
        · rw [List.getD_eq_getElem _ _ h]; exact hqB _ (List.getElem_mem h)
        · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
      have ht_le : prep.2.2.1.getD (idx / P.k_JL) 0 * prep.2.2.2.getD (idx / P.k_JL) 0 ≤
          S.D_π * (P.D_q * S.D_π) := Nat.mul_le_mul hpi_le hq_le
      have hring : B + S.D_π * (P.D_q * S.D_π) + rem * (S.D_π * (P.D_q * S.D_π)) =
          B + (rem + 1) * (S.D_π * (P.D_q * S.D_π)) := by ring
      split_ifs
      · have hmp_le : mp.getD (idx % P.k_JL) 0 ≤ B := by
          by_cases h : idx % P.k_JL < mp.length
          · rw [List.getD_eq_getElem _ _ h]; exact h1 _ (List.getElem_mem h)
          · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
        have hsetP : ∀ w ∈ mp.set (idx % P.k_JL)
            (mp.getD (idx % P.k_JL) 0 + prep.2.2.1.getD (idx / P.k_JL) 0 * prep.2.2.2.getD (idx / P.k_JL) 0),
            w ≤ B + S.D_π * (P.D_q * S.D_π) :=
          list_mem_set_le (fun w hm => (h1 w hm).trans (Nat.le_add_right _ _)) (by omega)
        have hih := ih (idx + 1) _ mn (B + S.D_π * (P.D_q * S.D_π)) hsetP
          (fun w hw => (h2 w hw).trans (Nat.le_add_right _ _))
        rw [hring] at hih; exact hih
      · have hmn_le : mn.getD (idx % P.k_JL) 0 ≤ B := by
          by_cases h : idx % P.k_JL < mn.length
          · rw [List.getD_eq_getElem _ _ h]; exact h2 _ (List.getElem_mem h)
          · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
        have hsetN : ∀ w ∈ mn.set (idx % P.k_JL)
            (mn.getD (idx % P.k_JL) 0 + prep.2.2.1.getD (idx / P.k_JL) 0 * prep.2.2.2.getD (idx / P.k_JL) 0),
            w ≤ B + S.D_π * (P.D_q * S.D_π) :=
          list_mem_set_le (fun w hm => (h2 w hm).trans (Nat.le_add_right _ _)) (by omega)
        have hih := ih (idx + 1) mp _ (B + S.D_π * (P.D_q * S.D_π))
          (fun w hw => (h1 w hw).trans (Nat.le_add_right _ _)) hsetN
        rw [hring] at hih; exact hih
  set im := Countdown.run initMeanDone initMeanStep (S.n * P.k_JL)
    ((S.n * P.k_JL, 0, S.n, P.k_JL), (List.replicate P.k_JL 0, List.replicate P.k_JL 0),
     (prep.2.2.1, prep.2.2.2, xs))
  have him0 := him_ub (S.n * P.k_JL) 0 (List.replicate P.k_JL 0) (List.replicate P.k_JL 0) 0
    (fun w hw => by simp [List.mem_replicate] at hw; omega)
    (fun w hw => by simp [List.mem_replicate] at hw; omega)
  simp only [Nat.zero_add] at him0
  set M_init := (S.n * P.k_JL + 1) * S.D_π * P.D_Y
  have hDq_pos : 0 < P.D_q := by
    change 0 < 2000 * S.n * S.D_ζ
    have h1 := hV.n_ge2; have h2 := hV.D_ζ_ge4; nlinarith only [h1, h2]
  have hDπDq_pos : 0 < S.D_π * P.D_q := Nat.mul_pos hV.D_π_pos hDq_pos
  have hr_ub : ∀ idx,
      initTabPosWord ((S.n, P.k_JL, S.D_π, P.D_q, P.D_Y, P.yCap), (prep.2.2.2, im.2.1.1, im.2.1.2, xs)) idx ≤ M_init ∧
      initTabNegWord ((S.n, P.k_JL, S.D_π, P.D_q, P.D_Y, P.yCap), (prep.2.2.2, im.2.1.1, im.2.1.2, xs)) idx ≤ M_init := by
    intro idx
    have hq_le : prep.2.2.2.getD (idx / P.k_JL) 0 ≤ P.D_q * S.D_π := by
      by_cases h : idx / P.k_JL < prep.2.2.2.length
      · rw [List.getD_eq_getElem _ _ h]; exact hqB _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hmp_le : im.2.1.1.getD (idx % P.k_JL) 0 ≤ (S.n * P.k_JL) * (S.D_π * (P.D_q * S.D_π)) := by
      by_cases h : idx % P.k_JL < im.2.1.1.length
      · rw [List.getD_eq_getElem _ _ h]; exact him0.1 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hmn_le : im.2.1.2.getD (idx % P.k_JL) 0 ≤ (S.n * P.k_JL) * (S.D_π * (P.D_q * S.D_π)) := by
      by_cases h : idx % P.k_JL < im.2.1.2.length
      · rw [List.getD_eq_getElem _ _ h]; exact him0.2 _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    have hnum_le : ∀ a b, a ≤ P.D_q * S.D_π * S.D_π → b ≤ (S.n * P.k_JL) * (S.D_π * (P.D_q * S.D_π)) →
        ((a + b) * P.D_Y) / (S.D_π * P.D_q) ≤ M_init := by
      intro a b ha hb
      apply Nat.div_le_of_le_mul
      have hsum : a + b ≤ (S.n * P.k_JL + 1) * (S.D_π * P.D_q * S.D_π) := by nlinarith only [ha, hb]
      calc (a + b) * P.D_Y ≤ (S.n * P.k_JL + 1) * (S.D_π * P.D_q * S.D_π) * P.D_Y :=
            Nat.mul_le_mul_right _ hsum
        _ = (S.D_π * P.D_q) * M_init := by dsimp [M_init]; ring
    unfold initTabPosWord initTabNegWord; dsimp only
    constructor
    · refine (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans ?_
      apply hnum_le _ _ _ hmn_le; split_ifs
      · exact Nat.mul_le_mul_right _ hq_le
      · exact Nat.zero_le _
    · refine (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans ?_
      apply hnum_le _ _ _ hmp_le; split_ifs
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul_right _ hq_le
  set rPos := (List.range (S.n * P.k_JL)).map
    (initTabPosWord ((S.n, P.k_JL, S.D_π, P.D_q, P.D_Y, P.yCap), (prep.2.2.2, im.2.1.1, im.2.1.2, xs)))
  set rNeg := (List.range (S.n * P.k_JL)).map
    (initTabNegWord ((S.n, P.k_JL, S.D_π, P.D_q, P.D_Y, P.yCap), (prep.2.2.2, im.2.1.1, im.2.1.2, xs)))
  have hnm_c := sketchNormKeepRegion_cost ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap), (prep.2.2.1, rPos, rNeg)) M_init
    (fun w hw => by simp only [rPos, List.mem_map, List.mem_range] at hw; obtain ⟨i, _, rfl⟩ := hw; exact (hr_ub i).1)
    (fun w hw => by simp only [rNeg, List.mem_map, List.mem_range] at hw; obtain ⟨i, _, rfl⟩ := hw; exact (hr_ub i).2)
    hpiB (by simp [rPos])
  dsimp only at hnm_c
  have hcl_nm : Nat.clog 2 ((S.n * P.k_JL) * S.D_π * ((S.n * P.k_JL + 1) * S.D_π * M_init) ^ 2 + 2) ≤
      (20 * (a + 12) + 200) * L := sketchInitY_clog_bound a C_tS d_tS x
  dsimp only [sketchInitYRegion, skInitStage1Reg, skInitStage2Reg,
    VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, Countdown.output, initMeanRem]
  have him_p := initMeanStep_preserves_env (S.n * P.k_JL)
    ((S.n * P.k_JL, 0, S.n, P.k_JL), (List.replicate P.k_JL 0, List.replicate P.k_JL 0),
     (prep.2.2.1, prep.2.2.2, xs))
  have hk_e : prep.1.2.1.1.1 = P.k_JL := hprep.k_eq
  have hn_e : prep.1.1.1.1 = S.n := hprep.n_eq
  have hDπ_e : prep.1.1.2.1 = S.D_π := hprep.Dπ_eq
  have hDq_e : prep.1.2.1.1.2.2 = P.D_q := hprep.Dq_eq
  have hDY_e : prep.1.2.1.2.1 = P.D_Y := hprep.DY_eq
  have hyC_e : prep.1.2.1.2.2.1 = P.yCap := hprep.yCap_eq
  rw [hk_e, hn_e, hDπ_e, hDq_e, hDY_e, hyC_e]
  rw [him_p]
  have him_c := initMeanLoopReg_cost
    ((S.n * P.k_JL, 0, S.n, P.k_JL), (List.replicate P.k_JL 0, List.replicate P.k_JL 0),
     (prep.2.2.1, prep.2.2.2, xs))
  rw [initTabPosReg_cost, initTabNegReg_cost]
  dsimp only [initTabLen] at him_c ⊢
  have hnk_le : S.n * P.k_JL ≤ (100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L := by
    have := Nat.mul_le_mul (show S.n ≤ S.n + 1 by omega) hk_pb
    calc S.n * P.k_JL ≤ (S.n + 1) * ((100 * (a + 12)) * S.D_ζ ^ 2 * L) := this
      _ = (100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L := by ring
  have hk_le' : P.k_JL ≤ (100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L := by
    have h1 : 1 ≤ S.n + 1 := by omega
    calc P.k_JL ≤ (100 * (a + 12)) * S.D_ζ ^ 2 * L := hk_pb
      _ = 1 * ((100 * (a + 12)) * S.D_ζ ^ 2 * L) := (Nat.one_mul _).symm
      _ ≤ (S.n + 1) * ((100 * (a + 12)) * S.D_ζ ^ 2 * L) := Nat.mul_le_mul_right _ h1
      _ = (100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L := by ring
  have hL_le_L2 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right L hL1
  have hDζ1 : 1 ≤ S.D_ζ ^ 2 := by have h4 := hV.D_ζ_ge4; nlinarith only [h4]
  have h1_le : L ≤ (S.n + 1) * S.D_ζ ^ 2 * L ^ 2 := by
    have hSn1 : 1 ≤ S.n + 1 := by omega
    have hprod1 : 1 ≤ (S.n + 1) * S.D_ζ ^ 2 := by
      calc 1 = 1 * 1 := rfl
        _ ≤ (S.n + 1) * S.D_ζ ^ 2 := Nat.mul_le_mul hSn1 hDζ1
    calc L = 1 * L := (Nat.one_mul _).symm
      _ ≤ ((S.n + 1) * S.D_ζ ^ 2) * L ^ 2 := Nat.mul_le_mul hprod1 hL_le_L2
  have h1_le2 : 1 ≤ (S.n + 1) * S.D_ζ ^ 2 * L ^ 2 := hL1.trans h1_le
  have hnk_L2 : (S.n + 1) * S.D_ζ ^ 2 * L ≤ (S.n + 1) * S.D_ζ ^ 2 * L ^ 2 :=
    Nat.mul_le_mul_left _ hL_le_L2
  have hnm_c' : sketchNormKeepRegion.plan.cost ((S.n, P.k_JL, S.D_π, P.D_Y, P.yCap), (prep.2.2.1, rPos, rNeg)) ≤
      20 * (S.n * P.k_JL) + 12 * P.k_JL + 12 * ((20 * (a + 12) + 200) * L) + 80 := by
    omega
  dsimp only [rPos, rNeg, im] at hnm_c'
  have ha_L : (a + 12) * L ≤ (a + 12) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) := Nat.mul_le_mul_left _ h1_le
  have ha_nkL : (100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L ≤
      (100 * (a + 12)) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) := by
    calc (100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L
        = (100 * (a + 12)) * ((S.n + 1) * S.D_ζ ^ 2 * L) := by ring
      _ ≤ (100 * (a + 12)) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) := Nat.mul_le_mul_left _ hnk_L2
  have hrhs_eq : (6000 * (a + 12) + 5000) * (S.n + 1) * S.D_ζ ^ 2 * L ^ 2 =
      (6000 * (a + 12) + 5000) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) := by ring
  rw [hrhs_eq]
  have h1_a : 100 * (a + 12) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) =
      100 * ((a + 12) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2)) := by ring
  have h6000_a : (6000 * (a + 12) + 5000) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) =
      6000 * ((a + 12) * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2)) + 5000 * ((S.n + 1) * S.D_ζ ^ 2 * L ^ 2) := by ring
  have hcomb : 35 * (S.n * P.k_JL) + 24 * P.k_JL ≤
      35 * ((100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L) := by
    calc 35 * (S.n * P.k_JL) + 24 * P.k_JL
        = (35 * S.n + 24) * P.k_JL := by ring
      _ ≤ (35 * (S.n + 1)) * ((100 * (a + 12)) * S.D_ζ ^ 2 * L) :=
          Nat.mul_le_mul (by omega) hk_pb
      _ = 35 * ((100 * (a + 12)) * (S.n + 1) * S.D_ζ ^ 2 * L) := by ring
  have hexp : 12 * ((20 * (a + 12) + 200) * L) = 240 * ((a + 12) * L) + 2400 * L := by ring
  rw [hexp] at hnm_c'
  rw [h1_a] at ha_nkL
  rw [h6000_a]
  omega

-- Cost bound of `sketchPackRegion`.
theorem sketchPackRegion_cost (s : SegState) :
    let n := s.2.2.1.1.1.1.1; let k := s.2.2.1.1.2.1.1.1
    sketchPackRegion.plan.cost s ≤ 30 * (n * k) + 15 * k + 100 := by
  intro n k
  have hz1 := zeroNatListRegion_cost k
  have hz2 := zeroNatListRegion_cost 1
  have hzp2 := zipPairsRegion_cost ((List.replicate 1 0).set 0 k, List.replicate 1 0)
  rw [List.length_set, List.length_replicate] at hzp2
  have he0 := skEmptyPairsRegion_cost 0
  dsimp only [sketchPackRegion, skPackOkRegion, skPackFailRegion, skPackMeanReg, skPackPairsReg,
    skPackWrapReg, VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.first_cost, VerifiedRegion.action_cost, Countdown.output, matMeanRem]
  dsimp only [n, k] at hz1 hz2 hzp2 ⊢
  split_ifs
  · set mm := Countdown.run matMeanDone matMeanStep (s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1)
      ((s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1, 0, s.2.2.1.1.2.1.1.1),
       (List.replicate s.2.2.1.1.2.1.1.1 0, List.replicate s.2.2.1.1.2.1.1.1 0),
       (s.2.2.1.2.2.1, s.2.1.1, s.2.1.2))
    set pIn : PackIn := ((s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1, s.2.2.1.1.2.1.1.1,
      s.2.2.1.1.1.2.1, 0), (s.2.1.1, s.2.1.2, mm.2.1.1, mm.2.1.2))
    have hm := matMeanLoopReg_cost
      ((n * k, 0, k), (List.replicate k 0, List.replicate k 0), (s.2.2.1.2.2.1, s.2.1.1, s.2.1.2))
    rw [packPosTabReg_cost, packNegTabReg_cost]
    dsimp only [n, k, packLen] at hm ⊢
    have hzp1 := zipPairsRegion_cost
      ((List.range (s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1)).map (packPosWord pIn),
       (List.range (s.2.2.1.1.1.1.1 * s.2.2.1.1.2.1.1.1)).map (packNegWord pIn))
    simp only [List.length_map, List.length_range] at hzp1
    dsimp only [pIn, mm] at hzp1 ⊢
    omega
  · omega

end BlockFlow.Word.DirectedSpectral
