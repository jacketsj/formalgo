import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCostCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DegreeSignRoundRisk
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DegreeSignGeometric
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH

set_option linter.all false

/-!
# Parameter-Free Compiled Word-RAM Spectral Degree-Sign Cut (`DegreeSignUnifiedCut.lean`)

Provides a compiled, parameter-free genuine `Õ(n + m)` Monte Carlo Word-RAM algorithm
`tSpectralDegreeSignCut : SolvesNearLinearMC UnifiedVertexCutInput ...` (and its reusable
compiled core region `spectralDegreeSignCoreRegion`) taking ONLY `(n, m, U, delta, tail, head)`
and eliminating the global `√(log m)` factor across:

1. **3D ball graphs (`IsBallGraph 3 Γ`):**
   `O((2m + n)^{1/3} · n^{1/3} · √(log(8 (2m + n) / n)) + n δ)` (ZERO `√(log m)`!).
2. **Unconditional 3D mixed ball–sphere graphs (`IsMixedBallSphereGraph 3 Γ`, ZERO `L`!):**
   `O((2m + n)^{25/48} · n^{1/6} · √(log(8 (2m + n) / n)) + n δ)` (ZERO `√(log m)`, ZERO `L`!).
3. **Arbitrary `H`-induced-minor-free graphs (`IsInducedMinorFree H Γ`, max degree `≤ Δ`):**
   `O(√(|V(H)| + |E(H)| + 1) · log(4 max(|V(H)|, |E(H)|, 2)) · √(log(2 Δ + 2)) · √(2m + n) + n δ)`
   (ZERO `√(log m)` on bounded-degree graphs!).

## Architecture
1. Reconstructs the canonical `UnifiedVertexCutData` (`uOfRoundCore I`) and both degree-power
   vertex-cost profiles (`p = 1` via `unifiedBuildInvDegKeepReg`, `p = 2/3` via
   `unifiedBuildDegTwoThirdsKeepReg`) in `O(n log n + m)` Word-RAM steps.
2. Computes exact rational squared edge lengths `sq_e = ‖f_scaled(u) - f_scaled(v)‖₂²` from the
   solved embedding in `O(m · k)` Word-RAM steps (`dsEdgeSqReg`).
3. Extracts exact rational dual potentials `φ` via `dualCertSolverRegion` (`Õ(n + m)`), computes
   exact vertex duals `yV(v) = max_{e : head e = v} (sq_e - φ(tail e) + φ(v))_+` in `O(n + m)`
   steps (`dsYVLoopReg`), and computes exact integer-sqrt rational vertex lengths
   `ℓ(v) = (Nat.sqrt (4 D_L² yV(v) + 1) + 1) / D_L` in `O(n log R)` steps (`dsEllVLoopReg`).
4. Rounds `(f, ℓ)` via `degreeRoundCoreRegion` (`Õ((n + m) · k)`), converts the 3-way vertex
   separator `(A, B, S)` into a balanced 2-way vertex cut `C` (`dsSepToCutReg`, `O(n)`), and picks
   the smaller balanced cut across both degree-power sub-branches via `unifiedEvalCutKeepReg` +
   `unifiedPickBetterCutReg`.
5. Lifts `spectralDegreeSignCoreRegion` into `tUnifiedVertexCut_of_dualRound` to obtain
   `tSpectralDegreeSignCut`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Program BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Program.RefineRegion.StageBounds
open BlockFlow.Word.Applications.Multi

/-! ## Section 1: Canonical `UnifiedVertexCutData` Reconstruction & Tape-Fraction Helpers -/

/-- Reconstruct a valid `UnifiedVertexCutData` from any `RoundCoreData`, using
`U := max 3 (I.d.U / I.d.n)` and `delta := 1`. Whenever `I.d` is `u.toInvDegCutData` or
`u.toDegTwoThirdsCutData` (for valid `u`), `(uOfRoundCore I).K = u.K` and both reconstructed
degree-power capacity vectors match `u` identically. -/
def uOfRoundCore (I : RoundCoreData) : UnifiedVertexCutData where
  n := I.d.n
  m := I.d.m
  U := max 3 (I.d.U / I.d.n)
  delta := 1
  tail := I.d.tail
  head := I.d.head

theorem uOfRoundCore_valid {I : RoundCoreData} (hI : I.Valid) : (uOfRoundCore I).Valid where
  n_ge_two := hI.d_valid.n_ge_two
  U_pos := by dsimp only [uOfRoundCore]; omega
  delta_pos := by dsimp only [uOfRoundCore]; omega
  delta_le := by dsimp only [uOfRoundCore]; omega

theorem uOfRoundCore_K_le (I : RoundCoreData) :
    (uOfRoundCore I).K ≤ I.d.U + 3 := by
  unfold uOfRoundCore UnifiedVertexCutData.K
  dsimp only
  have hdiv : I.d.U / I.d.n ≤ I.d.U := Nat.div_le_self _ _
  omega

theorem uOfRoundCore_eq_invDeg_K {u : UnifiedVertexCutData} (hu : u.Valid)
    {I : RoundCoreData} (hd : I.d = u.toInvDegCutData) :
    (uOfRoundCore I).K = u.K := by
  have hn : 0 < u.n := by have := hu.n_ge_two; omega
  have hK3 : 3 ≤ u.K := u.K_ge_three
  unfold uOfRoundCore UnifiedVertexCutData.K
  rw [hd]
  change max 3 (max 3 (u.n * u.K / u.n)) = u.K
  rw [Nat.mul_div_cancel_left _ hn]
  omega

theorem uOfRoundCore_eq_degTwoThirds_K {u : UnifiedVertexCutData} (hu : u.Valid)
    {I : RoundCoreData} (hd : I.d = u.toDegTwoThirdsCutData) :
    (uOfRoundCore I).K = u.K := by
  have hn : 0 < u.n := by have := hu.n_ge_two; omega
  have hK3 : 3 ≤ u.K := u.K_ge_three
  unfold uOfRoundCore UnifiedVertexCutData.K
  rw [hd]
  change max 3 (max 3 (u.n * u.K / u.n)) = u.K
  rw [Nat.mul_div_cancel_left _ hn]
  omega

private def dsUFlatOfRoundFlat (x : RoundCoreFlat) : UnifiedVertexCutData.UnifiedFlat :=
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1
  let U0 := U / n
  let U' := if U0 ≤ 3 then 3 else U0
  ((n, m, U', 1), (x.2.1, x.2.2.1))

private theorem dsUFlatOfRoundFlat_eq (I : RoundCoreData) :
    dsUFlatOfRoundFlat I.toFlat = (uOfRoundCore I).toFlat := by
  unfold dsUFlatOfRoundFlat uOfRoundCore UnifiedVertexCutData.toFlat RoundCoreData.toFlat
  dsimp only
  congr 1; congr 1; congr 1; congr 1
  split_ifs <;> omega

private theorem dsTapeFraction_union4 {N : ℕ} (P1 P2 P3 P4 : List Bool → Prop) :
    (tapeFraction N (fun bs => P1 bs ∨ P2 bs ∨ P3 bs ∨ P4 bs) : ℝ) ≤
      (tapeFraction N P1 : ℝ) + (tapeFraction N P2 : ℝ) +
      (tapeFraction N P3 : ℝ) + (tapeFraction N P4 : ℝ) := by
  classical
  have h2 : ∀ (A B : List Bool → Prop),
      (tapeFraction N (fun bs => A bs ∨ B bs) : ℝ) ≤
        (tapeFraction N A : ℝ) + (tapeFraction N B : ℝ) := by
    intro A B
    unfold tapeFraction
    push_cast
    have hden : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    have hsub : (Finset.univ.filter fun b : Fin N → Fin 2 =>
        A (List.map (⇑finTwoEquiv) (List.ofFn b)) ∨ B (List.map (⇑finTwoEquiv) (List.ofFn b))) ⊆
        (Finset.univ.filter fun b : Fin N → Fin 2 => A (List.map (⇑finTwoEquiv) (List.ofFn b))) ∪
        (Finset.univ.filter fun b : Fin N → Fin 2 => B (List.map (⇑finTwoEquiv) (List.ofFn b))) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hb ⊢
      exact hb
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast hcard
  have h12 := h2 P1 (fun bs => P2 bs ∨ P3 bs ∨ P4 bs)
  have h23 := h2 P2 (fun bs => P3 bs ∨ P4 bs)
  have h34 := h2 P3 P4
  linarith

private theorem dsLog2_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    x.log2 ≤ (C.log2 + 1) + d * Nat.clog 2 R := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : C ≤ 2 ^ (Nat.log 2 C + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (Nat.log 2 C + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

private theorem dsClog_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    Nat.clog 2 x + 1 ≤ (C.log2 + 3) + d * Nat.clog 2 R := by
  have hcl : Nat.clog 2 x ≤ x.log2 + 1 := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Nat.log2_eq_log_two]
      have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
      exact Nat.clog_le_of_le_pow (le_of_lt hlt)
  have hlg := dsLog2_le_poly x hx
  omega

/-! ### Reusable `0/1` Tape Slicer Region (`dsSliceBitWinReg`) -/

private def dsSliceBitWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1

private def dsSliceBitWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth dsSliceBitWork := by unfold dsSliceBitWork; infer_instance

private noncomputable def dsSliceBitWinReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, dcSliceBits z.1.1 z.1.2 z.2)) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dsSliceBitWord,
    dsSliceBitWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dsSliceBitWord)

private theorem dsSliceBits_of_bools (off len : ℕ) (bs : List Bool) (h : off + len ≤ bs.length) :
    dcSliceBits off len (bs.map fun b => if b then 1 else 0) =
      ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem (by simp [dcSliceBits]; omega)
  intro i hi1 hi2
  have hi : i < len := by simpa [dcSliceBits] using hi1
  simp only [dcSliceBits, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  cases bs[off + i] <;> simp

private theorem dsSliceBits_length (off len : ℕ) (xs : List ℕ) :
    (dcSliceBits off len xs).length = len := by simp [dcSliceBits]

private theorem dsCountdown_run_add {α : Type} (step : α → α) (a b : ℕ) (s : α) :
    Countdown.run (fun _ => 0) step (a + b) s =
      Countdown.run (fun _ => 0) step b (Countdown.run (fun _ => 0) step a s) := by
  induction a generalizing s with
  | zero => simp [Countdown.run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [Countdown.run, ↓reduceIte]
    exact ih (step s)

private theorem dsCountdown_run_succ_right {α : Type} (step : α → α) (a : ℕ) (s : α) :
    Countdown.run (fun _ => 0) step (a + 1) s = step (Countdown.run (fun _ => 0) step a s) := by
  rw [dsCountdown_run_add]
  simp [Countdown.run]

/-! ## Section 2: Compiled `O(m · k)` Squared Edge-Length Extractor (`dsEdgeSqReg`) -/

private abbrev DSEdgeSqState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
-- `((rem, e, j, acc, k, qSq, cap), (tail, head, fPos, fNeg, out))`

private def dsEdgeSqRem (s : DSEdgeSqState) : ℕ := s.1.1
private def dsEdgeSqFlag (_ : DSEdgeSqState) : ℕ := 0

private def dsEdgeSqStep (s : DSEdgeSqState) : DSEdgeSqState :=
  let rem := s.1.1; let e := s.1.2.1; let j := s.1.2.2.1; let acc := s.1.2.2.2.1
  let k := s.1.2.2.2.2.1; let qSq := s.1.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2
  let tail := s.2.1; let head := s.2.2.1; let fPos := s.2.2.2.1
  let fNeg := s.2.2.2.2.1; let out := s.2.2.2.2.2
  let u := tail.getD e 0; let v := head.getD e 0
  let a := fPos.getD (u * k + j) 0 + fNeg.getD (v * k + j) 0
  let b := fNeg.getD (u * k + j) 0 + fPos.getD (v * k + j) 0
  let d := if a ≤ b then b - a else a - b
  let acc' := acc + d * d
  let accC := if acc' ≤ cap then acc' else cap
  if j + 1 < k then
    ((rem - 1, e, j + 1, accC, k, qSq, cap), (tail, head, fPos, fNeg, out))
  else
    let prod := qSq * accC
    let valC := if prod ≤ cap then prod else cap
    ((rem - 1, e + 1, 0, 0, k, qSq, cap), (tail, head, fPos, fNeg, out.set e valC))

private noncomputable def dsEdgeSqStepReg : VerifiedRegion dsEdgeSqStep :=
  verified_moving_action(dsEdgeSqStep)
private noncomputable def dsEdgeSqProbe : CheckedProbe (Countdown.more dsEdgeSqRem dsEdgeSqFlag) :=
  compile_checked_probe(Countdown.more dsEdgeSqRem dsEdgeSqFlag)
private instance : Growth dsEdgeSqRem := by unfold dsEdgeSqRem; infer_instance

private def dsEdgeSqBound :
    IterationBound (Kernel.call dsEdgeSqStep dsEdgeSqStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧
    SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨he, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hj, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hacc, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hk, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hqSq, hcap⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨htail, h2'⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hhead, h2'⟩ := SizeOK.pair_iff.mp h2'
    obtain ⟨hfPos, h2'⟩ := SizeOK.pair_iff.mp h2'
    obtain ⟨hfNeg, hout⟩ := SizeOK.pair_iff.mp h2'
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), he.widen (by omega), hj.widen (by omega),
      hacc, hk, hqSq, hcap, htail, hhead, hfPos, hfNeg, hout⟩
  step := by
    intro m t s y _ hinv hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, hj, hacc, hk, hqSq, hcap, htail, hhead, hfPos, hfNeg, hout⟩ := hinv
    have hremv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold dsEdgeSqStep; dsimp only
    by_cases hlt : s.1.2.2.1 + 1 < s.1.2.2.2.2.1
    · rw [if_pos hlt]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), he.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), ?_, hk, hqSq, hcap, htail, hhead, hfPos, hfNeg, hout⟩
      split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
    · rw [if_neg hlt]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hqSq, hcap,
        htail, hhead, hfPos, hfNeg, SizeOK.rowSet hout ?_⟩
      split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
  fits := by
    intro m t s _ hinv
    obtain ⟨_, hrem, he, hj, hacc, hk, hqSq, hcap, htail, hhead, hfPos, hfNeg, hout⟩ := hinv
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨he.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hj.widen (by omega), SizeOK.pair_iff.mpr ⟨hacc.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hk.widen (by omega), SizeOK.pair_iff.mpr ⟨hqSq.widen (by omega),
            hcap.widen (by omega)⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨htail.widen (by omega), SizeOK.pair_iff.mpr ⟨hhead.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hfPos.widen (by omega), SizeOK.pair_iff.mpr ⟨hfNeg.widen (by omega),
           hout.widen (by omega)⟩⟩⟩⟩⟩

private noncomputable def dsEdgeSqLoopReg :
    VerifiedRegion (Countdown.output dsEdgeSqRem dsEdgeSqFlag dsEdgeSqStep) :=
  VerifiedRegion.countdown dsEdgeSqRem dsEdgeSqFlag dsEdgeSqStep dsEdgeSqStepReg
    dsEdgeSqProbe (fun s _ => by unfold dsEdgeSqStep dsEdgeSqRem; dsimp only; split_ifs <;> rfl)
    dsEdgeSqBound

private theorem dsEdgeSqLoopReg_cost (s : DSEdgeSqState) :
    dsEdgeSqLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one dsEdgeSqFlag dsEdgeSqStep s.1.1 s).trans (by omega)

/-- Exact integer squared distance on arc `e` before scaling by `qNum^2`. -/
def dsRawArcSq (I : RoundCoreData) (e : Fin I.d.m) : ℕ :=
  ∑ j : Fin I.k,
    let a := I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
    let b := I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j
    let d := if a ≤ b then b - a else a - b
    d * d

theorem dsRawArcSq_le (I : RoundCoreData) (e : Fin I.d.m) :
    dsRawArcSq I e ≤ 4 * I.k * I.embedMax * I.embedMax := by
  unfold dsRawArcSq
  calc ∑ j : Fin I.k, _
      ≤ ∑ _j : Fin I.k, 4 * I.embedMax * I.embedMax := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hp1 : I.embedPos (I.d.tail e) j ≤ I.embedMax :=
          (le_max_left _ _).trans ((Finset.le_sup (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun v => Finset.univ.sup fun j' => max (I.embedPos v j') (I.embedNeg v j'))
              (Finset.mem_univ (I.d.tail e))))
        have hn1 : I.embedNeg (I.d.tail e) j ≤ I.embedMax :=
          (le_max_right _ _).trans ((Finset.le_sup (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun v => Finset.univ.sup fun j' => max (I.embedPos v j') (I.embedNeg v j'))
              (Finset.mem_univ (I.d.tail e))))
        have hp2 : I.embedPos (I.d.head e) j ≤ I.embedMax :=
          (le_max_left _ _).trans ((Finset.le_sup (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun v => Finset.univ.sup fun j' => max (I.embedPos v j') (I.embedNeg v j'))
              (Finset.mem_univ (I.d.head e))))
        have hn2 : I.embedNeg (I.d.head e) j ≤ I.embedMax :=
          (le_max_right _ _).trans ((Finset.le_sup (Finset.mem_univ j)).trans
            (Finset.le_sup (f := fun v => Finset.univ.sup fun j' => max (I.embedPos v j') (I.embedNeg v j'))
              (Finset.mem_univ (I.d.head e))))
        dsimp only
        have hd : (if I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j ≤
              I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j
            then I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j -
              (I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j)
            else I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j -
              (I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j)) ≤ 2 * I.embedMax := by
          split_ifs <;> omega
        exact (Nat.mul_le_mul hd hd).trans_eq (by ring)
    _ = 4 * I.k * I.embedMax * I.embedMax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

theorem dsRawArcSq_real (I : RoundCoreData) (hI : I.Valid) (e : Fin I.d.m) :
    let norm := roundComputeNorm I.toFlat
    let qNum := norm.1.2.2.2.1
    let qDen := norm.1.2.2.2.2.1
    ((qNum * qNum * dsRawArcSq I e : ℕ) : ℝ) / ((qDen * qDen * (I.embedDen * I.embedDen) : ℕ) : ℝ) =
      sqDist (roundScaledEmbed I) (I.d.tail e) (I.d.head e) := by
  intro norm qNum qDen
  have hspec := roundComputeNorm_spec I hI
  have hqDen33 : 33 ≤ qDen := hspec.2.2.2.2.1
  have hqDen_ne : (qDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : qDen ≠ 0)
  have hfDen_ne : (I.embedDen : ℝ) ≠ 0 := by have := hI.embedDen_pos; exact_mod_cast (by omega : I.embedDen ≠ 0)
  unfold dsRawArcSq sqDist roundScaledEmbed RoundCoreData.toEmbedding
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  set a := I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
  set b := I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j
  have hdiff2 : ((a : ℝ) - (b : ℝ)) =
      ((I.embedPos (I.d.tail e) j : ℝ) - (I.embedNeg (I.d.tail e) j : ℝ)) -
      ((I.embedPos (I.d.head e) j : ℝ) - (I.embedNeg (I.d.head e) j : ℝ)) := by
    dsimp only [a, b]; push_cast; ring
  have hsq : (if a ≤ b then ((b - a : ℕ) : ℝ) else ((a - b : ℕ) : ℝ)) *
      (if a ≤ b then ((b - a : ℕ) : ℝ) else ((a - b : ℕ) : ℝ)) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
    split_ifs with h
    · rw [Nat.cast_sub h]; ring
    · rw [Nat.cast_sub (by omega)]; ring
  rw [hsq, hdiff2]
  dsimp only [qNum, qDen, norm]
  field_simp [hqDen_ne, hfDen_ne]

/-- Functional specification of `dsEdgeSqLoopReg`: preserves `tail, head, fPos, fNeg` and fills
`out[e] = qNum^2 * dsRawArcSq I e` for every `e : Fin I.d.m`. -/
private theorem dsEdgeSqLoop_eq (I : RoundCoreData) (hI : I.Valid) (qNum cap : ℕ)
    (hcap : (qNum * qNum + 1) * (4 * I.k * I.embedMax * I.embedMax + 1) ≤ cap) :
    let init : DSEdgeSqState :=
      ((I.d.m * I.k, 0, 0, 0, I.k, qNum * qNum, cap),
       (List.ofFn fun e => (I.d.tail e).val,
        List.ofFn fun e => (I.d.head e).val,
        I.embedPosFlat, I.embedNegFlat, List.replicate I.d.m 0))
    let res := Countdown.run dsEdgeSqFlag dsEdgeSqStep (I.d.m * I.k) init
    res.2.1 = init.2.1 ∧ res.2.2.1 = init.2.2.1 ∧
    res.2.2.2.1 = init.2.2.2.1 ∧ res.2.2.2.2.1 = init.2.2.2.2.1 ∧
    res.2.2.2.2.2.length = I.d.m ∧
    ∀ e : Fin I.d.m, res.2.2.2.2.2.getD e.val 0 = qNum * qNum * dsRawArcSq I e := by
  intro init
  set tailL := List.ofFn fun e : Fin I.d.m => (I.d.tail e).val
  set headL := List.ofFn fun e : Fin I.d.m => (I.d.head e).val
  have hk_pos : 1 ≤ I.k := hI.k_pos
  -- Prove one full edge (`I.k` steps) advances `e` by 1 and sets `out[e] = qNum^2 * dsRawArcSq I e`.
  have hEdge : ∀ (e0 : ℕ) (he0 : e0 < I.d.m) (remRest : ℕ) (out0 : List ℕ),
      out0.length = I.d.m →
      let s0 : DSEdgeSqState :=
        ((I.k + remRest, e0, 0, 0, I.k, qNum * qNum, cap),
         (tailL, headL, I.embedPosFlat, I.embedNegFlat, out0))
      Countdown.run dsEdgeSqFlag dsEdgeSqStep I.k s0 =
        ((remRest, e0 + 1, 0, 0, I.k, qNum * qNum, cap),
         (tailL, headL, I.embedPosFlat, I.embedNegFlat,
          out0.set e0 (qNum * qNum * dsRawArcSq I ⟨e0, he0⟩))) := by
    intro e0 he0 remRest out0 hout0
    let eFin : Fin I.d.m := ⟨e0, he0⟩
    let term : ℕ → ℕ := fun j =>
      if hj : j < I.k then
        let a := I.embedPos (I.d.tail eFin) ⟨j, hj⟩ + I.embedNeg (I.d.head eFin) ⟨j, hj⟩
        let b := I.embedNeg (I.d.tail eFin) ⟨j, hj⟩ + I.embedPos (I.d.head eFin) ⟨j, hj⟩
        let d := if a ≤ b then b - a else a - b
        d * d
      else 0
    have hsum_eq : ∑ j ∈ Finset.range I.k, term j = dsRawArcSq I eFin := by
      unfold dsRawArcSq
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [term, j.isLt]
    have hinner : ∀ (t : ℕ) (ht : t < I.k),
        Countdown.run dsEdgeSqFlag dsEdgeSqStep t
          ((I.k + remRest, e0, 0, 0, I.k, qNum * qNum, cap),
           (tailL, headL, I.embedPosFlat, I.embedNegFlat, out0)) =
        ((I.k + remRest - t, e0, t, ∑ j ∈ Finset.range t, term j, I.k, qNum * qNum, cap),
         (tailL, headL, I.embedPosFlat, I.embedNegFlat, out0)) := by
      intro t
      induction t with
      | zero => intro _; simp [Countdown.run]
      | succ t ih =>
        intro ht
        rw [show dsEdgeSqFlag = fun _ => 0 from rfl, dsCountdown_run_succ_right,
          show (fun _ => (0 : ℕ)) = dsEdgeSqFlag from rfl, ih (by omega)]
        unfold dsEdgeSqStep; dsimp only
        rw [if_pos ht]
        have htail : tailL.getD e0 0 = (I.d.tail eFin).val := by
          dsimp only [tailL]; rw [List.getD_eq_getElem _ _ (by simp [he0]), List.getElem_ofFn]
        have hhead : headL.getD e0 0 = (I.d.head eFin).val := by
          dsimp only [headL]; rw [List.getD_eq_getElem _ _ (by simp [he0]), List.getElem_ofFn]
        have ht_lt : t < I.k := by omega
        have hp1 := I.embedPosFlat_getD hI (I.d.tail eFin) ⟨t, ht_lt⟩
        have hn1 := I.embedNegFlat_getD hI (I.d.tail eFin) ⟨t, ht_lt⟩
        have hp2 := I.embedPosFlat_getD hI (I.d.head eFin) ⟨t, ht_lt⟩
        have hn2 := I.embedNegFlat_getD hI (I.d.head eFin) ⟨t, ht_lt⟩
        rw [htail, hhead, hp1, hn1, hp2, hn2]
        have hle_sum : ∑ j ∈ Finset.range (t + 1), term j ≤ dsRawArcSq I eFin := by
          rw [← hsum_eq]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hle_cap : ∑ j ∈ Finset.range t, term j + term t ≤ cap := by
          have h1 : ∑ j ∈ Finset.range t, term j + term t = ∑ j ∈ Finset.range (t + 1), term j :=
            (Finset.sum_range_succ term t).symm
          have h2 := dsRawArcSq_le I eFin
          nlinarith
        have hacc_eq : ∑ j ∈ Finset.range t, term j +
            (if I.embedPos (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedNeg (I.d.head eFin) ⟨t, ht_lt⟩ ≤
                I.embedNeg (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedPos (I.d.head eFin) ⟨t, ht_lt⟩
              then I.embedNeg (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedPos (I.d.head eFin) ⟨t, ht_lt⟩ -
                (I.embedPos (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedNeg (I.d.head eFin) ⟨t, ht_lt⟩)
              else I.embedPos (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedNeg (I.d.head eFin) ⟨t, ht_lt⟩ -
                (I.embedNeg (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedPos (I.d.head eFin) ⟨t, ht_lt⟩)) *
            (if I.embedPos (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedNeg (I.d.head eFin) ⟨t, ht_lt⟩ ≤
                I.embedNeg (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedPos (I.d.head eFin) ⟨t, ht_lt⟩
              then I.embedNeg (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedPos (I.d.head eFin) ⟨t, ht_lt⟩ -
                (I.embedPos (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedNeg (I.d.head eFin) ⟨t, ht_lt⟩)
              else I.embedPos (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedNeg (I.d.head eFin) ⟨t, ht_lt⟩ -
                (I.embedNeg (I.d.tail eFin) ⟨t, ht_lt⟩ + I.embedPos (I.d.head eFin) ⟨t, ht_lt⟩)) =
            ∑ j ∈ Finset.range (t + 1), term j := by
          rw [Finset.sum_range_succ]; simp [term, ht_lt]
        have hsum_cap : ∑ j ∈ Finset.range (t + 1), term j ≤ cap := by
          have h1 : ∑ j ∈ Finset.range (t + 1), term j = ∑ j ∈ Finset.range t, term j + term t :=
            Finset.sum_range_succ term t
          omega
        rw [hacc_eq, if_pos hsum_cap]
        have hrem_eq : I.k + remRest - t - 1 = I.k + remRest - (t + 1) := by omega
        rw [hrem_eq]
    intro s0
    have hk_eq : I.k = (I.k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [show dsEdgeSqFlag = fun _ => 0 from rfl, dsCountdown_run_succ_right,
      show (fun _ => (0 : ℕ)) = dsEdgeSqFlag from rfl, hinner (I.k - 1) (by omega)]
    unfold dsEdgeSqStep; dsimp only
    rw [if_neg (by omega)]
    have htail : tailL.getD e0 0 = (I.d.tail eFin).val := by
      dsimp only [tailL]; rw [List.getD_eq_getElem _ _ (by simp [he0]), List.getElem_ofFn]
    have hhead : headL.getD e0 0 = (I.d.head eFin).val := by
      dsimp only [headL]; rw [List.getD_eq_getElem _ _ (by simp [he0]), List.getElem_ofFn]
    have hkm1 : I.k - 1 < I.k := by omega
    have hp1 := I.embedPosFlat_getD hI (I.d.tail eFin) ⟨I.k - 1, hkm1⟩
    have hn1 := I.embedNegFlat_getD hI (I.d.tail eFin) ⟨I.k - 1, hkm1⟩
    have hp2 := I.embedPosFlat_getD hI (I.d.head eFin) ⟨I.k - 1, hkm1⟩
    have hn2 := I.embedNegFlat_getD hI (I.d.head eFin) ⟨I.k - 1, hkm1⟩
    rw [htail, hhead, hp1, hn1, hp2, hn2]
    have hacc_eq : ∑ j ∈ Finset.range (I.k - 1), term j +
        (if I.embedPos (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedNeg (I.d.head eFin) ⟨I.k - 1, hkm1⟩ ≤
            I.embedNeg (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedPos (I.d.head eFin) ⟨I.k - 1, hkm1⟩
          then I.embedNeg (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedPos (I.d.head eFin) ⟨I.k - 1, hkm1⟩ -
            (I.embedPos (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedNeg (I.d.head eFin) ⟨I.k - 1, hkm1⟩)
          else I.embedPos (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedNeg (I.d.head eFin) ⟨I.k - 1, hkm1⟩ -
            (I.embedNeg (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedPos (I.d.head eFin) ⟨I.k - 1, hkm1⟩)) *
        (if I.embedPos (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedNeg (I.d.head eFin) ⟨I.k - 1, hkm1⟩ ≤
            I.embedNeg (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedPos (I.d.head eFin) ⟨I.k - 1, hkm1⟩
          then I.embedNeg (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedPos (I.d.head eFin) ⟨I.k - 1, hkm1⟩ -
            (I.embedPos (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedNeg (I.d.head eFin) ⟨I.k - 1, hkm1⟩)
          else I.embedPos (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedNeg (I.d.head eFin) ⟨I.k - 1, hkm1⟩ -
            (I.embedNeg (I.d.tail eFin) ⟨I.k - 1, hkm1⟩ + I.embedPos (I.d.head eFin) ⟨I.k - 1, hkm1⟩)) =
        dsRawArcSq I eFin := by
      rw [← hsum_eq]
      conv_rhs => rw [hk_eq, Finset.sum_range_succ]
      congr 1
      dsimp only [term]
      rw [dif_pos hkm1]
    have hraw_le := dsRawArcSq_le I eFin
    have hraw1 : dsRawArcSq I eFin ≤ 4 * I.k * I.embedMax * I.embedMax + 1 := Nat.le_succ_of_le hraw_le
    have hacc_cap : dsRawArcSq I eFin ≤ cap :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ((Nat.mul_le_mul_left _ hraw1).trans hcap)
    have hprod_cap : qNum * qNum * dsRawArcSq I eFin ≤ cap :=
      (Nat.mul_le_mul (Nat.le_succ _) hraw1).trans hcap
    rw [hacc_eq, if_pos hacc_cap, if_pos hprod_cap]
    have hrem_eq : I.k + remRest - (I.k - 1) - 1 = remRest := by omega
    rw [hrem_eq]
  -- Induct over edges `c ≤ I.d.m`.
  have hEdges : ∀ (c : ℕ) (hc : c ≤ I.d.m),
      let r := Countdown.run dsEdgeSqFlag dsEdgeSqStep (c * I.k) init
      r.1 = ((I.d.m - c) * I.k, c, 0, 0, I.k, qNum * qNum, cap) ∧
      r.2.1 = init.2.1 ∧ r.2.2.1 = init.2.2.1 ∧
      r.2.2.2.1 = init.2.2.2.1 ∧ r.2.2.2.2.1 = init.2.2.2.2.1 ∧
      r.2.2.2.2.2.length = I.d.m ∧
      ∀ e : Fin I.d.m, e.val < c → r.2.2.2.2.2.getD e.val 0 = qNum * qNum * dsRawArcSq I e := by
    intro c
    induction c with
    | zero =>
      intro _
      simp [init, Countdown.run]
    | succ c ih =>
      intro hc
      obtain ⟨h1, h2, h3, h4, h5, hlen, hget⟩ := ih (by omega)
      have hmul : (c + 1) * I.k = c * I.k + I.k := by ring
      rw [hmul, show dsEdgeSqFlag = fun _ => 0 from rfl, dsCountdown_run_add,
        show (fun _ => (0 : ℕ)) = dsEdgeSqFlag from rfl]
      set r0 := Countdown.run dsEdgeSqFlag dsEdgeSqStep (c * I.k) init
      have hr0_eq : r0 = ((I.k + (I.d.m - (c + 1)) * I.k, c, 0, 0, I.k, qNum * qNum, cap),
          (tailL, headL, I.embedPosFlat, I.embedNegFlat, r0.2.2.2.2.2)) := by
        have hrem_eq : (I.d.m - c) * I.k = I.k + (I.d.m - (c + 1)) * I.k := by
          have : I.d.m - c = 1 + (I.d.m - (c + 1)) := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rcases r0 with ⟨a, ⟨b1, b2, b3, b4, b5⟩⟩
        dsimp only at h1 h2 h3 h4 h5 ⊢
        rw [h1, hrem_eq, h2, h3, h4, h5]
      rw [hr0_eq, hEdge c (by omega) ((I.d.m - (c + 1)) * I.k) r0.2.2.2.2.2 hlen]
      refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hlen], fun e he => ?_⟩
      dsimp only
      by_cases hec : e.val = c
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact e.isLt)]
        have he_eq : e = ⟨c, by omega⟩ := Fin.ext hec
        rw [he_eq, List.getElem_set_self (by rw [List.length_set, hlen]; omega)]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact e.isLt),
          List.getElem_set_ne (by omega)]
        have hprev := hget e (by omega)
        rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact e.isLt)] at hprev
  obtain ⟨_, h2, h3, h4, h5, hlen, hget⟩ := hEdges I.d.m le_rfl
  exact ⟨h2, h3, h4, h5, hlen, fun e => hget e e.isLt⟩

/-! ## Section 3: Compiled `O(n + m)` Vertex Dual Extractor (`dsYVLoopReg`) & `O(n log R)` Exact-Sqrt Length Builder (`dsEllVLoopReg`) -/

private abbrev DSYVState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)
-- `((rem, e, D_ell, D_phi, cap), (tail, head, ellEdge, phiPos, phiNeg, yV))`

private def dsYVRem (s : DSYVState) : ℕ := s.1.1
private def dsYVFlag (_ : DSYVState) : ℕ := 0

private def dsYVStep (s : DSYVState) : DSYVState :=
  let rem := s.1.1; let e := s.1.2.1; let D_ell := s.1.2.2.1
  let D_phi := s.1.2.2.2.1; let cap := s.1.2.2.2.2
  let tail := s.2.1; let head := s.2.2.1; let ellEdge := s.2.2.2.1
  let phiPos := s.2.2.2.2.1; let phiNeg := s.2.2.2.2.2.1; let yV := s.2.2.2.2.2.2
  let u := tail.getD e 0; let v := head.getD e 0
  let lhs := ellEdge.getD e 0 * D_phi + D_ell * (phiPos.getD v 0 + phiNeg.getD u 0)
  let rhs := D_ell * (phiPos.getD u 0 + phiNeg.getD v 0)
  let val := lhs - rhs
  let cur := yV.getD v 0
  let best := if cur ≤ val then val else cur
  let bestC := if best ≤ cap then best else cap
  ((rem - 1, e + 1, D_ell, D_phi, cap), (tail, head, ellEdge, phiPos, phiNeg, yV.set v bestC))

private noncomputable def dsYVStepReg : VerifiedRegion dsYVStep :=
  verified_moving_action(dsYVStep)
private noncomputable def dsYVProbe : CheckedProbe (Countdown.more dsYVRem dsYVFlag) :=
  compile_checked_probe(Countdown.more dsYVRem dsYVFlag)
private instance : Growth dsYVRem := by unfold dsYVRem; infer_instance

private def dsYVBound : IterationBound (Kernel.call dsYVStep dsYVStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧
    SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
    SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨he, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hDe, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hDp, hcap⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨ht, h2'⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hh, h2'⟩ := SizeOK.pair_iff.mp h2'
    obtain ⟨hl, h2'⟩ := SizeOK.pair_iff.mp h2'
    obtain ⟨hp, h2'⟩ := SizeOK.pair_iff.mp h2'
    obtain ⟨hn, hy⟩ := SizeOK.pair_iff.mp h2'
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), he.widen (by omega), hDe, hDp, hcap, ht, hh, hl, hp, hn, hy⟩
  step := by
    intro m t s y _ hinv hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, he, hDe, hDp, hcap, ht, hh, hl, hp, hn, hy⟩ := hinv
    have hremv := SizeOK.nat_iff.mp hrem
    have hev := SizeOK.nat_iff.mp he
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold dsYVStep; dsimp only
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      hDe, hDp, hcap, ht, hh, hl, hp, hn, SizeOK.rowSet hy ?_⟩
    split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
  fits := by
    intro m t s _ hinv
    obtain ⟨_, hrem, he, hDe, hDp, hcap, ht, hh, hl, hp, hn, hy⟩ := hinv
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨he.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hDe.widen (by omega), SizeOK.pair_iff.mpr ⟨hDp.widen (by omega),
          hcap.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨ht.widen (by omega), SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hl.widen (by omega), SizeOK.pair_iff.mpr ⟨hp.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hn.widen (by omega), hy.widen (by omega)⟩⟩⟩⟩⟩⟩

private noncomputable def dsYVLoopReg :
    VerifiedRegion (Countdown.output dsYVRem dsYVFlag dsYVStep) :=
  VerifiedRegion.countdown dsYVRem dsYVFlag dsYVStep dsYVStepReg dsYVProbe
    (fun s _ => by unfold dsYVStep dsYVRem; rfl) dsYVBound

private theorem dsYVLoopReg_cost (s : DSYVState) :
    dsYVLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one dsYVFlag dsYVStep s.1.1 s).trans (by omega)

/-- Exact mathematical specification of `dsYVLoopReg`: for every vertex `v`,
`yV[v]` equals the max over all incoming arcs `e` (`head e = v`) of
`((ellEdge[e] * D_phi + D_ell * (phiPos[v] + phiNeg[tail e])) - D_ell * (phiPos[tail e] + phiNeg[v]))`. -/
private theorem dsYVLoop_spec {n m : ℕ} (tail head : Fin m → Fin n)
    (ellEdge phiPos phiNeg : List ℕ) (D_ell D_phi cap : ℕ)
    (hcap : ∀ e : Fin m,
      ellEdge.getD e.val 0 * D_phi +
        D_ell * (phiPos.getD (head e).val 0 + phiNeg.getD (tail e).val 0) ≤ cap) :
    let init : DSYVState :=
      ((m, 0, D_ell, D_phi, cap),
       (List.ofFn (fun e => (tail e).val), List.ofFn (fun e => (head e).val),
        ellEdge, phiPos, phiNeg, List.replicate n 0))
    let res := Countdown.run dsYVFlag dsYVStep m init
    res.2.2.2.2.2.2.length = n ∧
    (∀ e : Fin m,
      ellEdge.getD e.val 0 * D_phi +
        D_ell * (phiPos.getD (head e).val 0 + phiNeg.getD (tail e).val 0) -
        D_ell * (phiPos.getD (tail e).val 0 + phiNeg.getD (head e).val 0) ≤
        res.2.2.2.2.2.2.getD (head e).val 0) ∧
    (∀ (v : Fin n) (B : ℕ),
      (∀ e : Fin m, head e = v →
        ellEdge.getD e.val 0 * D_phi +
          D_ell * (phiPos.getD v.val 0 + phiNeg.getD (tail e).val 0) -
          D_ell * (phiPos.getD (tail e).val 0 + phiNeg.getD v.val 0) ≤ B) →
      res.2.2.2.2.2.2.getD v.val 0 ≤ B) := by
  intro init
  set tailL := List.ofFn (fun e : Fin m => (tail e).val)
  set headL := List.ofFn (fun e : Fin m => (head e).val)
  have haux : ∀ (c : ℕ) (hc : c ≤ m),
      let r := Countdown.run dsYVFlag dsYVStep c init
      r.1 = (m - c, c, D_ell, D_phi, cap) ∧
      r.2.1 = tailL ∧ r.2.2.1 = headL ∧ r.2.2.2.1 = ellEdge ∧
      r.2.2.2.2.1 = phiPos ∧ r.2.2.2.2.2.1 = phiNeg ∧
      r.2.2.2.2.2.2.length = n ∧
      (∀ v : Fin n, r.2.2.2.2.2.2.getD v.val 0 ≤ cap) ∧
      (∀ e : Fin m, e.val < c →
        ellEdge.getD e.val 0 * D_phi +
          D_ell * (phiPos.getD (head e).val 0 + phiNeg.getD (tail e).val 0) -
          D_ell * (phiPos.getD (tail e).val 0 + phiNeg.getD (head e).val 0) ≤
          r.2.2.2.2.2.2.getD (head e).val 0) ∧
      (∀ (v : Fin n) (B : ℕ),
        (∀ e : Fin m, e.val < c → head e = v →
          ellEdge.getD e.val 0 * D_phi +
            D_ell * (phiPos.getD v.val 0 + phiNeg.getD (tail e).val 0) -
            D_ell * (phiPos.getD (tail e).val 0 + phiNeg.getD v.val 0) ≤ B) →
        r.2.2.2.2.2.2.getD v.val 0 ≤ B) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨by simp [init, Countdown.run], rfl, rfl, rfl, rfl, rfl, by simp [init, Countdown.run],
        fun v => by simp [init, Countdown.run, v.isLt],
        fun e he => by omega,
        fun v B _ => by simp [init, Countdown.run, v.isLt]⟩
    | succ c ih =>
      intro hc
      obtain ⟨h1, h2, h3, h4, h5, h6, hlen, hle_cap, hcover, hupper⟩ := ih (by omega)
      rw [show dsYVFlag = fun _ => 0 from rfl, dsCountdown_run_succ_right,
        show (fun _ => (0 : ℕ)) = dsYVFlag from rfl]
      set r0 := Countdown.run dsYVFlag dsYVStep c init
      unfold dsYVStep
      rw [h1, h2, h3, h4, h5, h6]; dsimp only
      let ec : Fin m := ⟨c, by omega⟩
      have ht_eq : tailL.getD c 0 = (tail ec).val := by
        dsimp only [tailL]; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      have hh_eq : headL.getD c 0 = (head ec).val := by
        dsimp only [headL]; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
      rw [ht_eq, hh_eq]
      set valC := ellEdge.getD c 0 * D_phi +
        D_ell * (phiPos.getD (head ec).val 0 + phiNeg.getD (tail ec).val 0) -
        D_ell * (phiPos.getD (tail ec).val 0 + phiNeg.getD (head ec).val 0)
      set cur := r0.2.2.2.2.2.2.getD (head ec).val 0
      set best := if cur ≤ valC then valC else cur
      have hval_cap : valC ≤ cap := Nat.sub_le _ _ |>.trans (hcap ec)
      have hbest_cap : best ≤ cap := by
        dsimp only [best]; split_ifs
        · exact hval_cap
        · exact hle_cap (head ec)
      rw [if_pos hbest_cap]
      refine ⟨by exact Prod.ext (by omega) rfl, rfl, rfl, rfl, rfl, rfl, by simp [hlen], ?_, ?_, ?_⟩
      · intro v
        by_cases hv : v = head ec
        · subst hv
          rw [List.getD_eq_getElem (r0.2.2.2.2.2.2.set _ _) _ (by rw [List.length_set, hlen]; exact (head ec).isLt),
            List.getElem_set_self (by rw [List.length_set, hlen]; exact (head ec).isLt)]
          exact hbest_cap
        · have hne : (head ec).val ≠ v.val := fun h => hv (Fin.ext h.symm)
          rw [List.getD_eq_getElem (r0.2.2.2.2.2.2.set _ _) _ (by rw [List.length_set, hlen]; exact v.isLt),
            List.getElem_set_ne hne]
          have := hle_cap v
          rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact v.isLt)] at this
      · intro e he
        by_cases hev : head e = head ec
        · rw [hev, List.getD_eq_getElem (r0.2.2.2.2.2.2.set _ _) _ (by rw [List.length_set, hlen]; exact (head ec).isLt),
            List.getElem_set_self (by rw [List.length_set, hlen]; exact (head ec).isLt)]
          by_cases hec : e.val = c
          · have he_eq : e = ec := Fin.ext hec
            subst he_eq
            dsimp only [best, valC, ec]; split_ifs <;> omega
          · have hprev := hcover e (by omega)
            rw [hev] at hprev
            dsimp only [best, cur]; split_ifs <;> omega
        · have hne : (head ec).val ≠ (head e).val := fun h => hev (Fin.ext h.symm)
          have hec : e.val ≠ c := fun h => hev (congrArg head (Fin.ext h))
          rw [List.getD_eq_getElem (r0.2.2.2.2.2.2.set _ _) _ (by rw [List.length_set, hlen]; exact (head e).isLt),
            List.getElem_set_ne hne]
          have hprev := hcover e (by omega)
          rwa [List.getD_eq_getElem r0.2.2.2.2.2.2 _ (by rw [hlen]; exact (head e).isLt)] at hprev
      · intro v B hB
        by_cases hv : v = head ec
        · subst hv
          rw [List.getD_eq_getElem (r0.2.2.2.2.2.2.set _ _) _ (by rw [List.length_set, hlen]; exact (head ec).isLt),
            List.getElem_set_self (by rw [List.length_set, hlen]; exact (head ec).isLt)]
          have h1 := hupper (head ec) B fun e he hhe => hB e (by omega) hhe
          have h2 := hB ec (by dsimp only [ec]; omega) rfl
          dsimp only [best, cur, valC]; split_ifs <;> omega
        · have hne : (head ec).val ≠ v.val := fun h => hv (Fin.ext h.symm)
          rw [List.getD_eq_getElem (r0.2.2.2.2.2.2.set _ _) _ (by rw [List.length_set, hlen]; exact v.isLt),
            List.getElem_set_ne hne]
          have h1 := hupper v B fun e he hhe => hB e (by omega) hhe
          rwa [List.getD_eq_getElem _ _ (by rw [hlen]; exact v.isLt)] at h1
  obtain ⟨_, _, _, _, _, _, hlen, _, hcov, hup⟩ := haux m le_rfl
  exact ⟨hlen, fun e => hcov e e.isLt, fun v B hB => hup v B fun e _ hhe => hB e hhe⟩

/-! ### Exact-Sqrt Vertex-Length Builder (`dsEllVLoopReg`, `O(n log R)`) -/

private abbrev DSEllVState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)
-- `((rem, v, st, lo, hi, steps, hiInit, mul4DL2, Dy, cap), (yV, ellV))`

private def dsEllVRem (s : DSEllVState) : ℕ := s.1.1
private def dsEllVFlag (_ : DSEllVState) : ℕ := 0

private def dsEllVStep (s : DSEllVState) : DSEllVState :=
  let rem := s.1.1; let v := s.1.2.1; let st := s.1.2.2.1
  let lo := s.1.2.2.2.1; let hi := s.1.2.2.2.2.1; let steps := s.1.2.2.2.2.2.1
  let hiInit := s.1.2.2.2.2.2.2.1; let mul4DL2 := s.1.2.2.2.2.2.2.2.1
  let Dy := s.1.2.2.2.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2.2.2.2
  let yV := s.2.1; let ellV := s.2.2
  let A := mul4DL2 * yV.getD v 0 / Dy + 1
  let mid := (lo + hi) / 2
  let lo' := if mid * mid ≤ A then mid else lo
  let hi' := if mid * mid ≤ A then hi else mid
  if st + 1 < steps then
    ((rem - 1, v, st + 1, lo', hi', steps, hiInit, mul4DL2, Dy, cap), (yV, ellV))
  else
    let val := lo' + 1
    let valC := if val ≤ cap then val else cap
    ((rem - 1, v + 1, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, cap), (yV, ellV.set v valC))

private noncomputable def dsEllVStepReg : VerifiedRegion dsEllVStep :=
  verified_moving_action(dsEllVStep)
private noncomputable def dsEllVProbe : CheckedProbe (Countdown.more dsEllVRem dsEllVFlag) :=
  compile_checked_probe(Countdown.more dsEllVRem dsEllVFlag)
private instance : Growth dsEllVRem := by unfold dsEllVRem; infer_instance

private def dsEllVBound : IterationBound (Kernel.call dsEllVStep dsEllVStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK (m + t) s.1.2.2.2.1 ∧ SizeOK (m + t) s.1.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.2.2.2.2 ∧ SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hrem, h1'⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hv, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hst, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hlo, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hhi, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hsteps, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hhiI, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hmul, h1'⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hDy, hcap⟩ := SizeOK.pair_iff.mp h1'
    obtain ⟨hyV, hellV⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hrem; omega
    exact ⟨hm, hrem.widen (by omega), hv.widen (by omega), hst.widen (by omega),
      hlo.widen (by omega), hhi.widen (by omega), hsteps, hhiI, hmul, hDy, hcap, hyV, hellV⟩
  step := by
    intro m t s y _ hinv hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hv, hst, hlo, hhi, hsteps, hhiI, hmul, hDy, hcap, hyV, hellV⟩ := hinv
    have hremv := SizeOK.nat_iff.mp hrem
    have hvv := SizeOK.nat_iff.mp hv
    have hstv := SizeOK.nat_iff.mp hst
    have hlov := SizeOK.nat_iff.mp hlo
    have hhiv := SizeOK.nat_iff.mp hhi
    have hhiIv := SizeOK.nat_iff.mp hhiI
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold dsEllVStep; dsimp only
    by_cases hlt : s.1.2.2.1 + 1 < s.1.2.2.2.2.2.1
    · rw [if_pos hlt]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), hv.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), ?_, ?_, hsteps, hhiI, hmul, hDy, hcap, hyV, hellV⟩
      · split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
      · split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
    · rw [if_neg hlt]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hsteps, hhiI, hmul, hDy, hcap, hyV,
        SizeOK.rowSet hellV ?_⟩
      split_ifs <;> exact SizeOK.nat_iff.mpr (by omega)
  fits := by
    intro m t s _ hinv
    obtain ⟨_, hrem, hv, hst, hlo, hhi, hsteps, hhiI, hmul, hDy, hcap, hyV, hellV⟩ := hinv
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega), SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hst.widen (by omega), SizeOK.pair_iff.mpr ⟨hlo.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hhi.widen (by omega), SizeOK.pair_iff.mpr ⟨hsteps.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hhiI.widen (by omega), SizeOK.pair_iff.mpr ⟨hmul.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hDy.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hyV.widen (by omega), hellV.widen (by omega)⟩⟩

private noncomputable def dsEllVLoopReg :
    VerifiedRegion (Countdown.output dsEllVRem dsEllVFlag dsEllVStep) :=
  VerifiedRegion.countdown dsEllVRem dsEllVFlag dsEllVStep dsEllVStepReg dsEllVProbe
    (fun s _ => by unfold dsEllVStep dsEllVRem; dsimp only; split_ifs <;> rfl) dsEllVBound

private theorem dsEllVLoopReg_cost (s : DSEllVState) :
    dsEllVLoopReg.plan.cost s ≤ 3 * s.1.1 + 5 :=
  (countdown_charge_le_const_one dsEllVFlag dsEllVStep s.1.1 s).trans (by omega)

/-- Exact binary-search step for `Nat.sqrt`. -/
private def dsSqrtStep (A : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (p.1 + p.2) / 2
  if mid * mid ≤ A then (mid, p.2) else (p.1, mid)

private theorem dsSqrtStep_spec (A : ℕ) : ∀ (t lo hi : ℕ),
    lo * lo ≤ A → A < hi * hi → hi - lo ≤ 2 ^ t →
    ((dsSqrtStep A)^[t] (lo, hi)).1 = Nat.sqrt A := by
  intro t
  induction t with
  | zero =>
    intro lo hi hlo hhi hdiff
    have hlt : lo < hi := by
      by_contra hge
      have hle : hi ≤ lo := by omega
      have hsq : hi * hi ≤ lo * lo := Nat.mul_le_mul hle hle
      omega
    have heq : hi = lo + 1 := by simp at hdiff; omega
    subst heq
    exact Nat.eq_sqrt.mpr ⟨hlo, hhi⟩
  | succ t ih =>
    intro lo hi hlo hhi hdiff
    rw [Function.iterate_succ_apply]
    unfold dsSqrtStep; dsimp only
    set mid := (lo + hi) / 2
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    split_ifs with hmid
    · exact ih mid hi hmid hhi (by omega)
    · exact ih lo mid hlo (by omega) (by omega)

/-- Exact specification of `dsEllVLoopReg`: fills `ellV[v] = Nat.sqrt (mul4DL2 * yV[v] / Dy + 1) + 1`
for every `v < n` whenever `hiInit = maxA + 1`, `steps = (maxA + 2).log2 + 2`, `hiInit ≤ cap`. -/
private theorem dsEllVLoop_spec (n mul4DL2 Dy maxA cap : ℕ) (yV : List ℕ)
    (hmax : ∀ v < n, mul4DL2 * yV.getD v 0 / Dy + 1 ≤ maxA)
    (hcap : maxA + 1 ≤ cap) :
    let hiInit := maxA + 1
    let steps := (maxA + 2).log2 + 2
    let init : DSEllVState :=
      ((n * steps, 0, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, cap),
       (yV, List.replicate n 0))
    let res := Countdown.run dsEllVFlag dsEllVStep (n * steps) init
    res.2.2.length = n ∧
    ∀ v < n, res.2.2.getD v 0 = Nat.sqrt (mul4DL2 * yV.getD v 0 / Dy + 1) + 1 := by
  intro hiInit steps init
  have hsteps_pos : 1 ≤ steps := by dsimp only [steps]; omega
  have h2pow : hiInit ≤ 2 ^ steps := by
    have hlt : maxA + 2 < 2 ^ ((maxA + 2).log2 + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (maxA + 2)
    have hmono : 2 ^ ((maxA + 2).log2 + 1) ≤ 2 ^ steps :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [steps]; omega)
    dsimp only [hiInit]; omega
  have hOneV : ∀ (v0 : ℕ) (hv0 : v0 < n) (remRest : ℕ) (out0 : List ℕ),
      out0.length = n →
      let A := mul4DL2 * yV.getD v0 0 / Dy + 1
      let s0 : DSEllVState :=
        ((steps + remRest, v0, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, cap), (yV, out0))
      Countdown.run dsEllVFlag dsEllVStep steps s0 =
        ((remRest, v0 + 1, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, cap),
         (yV, out0.set v0 (Nat.sqrt A + 1))) := by
    intro v0 hv0 remRest out0 hout0 A s0
    have hinner : ∀ (t : ℕ) (ht : t < steps),
        Countdown.run dsEllVFlag dsEllVStep t s0 =
        ((steps + remRest - t, v0, t,
          ((dsSqrtStep A)^[t] (0, hiInit)).1, ((dsSqrtStep A)^[t] (0, hiInit)).2,
          steps, hiInit, mul4DL2, Dy, cap), (yV, out0)) := by
      intro t
      induction t with
      | zero => intro _; simp [s0, Countdown.run]
      | succ t ih =>
        intro ht
        rw [show dsEllVFlag = fun _ => 0 from rfl, dsCountdown_run_succ_right,
          show (fun _ => (0 : ℕ)) = dsEllVFlag from rfl, ih (by omega)]
        unfold dsEllVStep; dsimp only
        rw [if_pos ht, Function.iterate_succ_apply']
        unfold dsSqrtStep; dsimp only
        have h1 : steps + remRest - t - 1 = steps + remRest - (t + 1) := by omega
        split_ifs <;> simp [h1]
    have hst_eq : steps = (steps - 1) + 1 := by omega
    conv_lhs => rw [hst_eq]
    rw [show dsEllVFlag = fun _ => 0 from rfl, dsCountdown_run_succ_right,
      show (fun _ => (0 : ℕ)) = dsEllVFlag from rfl, hinner (steps - 1) (by omega)]
    unfold dsEllVStep; dsimp only
    rw [if_neg (by omega)]
    have hA_le : A ≤ maxA := hmax v0 hv0
    have hA_lt_sq : A < hiInit * hiInit := by
      dsimp only [hiInit]; nlinarith
    have hlo_eq :
        (if ((dsSqrtStep A)^[steps - 1] (0, hiInit)).1 + ((dsSqrtStep A)^[steps - 1] (0, hiInit)).2
            / 2 = 0 then 0 else 0) = 0 := by simp
    have hfinal_lo :
        (let p := (dsSqrtStep A)^[steps - 1] (0, hiInit)
         let mid := (p.1 + p.2) / 2
         if mid * mid ≤ A then mid else p.1) = Nat.sqrt A := by
      have hspec := dsSqrtStep_spec A steps 0 hiInit (Nat.zero_le A) hA_lt_sq (by omega)
      rw [hst_eq, Function.iterate_succ_apply'] at hspec
      set p := (dsSqrtStep A)^[steps - 1] (0, hiInit)
      change (dsSqrtStep A p).1 = Nat.sqrt A at hspec
      unfold dsSqrtStep at hspec
      dsimp only at hspec ⊢
      split_ifs at hspec ⊢ <;> exact hspec
    have hsq_le_cap : Nat.sqrt A + 1 ≤ cap := by
      have : Nat.sqrt A ≤ A := Nat.sqrt_le_self A
      omega
    have hrem_eq : steps + remRest - (steps - 1) - 1 = remRest := by omega
    change ((steps + remRest - (steps - 1) - 1, v0 + 1, 0, 0, hiInit, steps, hiInit,
        mul4DL2, Dy, cap), (yV, out0.set v0 _)) = _
    dsimp only at hfinal_lo
    rw [hrem_eq, hfinal_lo, if_pos hsq_le_cap]
  have hVerts : ∀ (c : ℕ) (hc : c ≤ n),
      let r := Countdown.run dsEllVFlag dsEllVStep (c * steps) init
      r.1 = ((n - c) * steps, c, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, cap) ∧
      r.2.1 = yV ∧ r.2.2.length = n ∧
      ∀ v < c, r.2.2.getD v 0 = Nat.sqrt (mul4DL2 * yV.getD v 0 / Dy + 1) + 1 := by
    intro c
    induction c with
    | zero => intro _; simp [init, Countdown.run]
    | succ c ih =>
      intro hc
      obtain ⟨h1, h2, hlen, hget⟩ := ih (by omega)
      have hmul : (c + 1) * steps = c * steps + steps := by ring
      rw [hmul, show dsEllVFlag = fun _ => 0 from rfl, dsCountdown_run_add,
        show (fun _ => (0 : ℕ)) = dsEllVFlag from rfl]
      set r0 := Countdown.run dsEllVFlag dsEllVStep (c * steps) init
      have hr0_eq : r0 = ((steps + (n - (c + 1)) * steps, c, 0, 0, hiInit, steps, hiInit,
          mul4DL2, Dy, cap), (yV, r0.2.2)) := by
        have hrem_eq : (n - c) * steps = steps + (n - (c + 1)) * steps := by
          have : n - c = 1 + (n - (c + 1)) := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        rcases r0 with ⟨a, ⟨b1, b2⟩⟩
        dsimp only at h1 h2 ⊢
        rw [h1, hrem_eq, h2]
      rw [hr0_eq, hOneV c (by omega) ((n - (c + 1)) * steps) r0.2.2 hlen]
      refine ⟨rfl, rfl, by simp [hlen], fun v hv => ?_⟩
      by_cases hvc : v = c
      · subst hvc
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; omega),
          List.getElem_set_self (by rw [List.length_set, hlen]; omega)]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; omega),
          List.getElem_set_ne (by omega)]
        have hprev := hget v (by omega)
        rwa [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hprev
  obtain ⟨_, _, hlen, hget⟩ := hVerts n le_rfl
  exact ⟨hlen, hget⟩

/-! ## Section 4: Compiled `O(n)` 3-Way Separator → 2-Way Balanced Cut Converter (`dsSepToCutReg`) -/

private def dsCntA (n : ℕ) (part : List (ℕ × ℕ)) : ℕ :=
  (List.range n).foldl (fun acc v =>
    let q := part.getD v (0, 0); acc + if q.1 = 1 ∧ q.2 = 0 then 1 else 0) 0

private def dsCntB (n : ℕ) (part : List (ℕ × ℕ)) : ℕ :=
  (List.range n).foldl (fun acc v =>
    let q := part.getD v (0, 0); acc + if q.1 = 0 ∧ q.2 = 0 then 1 else 0) 0

private def dsSepToCutMode (n kapNum kapDen : ℕ) (yDeg : Output) : ℕ :=
  let part := yDeg.2.2.1
  let cA := dsCntA n part
  let cB := dsCntB n part
  if yDeg.1 = 1 ∧ part.length = n ∧
      kapDen * n ≤ 65536 * kapNum * cA ∧ kapDen * n ≤ 65536 * kapNum * (n - cA) then 1
  else if yDeg.1 = 1 ∧ part.length = n ∧
      kapDen * n ≤ 65536 * kapNum * cB ∧ kapDen * n ≤ 65536 * kapNum * (n - cB) then 2
  else 0

/-- Pure `O(n)` conversion from a 3-way vertex separator `yDeg` to a deterministically balanced
2-way cut `Output` (`flag = 1`, `length = n`). -/
def dsSepToCutFn (p : (ℕ × ℕ × ℕ) × Output) : Output :=
  let n := p.1.1; let kapNum := p.1.2.1; let kapDen := p.1.2.2; let yDeg := p.2
  let mode := dsSepToCutMode n kapNum kapDen yDeg
  let part := yDeg.2.2.1
  let cutOut := (List.range n).map fun v =>
    let q := part.getD v (0, 0)
    let inC :=
      if mode = 1 then decide (q.1 = 1 ∧ q.2 = 0)
      else if mode = 2 then decide (q.1 = 0 ∧ q.2 = 0)
      else decide (v < n / 2)
    if inC then (1, 0) else (0, 1)
  (1, 1, cutOut, [])

private def dsCntAStep (part : List (ℕ × ℕ)) (acc v : ℕ) : ℕ :=
  let q := part.getD v (0, 0); acc + if q.1 = 1 ∧ q.2 = 0 then 1 else 0
private def dsCntBStep (part : List (ℕ × ℕ)) (acc v : ℕ) : ℕ :=
  let q := part.getD v (0, 0); acc + if q.1 = 0 ∧ q.2 = 0 then 1 else 0

private def dsCntWork (p : (ℕ × List (ℕ × ℕ)) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dsCntWork := by unfold dsCntWork; infer_instance

private noncomputable def dsCntAFoldReg :
    VerifiedRegion (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dsCntAStep p.1.2) p.2)) :=
  verified_bounded(foldPlan (fun p : ℕ × List (ℕ × ℕ) => p.1)
    (fun p => dsCntAStep p.2), dsCntWork,
    foldPlan_cost (fun p : ℕ × List (ℕ × ℕ) => p.1) (fun p => dsCntAStep p.2))

private noncomputable def dsCntBFoldReg :
    VerifiedRegion (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dsCntBStep p.1.2) p.2)) :=
  verified_bounded(foldPlan (fun p : ℕ × List (ℕ × ℕ) => p.1)
    (fun p => dsCntBStep p.2), dsCntWork,
    foldPlan_cost (fun p : ℕ × List (ℕ × ℕ) => p.1) (fun p => dsCntBStep p.2))

private abbrev DSSepFillIn := (ℕ × ℕ) × List (ℕ × ℕ)

private def dsSepFillWord (z : DSSepFillIn) (v : ℕ) : ℕ × ℕ :=
  let n := z.1.1; let mode := z.1.2; let part := z.2
  let q := part.getD v (0, 0)
  if mode = 1 then (if q.1 = 1 ∧ q.2 = 0 then (1, 0) else (0, 1))
  else if mode = 2 then (if q.1 = 0 ∧ q.2 = 0 then (1, 0) else (0, 1))
  else (if v < n / 2 then (1, 0) else (0, 1))

private def dsSepFillWork (z : DSSepFillIn) : ℕ := 3 * z.1.1 + 4
private instance : Growth dsSepFillWork := by unfold dsSepFillWork; infer_instance

private noncomputable def dsSepFillReg :
    VerifiedRegion (fun z : DSSepFillIn => (z, (List.range z.1.1).map (dsSepFillWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : DSSepFillIn => z.1.1) dsSepFillWord,
    dsSepFillWork, fill_cost (fun z : DSSepFillIn => z.1.1) dsSepFillWord)

private def dsZeroPairWord (_ : ℕ) (_ : ℕ) : ℕ × ℕ := (0, 0)
private def dsZeroPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth dsZeroPairWork := by unfold dsZeroPairWork; infer_instance
private noncomputable def dsZeroPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (dsZeroPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) dsZeroPairWord,
    dsZeroPairWork, fill_cost (fun n : ℕ => n) dsZeroPairWord)

/-- Compiled `O(n + 1)` region implementing `dsSepToCutFn`. -/
noncomputable def dsSepToCutReg : VerifiedRegion dsSepToCutFn :=
  ((verified_moving_action (fun p : (ℕ × ℕ × ℕ) × Output =>
      (((p.1.1, p.2.2.2.1), (0 : ℕ)), (p.1.2.1, p.1.2.2, p.2.1))))
    |>.thenDo (dsCntAFoldReg.first (ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ) =>
        (((z.1.1.1, z.1.1.2), (0 : ℕ)), (z.1.2, z.2.1, z.2.2.1, z.2.2.2))))
    |>.thenDo (dsCntBFoldReg.first (ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        let n := z.1.1.1; let part := z.1.1.2; let cB := z.1.2
        let cA := z.2.1; let kapNum := z.2.2.1; let kapDen := z.2.2.2.1; let flag := z.2.2.2.2
        let mode :=
          if flag = 1 ∧ part.length = n ∧
              kapDen * n ≤ 65536 * kapNum * cA ∧ kapDen * n ≤ 65536 * kapNum * (n - cA) then 1
          else if flag = 1 ∧ part.length = n ∧
              kapDen * n ≤ 65536 * kapNum * cB ∧ kapDen * n ≤ 65536 * kapNum * (n - cB) then 2
          else 0
        ((((n, mode), part) : DSSepFillIn), (0 : ℕ))))
    |>.thenDo (dsSepFillReg.first ℕ)
    |>.thenDo (verified_moving_action (fun z : (DSSepFillIn × List (ℕ × ℕ)) × ℕ => (z.2, z.1.2)))
    |>.thenDo (dsZeroPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      (((1 : ℕ), (1 : ℕ), z.2, z.1.2) : Output))))
    |>.congr (fun p => by
      unfold dsSepToCutFn
      dsimp only
      have h0 : (List.range 0).map (dsZeroPairWord 0) = [] := rfl
      rw [h0]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      have hm : (if p.2.1 = 1 ∧ p.2.2.2.1.length = p.1.1 ∧
            p.1.2.2 * p.1.1 ≤ 65536 * p.1.2.1 * (List.range p.1.1).foldl (dsCntAStep p.2.2.2.1) 0 ∧
            p.1.2.2 * p.1.1 ≤ 65536 * p.1.2.1 * (p.1.1 - (List.range p.1.1).foldl (dsCntAStep p.2.2.2.1) 0)
          then 1
          else if p.2.1 = 1 ∧ p.2.2.2.1.length = p.1.1 ∧
            p.1.2.2 * p.1.1 ≤ 65536 * p.1.2.1 * (List.range p.1.1).foldl (dsCntBStep p.2.2.2.1) 0 ∧
            p.1.2.2 * p.1.1 ≤ 65536 * p.1.2.1 * (p.1.1 - (List.range p.1.1).foldl (dsCntBStep p.2.2.2.1) 0)
          then 2 else 0) = dsSepToCutMode p.1.1 p.1.2.1 p.1.2.2 p.2 := rfl
      rw [hm]
      set m0 := dsSepToCutMode p.1.1 p.1.2.1 p.1.2.2 p.2
      apply List.map_congr_left
      intro v _
      unfold dsSepFillWord; dsimp only
      by_cases h1 : m0 = 1
      · simp [h1]
      · by_cases h2 : m0 = 2
        · simp [h1, h2]
        · simp [h1, h2])

theorem dsSepToCutReg_cost (p : (ℕ × ℕ × ℕ) × Output) :
    dsSepToCutReg.plan.cost p ≤ 12 * p.1.1 + 25 := by
  dsimp only [dsSepToCutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 : dsCntAFoldReg.plan.cost ((p.1.1, p.2.2.2.1), 0) = 4 * p.1.1 + 3 := rfl
  have h2 : dsCntBFoldReg.plan.cost ((p.1.1, p.2.2.2.1), 0) = 4 * p.1.1 + 3 := rfl
  have h3 : ∀ m0, dsSepFillReg.plan.cost ((p.1.1, m0), p.2.2.2.1) = 3 * p.1.1 + 4 := fun _ => rfl
  have h4 : dsZeroPairFillReg.plan.cost 0 = 4 := rfl
  rw [h1, h2, h3, h4]
  omega

/-- Deterministic balance & soundness of `dsSepToCutFn`: ALWAYS outputs `flag = 1`, `length = n`,
and `kapDen * n ≤ 65536 * kapNum * min C.card Cᶜ.card` (whenever `2 ≤ n` and `1 ≤ kapNum / kapDen`).
Moreover, if `J.AcceptsDegreeSep Γ yDeg.2.2.1` holds on a bidirected graph `(G, Γ)`, then
`min |G.outBoundary C| |G.outBoundary Cᶜ| ≤ 2 * |S| ≤ 3072 * degreeSepPotential Γ J.ellReal`. -/
theorem dsSepToCut_sound {n m : ℕ} (hn2 : 2 ≤ n) {kapNum kapDen : ℕ}
    (hkap : kapDen ≤ kapNum) (hkapDen : 1 ≤ kapDen) (yDeg : Output) :
    let y := dsSepToCutFn ((n, kapNum, kapDen), yDeg)
    let C : Finset (Fin n) := Output.cutSet y
    y.1 = 1 ∧ y.2.2.1.length = n ∧
    kapDen * n ≤ 65536 * kapNum * min C.card Cᶜ.card := by
  intro y C
  have hlen : y.2.2.1.length = n := by simp [y, dsSepToCutFn]
  refine ⟨rfl, hlen, ?_⟩
  set mode := dsSepToCutMode n kapNum kapDen yDeg
  set part := yDeg.2.2.1
  have hcA_eq : dsCntA n part =
      (Finset.univ.filter fun v : Fin n =>
        let q := part.getD v.val (0, 0); q.1 = 1 ∧ q.2 = 0).card := by
    unfold dsCntA
    have hfold : ∀ k : ℕ, (List.range k).foldl (fun acc v =>
        let q := part.getD v (0, 0); acc + if q.1 = 1 ∧ q.2 = 0 then 1 else 0) 0 =
        ∑ v ∈ Finset.range k, if (part.getD v (0, 0)).1 = 1 ∧ (part.getD v (0, 0)).2 = 0 then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih, Finset.sum_range_succ]
    rw [hfold n, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole]
    rfl
  have hcB_eq : dsCntB n part =
      (Finset.univ.filter fun v : Fin n =>
        let q := part.getD v.val (0, 0); q.1 = 0 ∧ q.2 = 0).card := by
    unfold dsCntB
    have hfold : ∀ k : ℕ, (List.range k).foldl (fun acc v =>
        let q := part.getD v (0, 0); acc + if q.1 = 0 ∧ q.2 = 0 then 1 else 0) 0 =
        ∑ v ∈ Finset.range k, if (part.getD v (0, 0)).1 = 0 ∧ (part.getD v (0, 0)).2 = 0 then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih, Finset.sum_range_succ]
    rw [hfold n, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole]
    rfl
  have hCc : Cᶜ.card = n - C.card := by
    have := Finset.card_compl C; rw [Fintype.card_fin] at this; exact this
  by_cases h1 : yDeg.1 = 1 ∧ part.length = n ∧
      kapDen * n ≤ 65536 * kapNum * dsCntA n part ∧
      kapDen * n ≤ 65536 * kapNum * (n - dsCntA n part)
  · have hm1 : mode = 1 := by unfold mode dsSepToCutMode; dsimp only; rw [if_pos h1]
    have hC_eq : C = Finset.univ.filter fun v : Fin n =>
        let q := part.getD v.val (0, 0); q.1 = 1 ∧ q.2 = 0 := by
      ext v
      simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsSepToCutFn]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      change (if (if mode = 1 then decide ((part.getD v.val (0, 0)).1 = 1 ∧ (part.getD v.val (0, 0)).2 = 0)
        else _) then (1, 0) else (0, 1)) = (1, 0) ↔ _
      rw [hm1, if_pos rfl]
      by_cases hq : (part.getD v.val (0, 0)).1 = 1 ∧ (part.getD v.val (0, 0)).2 = 0 <;> simp [hq]
    rw [hCc, hC_eq, ← hcA_eq]
    rcases le_total (dsCntA n part) (n - dsCntA n part) with hle | hle
    · rw [min_eq_left hle]; exact h1.2.2.1
    · rw [min_eq_right hle]; exact h1.2.2.2
  · by_cases h2 : yDeg.1 = 1 ∧ part.length = n ∧
        kapDen * n ≤ 65536 * kapNum * dsCntB n part ∧
        kapDen * n ≤ 65536 * kapNum * (n - dsCntB n part)
    · have hm2 : mode = 2 := by unfold mode dsSepToCutMode; dsimp only; rw [if_neg h1, if_pos h2]
      have hC_eq : C = Finset.univ.filter fun v : Fin n =>
          let q := part.getD v.val (0, 0); q.1 = 0 ∧ q.2 = 0 := by
        ext v
        simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsSepToCutFn]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
        change (if (if mode = 1 then _ else if mode = 2 then
          decide ((part.getD v.val (0, 0)).1 = 0 ∧ (part.getD v.val (0, 0)).2 = 0) else _)
          then (1, 0) else (0, 1)) = (1, 0) ↔ _
        simp only [hm2, OfNat.ofNat_ne_one, ↓reduceIte]
        by_cases hq : (part.getD v.val (0, 0)).1 = 0 ∧ (part.getD v.val (0, 0)).2 = 0 <;> simp [hq]
      rw [hCc, hC_eq, ← hcB_eq]
      rcases le_total (dsCntB n part) (n - dsCntB n part) with hle | hle
      · rw [min_eq_left hle]; exact h2.2.2.1
      · rw [min_eq_right hle]; exact h2.2.2.2
    · have hm0 : mode = 0 := by unfold mode dsSepToCutMode; dsimp only; rw [if_neg h1, if_neg h2]
      have hC_eq : C = Finset.univ.filter fun v : Fin n => v.val < n / 2 := by
        ext v
        simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsSepToCutFn]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
        change (if (if mode = 1 then _ else if mode = 2 then _ else decide (v.val < n / 2))
          then (1, 0) else (0, 1)) = (1, 0) ↔ _
        simp only [hm0, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ↓reduceIte]
        by_cases hv : v.val < n / 2 <;> simp [hv]
      have hC_card : C.card = n / 2 := by
        rw [hC_eq]
        have hbij : (Finset.univ.filter fun v : Fin n => v.val < n / 2).card =
            (Finset.range (n / 2)).card := by
          refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun _ _ _ _ h => Fin.ext h)
            (fun i hi => ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩, ?_, rfl⟩)
          · exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩
        rw [hbij, Finset.card_range]
      rw [hCc, hC_card]
      have hmin_ge : n / 2 ≤ min (n / 2) (n - n / 2) := le_min le_rfl (by omega)
      have h3 : n ≤ 3 * (n / 2) := by omega
      have h4 : kapDen * n ≤ 3 * kapNum * (n / 2) := by
        calc kapDen * n ≤ kapNum * n := Nat.mul_le_mul_right n hkap
          _ ≤ kapNum * (3 * (n / 2)) := Nat.mul_le_mul_left kapNum h3
          _ = 3 * kapNum * (n / 2) := by ring
      have h5 : 3 * kapNum * (n / 2) ≤ 65536 * kapNum * min (n / 2) (n - n / 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right kapNum (by decide)) hmin_ge
      exact h4.trans h5

theorem dsSepToCut_boundary_le (J : DegreeRoundData) {Γ : SimpleGraph (Fin J.core.d.n)}
    (hJ : J.Valid Γ) {yDeg : Output} (hy1 : yDeg.1 = 1)
    (hacc : J.AcceptsDegreeSep Γ yDeg.2.2.1) :
    let y := dsSepToCutFn ((J.core.d.n, J.core.kapNum, J.core.kapDen), yDeg)
    let C : Finset (Fin J.core.d.n) := Output.cutSet y
    min ((J.core.d.toDigraph.outBoundary C).card : ℝ)
        ((J.core.d.toDigraph.outBoundary Cᶜ).card : ℝ) ≤
      3072 * degreeSepPotential Γ J.ellReal := by
  intro y C
  set G := J.core.d.toDigraph
  set part := yDeg.2.2.1
  set A := J.leftSet part
  set B := J.rightSet part
  set S := J.sepSet part
  have hn2 : 2 ≤ J.core.d.n := hJ.core_valid.d_valid.n_ge_two
  have hkap_pos : 0 < J.core.kapDen := hJ.core_valid.kapDen_pos
  have hkap_ge1 : (1 : ℝ) ≤ J.core.kappaReal := hJ.core_valid.kappaReal_ge_one
  have hkap_nat : J.core.kapDen ≤ J.core.kapNum := by
    unfold RoundCoreData.kappaReal at hkap_ge1
    have hpos : (0 : ℝ) < (J.core.kapDen : ℝ) := by exact_mod_cast hkap_pos
    have h1 := (one_le_div hpos).mp hkap_ge1
    exact_mod_cast h1
  obtain ⟨hpart_len, hpart_vals, hno_edge, hA_hi, hB_hi, hS_card⟩ := hacc
  have hcA_eq : dsCntA J.core.d.n part = A.card := by
    unfold dsCntA A DegreeRoundData.leftSet
    have hfold : ∀ k : ℕ, (List.range k).foldl (fun acc v =>
        let q := part.getD v (0, 0); acc + if q.1 = 1 ∧ q.2 = 0 then 1 else 0) 0 =
        ∑ v ∈ Finset.range k, if (part.getD v (0, 0)).1 = 1 ∧ (part.getD v (0, 0)).2 = 0 then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih, Finset.sum_range_succ]
    rw [hfold J.core.d.n, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole]
    refine congrArg Finset.card ?_
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases part.getD v.val (0, 0) with ⟨a, b⟩; simp [Prod.mk.injEq]
  have hcB_eq : dsCntB J.core.d.n part = B.card := by
    unfold dsCntB B DegreeRoundData.rightSet
    have hfold : ∀ k : ℕ, (List.range k).foldl (fun acc v =>
        let q := part.getD v (0, 0); acc + if q.1 = 0 ∧ q.2 = 0 then 1 else 0) 0 =
        ∑ v ∈ Finset.range k, if (part.getD v (0, 0)).1 = 0 ∧ (part.getD v (0, 0)).2 = 0 then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih, Finset.sum_range_succ]
    rw [hfold J.core.d.n, ← Fin.sum_univ_eq_sum_range, Finset.sum_boole]
    refine congrArg Finset.card ?_
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases part.getD v.val (0, 0) with ⟨a, b⟩; simp [Prod.mk.injEq]
  have hpart_disj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v hvA hvB
    have h1 := (Finset.mem_filter.mp hvA).2; have h2 := (Finset.mem_filter.mp hvB).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hpart_disj_AS : Disjoint A S := by
    rw [Finset.disjoint_left]; intro v hvA hvS
    have h1 := (Finset.mem_filter.mp hvA).2; have h2 := (Finset.mem_filter.mp hvS).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hpart_disj_BS : Disjoint B S := by
    rw [Finset.disjoint_left]; intro v hvB hvS
    have h1 := (Finset.mem_filter.mp hvB).2; have h2 := (Finset.mem_filter.mp hvS).2
    rw [h1] at h2; exact absurd h2 (by decide)
  have hpart_sum : A.card + B.card + S.card = J.core.d.n := by
    have hunion : A ∪ B ∪ S = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hpart_vals v with h | h | h
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hpart_disj_AS, hpart_disj_BS⟩)
    have h2 := Finset.card_union_of_disjoint hpart_disj_AB
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- `A` and `B` both satisfy the upper balance inequality `kapDen * n ≤ 65536 * kapNum * (n - card)`.
  have hA_compl_bal : J.core.kapDen * J.core.d.n ≤ 65536 * J.core.kapNum * (J.core.d.n - A.card) := by
    have hpos : (0 : ℝ) < (J.core.kapDen : ℝ) := by exact_mod_cast hkap_pos
    have hkn_pos : (0 : ℝ) < (J.core.kapNum : ℝ) := by exact_mod_cast (by omega : 0 < J.core.kapNum)
    have hle : A.card ≤ J.core.d.n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin J.core.d.n)
    have hreal : (J.core.kapDen : ℝ) * (J.core.d.n : ℝ) ≤
        65536 * (J.core.kapNum : ℝ) * ((J.core.d.n - A.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
      unfold RoundCoreData.kappaReal at hA_hi
      have h1 : (J.core.d.n : ℝ) / (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ))) ≤
          (J.core.d.n : ℝ) - (A.card : ℝ) := by
        linarith [show (1 - 1 / (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ)))) * (J.core.d.n : ℝ) =
          (J.core.d.n : ℝ) - (J.core.d.n : ℝ) / (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ))) by ring]
      have hden_pos : (0 : ℝ) < 65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ)) := by positivity
      have h2 := (div_le_iff₀ hden_pos).mp h1
      have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt hpos)
      field_simp [ne_of_gt hpos] at h4 ⊢
      linarith
    exact_mod_cast hreal
  have hB_compl_bal : J.core.kapDen * J.core.d.n ≤ 65536 * J.core.kapNum * (J.core.d.n - B.card) := by
    have hpos : (0 : ℝ) < (J.core.kapDen : ℝ) := by exact_mod_cast hkap_pos
    have hkn_pos : (0 : ℝ) < (J.core.kapNum : ℝ) := by exact_mod_cast (by omega : 0 < J.core.kapNum)
    have hle : B.card ≤ J.core.d.n := (Finset.card_le_univ B).trans_eq (Fintype.card_fin J.core.d.n)
    have hreal : (J.core.kapDen : ℝ) * (J.core.d.n : ℝ) ≤
        65536 * (J.core.kapNum : ℝ) * ((J.core.d.n - B.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
      unfold RoundCoreData.kappaReal at hB_hi
      have h1 : (J.core.d.n : ℝ) / (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ))) ≤
          (J.core.d.n : ℝ) - (B.card : ℝ) := by
        linarith [show (1 - 1 / (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ)))) * (J.core.d.n : ℝ) =
          (J.core.d.n : ℝ) - (J.core.d.n : ℝ) / (65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ))) by ring]
      have hden_pos : (0 : ℝ) < 65536 * ((J.core.kapNum : ℝ) / (J.core.kapDen : ℝ)) := by positivity
      have h2 := (div_le_iff₀ hden_pos).mp h1
      have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt hpos)
      field_simp [ne_of_gt hpos] at h4 ⊢
      linarith
    exact_mod_cast hreal
  -- `G.outBoundary A ⊆ S` and `G.outBoundary B ⊆ S` since no `Γ`-edge crosses `(A, B)`.
  have hbd_A : (G.outBoundary A).card ≤ S.card := by
    refine Finset.card_le_card fun v hv => ?_
    simp only [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outBoundary,
      Finset.mem_filter, Finset.mem_compl] at hv
    rcases hv with ⟨hv_notA, e, huA, hhe⟩
    have hadj : Γ.Adj (G.tail e) v := hhe ▸ hJ.bidirected.adj_of_arc e
    rcases hpart_vals v with hS | hA | hB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    · exact False.elim (hv_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩))
    · exact False.elim (hno_edge (G.tail e) huA v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩) hadj)
  have hbd_B : (G.outBoundary B).card ≤ S.card := by
    refine Finset.card_le_card fun v hv => ?_
    simp only [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outBoundary,
      Finset.mem_filter, Finset.mem_compl] at hv
    rcases hv with ⟨hv_notB, e, huB, hhe⟩
    have hadj : Γ.Adj v (G.tail e) := (hhe ▸ hJ.bidirected.adj_of_arc e).symm
    rcases hpart_vals v with hS | hA | hB
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    · exact False.elim (hno_edge v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩) (G.tail e) huB hadj)
    · exact False.elim (hv_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩))
  -- Case split on `mode`.
  set mode := dsSepToCutMode J.core.d.n J.core.kapNum J.core.kapDen yDeg
  have hS2 : (2 : ℝ) * (S.card : ℝ) ≤ 3072 * degreeSepPotential Γ J.ellReal := by linarith
  by_cases hA_lo : J.core.kapDen * J.core.d.n ≤ 65536 * J.core.kapNum * A.card
  · have hm1 : mode = 1 := by
      unfold mode dsSepToCutMode; dsimp only; rw [hcA_eq, if_pos ⟨hy1, hpart_len, hA_lo, hA_compl_bal⟩]
    have hC_eq : C = A := by
      ext v
      simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsSepToCutFn, A,
        DegreeRoundData.leftSet]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      change (if (if mode = 1 then decide ((part.getD v.val (0, 0)).1 = 1 ∧ (part.getD v.val (0, 0)).2 = 0)
        else _) then (1, 0) else (0, 1)) = (1, 0) ↔ _
      rw [hm1, if_pos rfl]
      rcases part.getD v.val (0, 0) with ⟨a, b⟩
      by_cases hq : a = 1 ∧ b = 0 <;> simp [hq]
    have h1 : min ((G.outBoundary C).card : ℝ) ((G.outBoundary Cᶜ).card : ℝ) ≤ (S.card : ℝ) := by
      rw [hC_eq]; exact (min_le_left _ _).trans (by exact_mod_cast hbd_A)
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  · by_cases hB_lo : J.core.kapDen * J.core.d.n ≤ 65536 * J.core.kapNum * B.card
    · have hm2 : mode = 2 := by
        unfold mode dsSepToCutMode; dsimp only
        rw [hcA_eq, hcB_eq, if_neg (fun h => hA_lo h.2.2.1),
          if_pos ⟨hy1, hpart_len, hB_lo, hB_compl_bal⟩]
      have hC_eq : C = B := by
        ext v
        simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsSepToCutFn, B,
          DegreeRoundData.rightSet]
        rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
        change (if (if mode = 1 then _ else if mode = 2 then
          decide ((part.getD v.val (0, 0)).1 = 0 ∧ (part.getD v.val (0, 0)).2 = 0) else _)
          then (1, 0) else (0, 1)) = (1, 0) ↔ _
        simp only [hm2, OfNat.ofNat_ne_one, ↓reduceIte]
        rcases part.getD v.val (0, 0) with ⟨a, b⟩
        by_cases hq : a = 0 ∧ b = 0 <;> simp [hq]
      have h1 : min ((G.outBoundary C).card : ℝ) ((G.outBoundary Cᶜ).card : ℝ) ≤ (S.card : ℝ) := by
        rw [hC_eq]; exact (min_le_left _ _).trans (by exact_mod_cast hbd_B)
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
    · -- Both `A` and `B` are tiny, so `S` has size `≥ n / 2`, hence `min |∂⁺ C| |∂⁺ Cᶜ| ≤ n ≤ 2 |S|`.
      have hA_small : 65536 * A.card < J.core.d.n := by
        have hlt : 65536 * J.core.kapNum * A.card < J.core.kapDen * J.core.d.n := by omega
        have hmul : J.core.kapDen * (65536 * A.card) ≤ 65536 * J.core.kapNum * A.card := by
          have : J.core.kapDen * (65536 * A.card) = 65536 * J.core.kapDen * A.card := by ring
          rw [this]
          exact Nat.mul_le_mul_right A.card (Nat.mul_le_mul_left 65536 hkap_nat)
        have hlt2 : J.core.kapDen * (65536 * A.card) < J.core.kapDen * J.core.d.n := lt_of_le_of_lt hmul hlt
        exact Nat.lt_of_mul_lt_mul_left hlt2
      have hB_small : 65536 * B.card < J.core.d.n := by
        have hlt : 65536 * J.core.kapNum * B.card < J.core.kapDen * J.core.d.n := by omega
        have hmul : J.core.kapDen * (65536 * B.card) ≤ 65536 * J.core.kapNum * B.card := by
          have : J.core.kapDen * (65536 * B.card) = 65536 * J.core.kapDen * B.card := by ring
          rw [this]
          exact Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left 65536 hkap_nat)
        have hlt2 : J.core.kapDen * (65536 * B.card) < J.core.kapDen * J.core.d.n := lt_of_le_of_lt hmul hlt
        exact Nat.lt_of_mul_lt_mul_left hlt2
      have hn_le_2S : J.core.d.n ≤ 2 * S.card := by omega
      have hbd_le_n : (G.outBoundary C).card ≤ J.core.d.n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin J.core.d.n)
      have h1 : min ((G.outBoundary C).card : ℝ) ((G.outBoundary Cᶜ).card : ℝ) ≤ (2 : ℝ) * (S.card : ℝ) := by
        refine (min_le_left _ _).trans ?_
        have hnat : (G.outBoundary C).card ≤ 2 * S.card := hbd_le_n.trans hn_le_2S
        exact_mod_cast hnat
      exact h1.trans hS2

/-! ## Section 4.5: Compiled `O((n + m) log n)` Exact Bidirected & Uniform-Measure Checker -/

private abbrev DSBidirIn := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)
-- `((n, m), (tail, head, piNum))`

private def dsFwdEntryWord (z : (ℕ × ℕ) × (List ℕ × List ℕ)) (e : ℕ) : Entry :=
  (z.2.1.getD e 0 * z.1.1 + z.2.2.getD e 0, 0)

private def dsRevEntryWord (z : (ℕ × ℕ) × (List ℕ × List ℕ)) (e : ℕ) : Entry :=
  (z.2.2.getD e 0 * z.1.1 + z.2.1.getD e 0, 0)

private def dsEntryFillWork (z : (ℕ × ℕ) × (List ℕ × List ℕ)) : ℕ := 3 * z.1.2 + 4
private instance : Growth dsEntryFillWork := by unfold dsEntryFillWork; infer_instance

private noncomputable def dsFwdEntryReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      (z, (List.range z.1.2).map (dsFwdEntryWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) => z.1.2)
    dsFwdEntryWord, dsEntryFillWork,
    fill_cost (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) => z.1.2) dsFwdEntryWord)

private noncomputable def dsRevEntryReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) =>
      (z, (List.range z.1.2).map (dsRevEntryWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) => z.1.2)
    dsRevEntryWord, dsEntryFillWork,
    fill_cost (fun z : (ℕ × ℕ) × (List ℕ × List ℕ) => z.1.2) dsRevEntryWord)

private def dsLoopCheckStep (z : ℕ × List ℕ × List ℕ) (acc e : ℕ) : ℕ :=
  if acc = 1 ∧ z.2.1.getD e 0 ≠ z.2.2.getD e 0 then 1 else 0
private def dsLoopCheckWork (p : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dsLoopCheckWork := by unfold dsLoopCheckWork; infer_instance
private noncomputable def dsLoopCheckReg :
    VerifiedRegion (fun p : (ℕ × List ℕ × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dsLoopCheckStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ × List ℕ => z.1) dsLoopCheckStep,
    dsLoopCheckWork, foldPlan_cost (fun z : ℕ × List ℕ × List ℕ => z.1) dsLoopCheckStep)

private def dsStrictCheckStep (z : ℕ × List Entry) (acc i : ℕ) : ℕ :=
  if acc = 1 ∧ (z.2.getD i (0, 0)).1 < (z.2.getD (i + 1) (0, 0)).1 then 1 else 0
private def dsStrictCheckWork (p : (ℕ × List Entry) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dsStrictCheckWork := by unfold dsStrictCheckWork; infer_instance
private noncomputable def dsStrictCheckReg :
    VerifiedRegion (fun p : (ℕ × List Entry) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dsStrictCheckStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List Entry => z.1) dsStrictCheckStep,
    dsStrictCheckWork, foldPlan_cost (fun z : ℕ × List Entry => z.1) dsStrictCheckStep)

private def dsSymCheckStep (z : ℕ × List Entry × List Entry) (acc i : ℕ) : ℕ :=
  if acc = 1 ∧ (z.2.1.getD i (0, 0)).1 = (z.2.2.getD i (0, 0)).1 then 1 else 0
private def dsSymCheckWork (p : (ℕ × List Entry × List Entry) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dsSymCheckWork := by unfold dsSymCheckWork; infer_instance
private noncomputable def dsSymCheckReg :
    VerifiedRegion (fun p : (ℕ × List Entry × List Entry) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dsSymCheckStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List Entry × List Entry => z.1) dsSymCheckStep,
    dsSymCheckWork, foldPlan_cost (fun z : ℕ × List Entry × List Entry => z.1) dsSymCheckStep)

private def dsUnifCheckStep (z : (ℕ × ℕ) × List ℕ) (acc v : ℕ) : ℕ :=
  if acc = 1 ∧ z.2.getD v 0 = z.1.2 then 1 else 0
private def dsUnifCheckWork (p : ((ℕ × ℕ) × List ℕ) × ℕ) : ℕ := 4 * p.1.1.1 + 3
private instance : Growth dsUnifCheckWork := by unfold dsUnifCheckWork; infer_instance
private noncomputable def dsUnifCheckReg :
    VerifiedRegion (fun p : ((ℕ × ℕ) × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1.1).foldl (dsUnifCheckStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : (ℕ × ℕ) × List ℕ => z.1.1) dsUnifCheckStep,
    dsUnifCheckWork, foldPlan_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.1) dsUnifCheckStep)

/-- Exact closed-form checker returning `1` iff the graph is bidirected (no self-loops, no
parallel arcs, symmetric) AND `piNum` is constant across `0 .. n - 1`. -/
def dsCheckBidirUnifFn (p : DSBidirIn) : ℕ × DSBidirIn :=
  let n := p.1.1; let m := p.1.2
  let tail := p.2.1; let head := p.2.2.1; let piNum := p.2.2.2
  let fwd := (List.range m).map (dsFwdEntryWord ((n, m), (tail, head)))
  let rev := (List.range m).map (dsRevEntryWord ((n, m), (tail, head)))
  let fwdS := radixSort (n * n) fwd
  let revS := radixSort (n * n) rev
  let okLoop := (List.range m).foldl (dsLoopCheckStep (m, tail, head)) 1
  let okStrict := (List.range (m - 1)).foldl (dsStrictCheckStep (m - 1, fwdS)) 1
  let okSym := (List.range m).foldl (dsSymCheckStep (m, fwdS, revS)) 1
  let okUnif := (List.range n).foldl (dsUnifCheckStep ((n, piNum.getD 0 0), piNum)) 1
  let flag := if okLoop = 1 ∧ okStrict = 1 ∧ okSym = 1 ∧ okUnif = 1 then 1 else 0
  (flag, p)

private def dsBidirSortFn (p : DSBidirIn) : (List Entry × List Entry) × DSBidirIn :=
  let n := p.1.1; let m := p.1.2; let tail := p.2.1; let head := p.2.2.1
  let fwd := (List.range m).map (dsFwdEntryWord ((n, m), (tail, head)))
  let rev := (List.range m).map (dsRevEntryWord ((n, m), (tail, head)))
  ((radixSort (n * n) fwd, radixSort (n * n) rev), p)

private noncomputable def dsBidirSortReg : VerifiedRegion dsBidirSortFn :=
  ((verified_moving_action (fun p : DSBidirIn =>
      (((p.1.1, p.1.2), (p.2.1, p.2.2.1)), p.2.2.2)))
    |>.thenDo (dsFwdEntryReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List Entry) × List ℕ =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (dsRevEntryReg.first (List Entry × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × (List ℕ × List ℕ)) × List Entry) × (List Entry × List ℕ) =>
        let n := z.1.1.1.1
        ((n * n, z.2.1), (z.1.1, z.1.2, z.2.2))))
    |>.thenDo (radixSortRegion.first (((ℕ × ℕ) × (List ℕ × List ℕ)) × List Entry × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List Entry × (((ℕ × ℕ) × (List ℕ × List ℕ)) × List Entry × List ℕ) =>
        let n := z.2.1.1.1
        ((n * n, z.2.2.1), (z.1, z.2.1, z.2.2.2))))
    |>.thenDo (radixSortRegion.first (List Entry × ((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : List Entry × (List Entry × ((ℕ × ℕ) × (List ℕ × List ℕ)) × List ℕ) =>
        ((z.2.1, z.1), ((z.2.2.1.1, (z.2.2.1.2.1, z.2.2.1.2.2, z.2.2.2)) : DSBidirIn)))))
    |>.congr (fun _ => rfl)

private def dsBidirFoldFn (q : (List Entry × List Entry) × DSBidirIn) : ℕ × DSBidirIn :=
  let fwdS := q.1.1; let revS := q.1.2; let p := q.2
  let n := p.1.1; let m := p.1.2
  let tail := p.2.1; let head := p.2.2.1; let piNum := p.2.2.2
  let okLoop := (List.range m).foldl (dsLoopCheckStep (m, tail, head)) 1
  let okStrict := (List.range (m - 1)).foldl (dsStrictCheckStep (m - 1, fwdS)) 1
  let okSym := (List.range m).foldl (dsSymCheckStep (m, fwdS, revS)) 1
  let okUnif := (List.range n).foldl (dsUnifCheckStep ((n, piNum.getD 0 0), piNum)) 1
  let flag := if okLoop = 1 ∧ okStrict = 1 ∧ okSym = 1 ∧ okUnif = 1 then 1 else 0
  (flag, p)

private noncomputable def dsBidirFoldReg : VerifiedRegion dsBidirFoldFn :=
  ((verified_moving_action (fun q : (List Entry × List Entry) × DSBidirIn =>
      let nm := q.2.1; let th := (q.2.2.1, q.2.2.2.1)
      (((nm.2, th), (1 : ℕ)), (nm.1, q.1.1, q.1.2, q.2.2.2.2))))
    |>.thenDo (dsLoopCheckReg.first (ℕ × List Entry × List Entry × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × List Entry × List Entry × List ℕ) =>
        let m := z.1.1.1; let okL := z.1.2
        (((m - 1, z.2.2.1), (1 : ℕ)), (z.2.1, m, okL, z.1.1.2, z.2.2.2.1, z.2.2.2.2))))
    |>.thenDo (dsStrictCheckReg.first (ℕ × ℕ × ℕ × (List ℕ × List ℕ) × List Entry × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List Entry) × ℕ) ×
          (ℕ × ℕ × ℕ × (List ℕ × List ℕ) × List Entry × List ℕ) =>
        let m := z.2.2.1; let okS := z.1.2
        (((m, z.1.1.2, z.2.2.2.2.2.1), (1 : ℕ)),
         (z.2.1, z.2.2.2.1, okS, z.2.2.2.2.1, z.2.2.2.2.2.2))))
    |>.thenDo (dsSymCheckReg.first (ℕ × ℕ × ℕ × (List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List Entry × List Entry) × ℕ) × (ℕ × ℕ × ℕ × (List ℕ × List ℕ) × List ℕ) =>
        let n := z.2.1; let pi := z.2.2.2.2.2
        ((((n, pi.getD 0 0), pi), (1 : ℕ)), (z.1.1.1, z.2.2.1, z.2.2.2.1, z.1.2, z.2.2.2.2.1))))
    |>.thenDo (dsUnifCheckReg.first (ℕ × ℕ × ℕ × ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ × (List ℕ × List ℕ)) =>
        let n := z.1.1.1.1; let m := z.2.1
        let okL := z.2.2.1; let okS := z.2.2.2.1; let okSym := z.2.2.2.2.1; let okU := z.1.2
        let flag := if okL = 1 ∧ okS = 1 ∧ okSym = 1 ∧ okU = 1 then 1 else 0
        (flag, (((n, m), (z.2.2.2.2.2.1, z.2.2.2.2.2.2, z.1.1.2)) : DSBidirIn)))))
    |>.congr (fun _ => rfl)

/-- Compiled `O((n + m) log n)` region implementing `dsCheckBidirUnifFn` (keeping input `p`). -/
noncomputable def dsCheckBidirUnifReg : VerifiedRegion dsCheckBidirUnifFn :=
  (dsBidirSortReg.thenDo dsBidirFoldReg).congr (fun _ => rfl)

theorem dsCheckBidirUnifReg_cost (p : DSBidirIn) :
    dsCheckBidirUnifReg.plan.cost p ≤
      2 * ((p.1.1 * p.1.1).log2 + 1) * (11 * p.1.2 + 20) + 4 * p.1.1 + 18 * p.1.2 + 65 := by
  dsimp only [dsCheckBidirUnifReg, dsBidirSortReg, dsBidirFoldReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := p.1.1; set m := p.1.2
  have hr1 := radixSortRegion_cost (n * n) ((List.range m).map (dsFwdEntryWord ((n, m), (p.2.1, p.2.2.1))))
  have hr2 := radixSortRegion_cost (n * n) ((List.range m).map (dsRevEntryWord ((n, m), (p.2.1, p.2.2.1))))
  simp only [List.length_map, List.length_range] at hr1 hr2
  have h1 : dsFwdEntryReg.plan.cost ((n, m), (p.2.1, p.2.2.1)) = 3 * m + 4 := rfl
  have h2 : dsRevEntryReg.plan.cost ((n, m), (p.2.1, p.2.2.1)) = 3 * m + 4 := rfl
  have h3 : dsLoopCheckReg.plan.cost ((m, p.2.1, p.2.2.1), 1) = 4 * m + 3 := rfl
  have h4 : ∀ l, dsStrictCheckReg.plan.cost ((m - 1, l), 1) = 4 * (m - 1) + 3 := fun _ => rfl
  have h5 : ∀ l1 l2, dsSymCheckReg.plan.cost ((m, l1, l2), 1) = 4 * m + 3 := fun _ _ => rfl
  have h6 : dsUnifCheckReg.plan.cost (((n, p.2.2.2.getD 0 0), p.2.2.2), 1) = 4 * n + 3 := rfl
  have hsort_snd : (dsBidirSortFn p).2 = p := rfl
  rw [hsort_snd, h1, h2, h3, h4, h5, h6]
  have hmul : 2 * ((n * n).log2 + 1) * (11 * m + 20) =
      ((n * n).log2 + 1) * (11 * m + 20) + ((n * n).log2 + 1) * (11 * m + 20) := by ring
  omega

private theorem dsFoldAll_eq_one_iff (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (List.range N).foldl (fun acc i => if acc = 1 ∧ P i then 1 else 0) 1 = 1 ↔
      ∀ i < N, P i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · intro h
      have hsplit : (List.range N).foldl (fun acc i => if acc = 1 ∧ P i then 1 else 0) 1 = 1 ∧ P N := by
        by_contra hnot
        rw [if_neg hnot] at h
        exact absurd h (by decide)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (ih.mp hsplit.1) i hlt
      · subst heq; exact hsplit.2
    · intro h
      have h1 : (List.range N).foldl (fun acc i => if acc = 1 ∧ P i then 1 else 0) 1 = 1 :=
        ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi)
      rw [if_pos ⟨h1, h N (Nat.lt_succ_self N)⟩]

/-- Exact iff characterization of `dsCheckBidirUnifFn` on any valid `DirectedCutData`:
`flag = 1` iff `(d.toDigraph, d.toMeasure)` is bidirected for some simple graph `Γ` AND uniform. -/
theorem dsCheckBidirUnif_iff (d : DirectedCutData) (hd : d.Valid) :
    let p : DSBidirIn :=
      ((d.n, d.m), (List.ofFn fun e => (d.tail e).val,
        List.ofFn fun e => (d.head e).val, List.ofFn d.piNum))
    (dsCheckBidirUnifFn p).1 = 1 ↔
      (∃ Γ : SimpleGraph (Fin d.n), IsBidirectedOf d.toDigraph Γ) ∧
      (∀ v : Fin d.n, d.toMeasure hd v = 1 / (d.n : ℝ)) := by
  intro p
  set tailL := List.ofFn fun e : Fin d.m => (d.tail e).val
  set headL := List.ofFn fun e : Fin d.m => (d.head e).val
  set piL := List.ofFn d.piNum
  set fwd := (List.range d.m).map (dsFwdEntryWord ((d.n, d.m), (tailL, headL)))
  set rev := (List.range d.m).map (dsRevEntryWord ((d.n, d.m), (tailL, headL)))
  set fwdS := radixSort (d.n * d.n) fwd
  set revS := radixSort (d.n * d.n) rev
  have hn_pos : 0 < d.n := by have := hd.n_ge_two; omega
  have hfwd_len : fwd.length = d.m := by simp [fwd]
  have hrev_len : rev.length = d.m := by simp [rev]
  have hfwdS_perm : fwdS.Perm fwd := radixSort_perm (d.n * d.n) fwd
  have hrevS_perm : revS.Perm rev := radixSort_perm (d.n * d.n) rev
  have hfwdS_len : fwdS.length = d.m := hfwdS_perm.length_eq.trans hfwd_len
  have hrevS_len : revS.length = d.m := hrevS_perm.length_eq.trans hrev_len
  have hfwd_get : ∀ e : Fin d.m, fwd[e.val]'(by omega) = ((d.tail e).val * d.n + (d.head e).val, 0) := by
    intro e
    dsimp only [fwd]
    rw [List.getElem_map, List.getElem_range]
    unfold dsFwdEntryWord; dsimp only [tailL, headL]
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  have hrev_get : ∀ e : Fin d.m, rev[e.val]'(by omega) = ((d.head e).val * d.n + (d.tail e).val, 0) := by
    intro e
    dsimp only [rev]
    rw [List.getElem_map, List.getElem_range]
    unfold dsRevEntryWord; dsimp only [tailL, headL]
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  have hfwd_M : ∀ x ∈ fwd, x.1 ≤ d.n * d.n := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < d.m := by omega
    rw [hfwd_get ⟨i, hi'⟩]; dsimp only
    have h1 : (d.tail ⟨i, hi'⟩).val + 1 ≤ d.n := (d.tail ⟨i, hi'⟩).isLt
    have h2 : (d.head ⟨i, hi'⟩).val < d.n := (d.head ⟨i, hi'⟩).isLt
    nlinarith
  have hrev_M : ∀ x ∈ rev, x.1 ≤ d.n * d.n := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < d.m := by omega
    rw [hrev_get ⟨i, hi'⟩]; dsimp only
    have h1 : (d.head ⟨i, hi'⟩).val + 1 ≤ d.n := (d.head ⟨i, hi'⟩).isLt
    have h2 : (d.tail ⟨i, hi'⟩).val < d.n := (d.tail ⟨i, hi'⟩).isLt
    nlinarith
  have hpair_inj : ∀ u1 v1 u2 v2 : Fin d.n,
      u1.val * d.n + v1.val = u2.val * d.n + v2.val → u1 = u2 ∧ v1 = v2 := by
    intro u1 v1 u2 v2 heq
    have hv1 : v1.val < d.n := v1.isLt
    have hv2 : v2.val < d.n := v2.isLt
    have hdiv : u1.val = u2.val := by
      have h1 : (u1.val * d.n + v1.val) / d.n = u1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hv1, Nat.add_zero]
      have h2 : (u2.val * d.n + v2.val) / d.n = u2.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hv2, Nat.add_zero]
      have h3 := congrArg (· / d.n) heq
      rw [h1, h2] at h3
      exact h3
    exact ⟨Fin.ext hdiv, Fin.ext (by nlinarith)⟩
  have hflag_iff : (dsCheckBidirUnifFn p).1 = 1 ↔
      (∀ e : Fin d.m, d.tail e ≠ d.head e) ∧
      (∀ i (hi : i + 1 < d.m), (fwdS[i]'(by omega)).1 < (fwdS[i + 1]'(by omega)).1) ∧
      (∀ i (hi : i < d.m), (fwdS[i]'(by omega)).1 = (revS[i]'(by omega)).1) ∧
      (∀ v : Fin d.n, d.piNum v = d.piNum ⟨0, hn_pos⟩) := by
    unfold dsCheckBidirUnifFn; dsimp only
    have hite : ∀ (P : Prop) [Decidable P], (if P then (1 : ℕ) else 0) = 1 ↔ P := by
      intro P _; split_ifs with h <;> simp [h]
    rw [hite]
    have hL : (List.range d.m).foldl (dsLoopCheckStep (d.m, tailL, headL)) 1 = 1 ↔
        ∀ e : Fin d.m, d.tail e ≠ d.head e := by
      rw [show dsLoopCheckStep (d.m, tailL, headL) =
        fun acc i => if acc = 1 ∧ tailL.getD i 0 ≠ headL.getD i 0 then 1 else 0 from rfl,
        dsFoldAll_eq_one_iff]
      constructor
      · intro h e
        have h1 := h e.val e.isLt
        dsimp only [tailL, headL] at h1
        rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn] at h1
        exact fun heq => h1 (congrArg Fin.val heq)
      · intro h i hi
        dsimp only [tailL, headL]
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
        exact fun heq => h ⟨i, hi⟩ (Fin.ext heq)
    have hS : (List.range (d.m - 1)).foldl (dsStrictCheckStep (d.m - 1, fwdS)) 1 = 1 ↔
        ∀ i (hi : i + 1 < d.m), (fwdS[i]'(by omega)).1 < (fwdS[i + 1]'(by omega)).1 := by
      rw [show dsStrictCheckStep (d.m - 1, fwdS) =
        fun acc i => if acc = 1 ∧ (fwdS.getD i (0, 0)).1 < (fwdS.getD (i + 1) (0, 0)).1 then 1 else 0 from rfl,
        dsFoldAll_eq_one_iff]
      constructor
      · intro h i hi
        have h1 := h i (by omega)
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
      · intro h i hi
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact h i (by omega)
    have hSym : (List.range d.m).foldl (dsSymCheckStep (d.m, fwdS, revS)) 1 = 1 ↔
        ∀ i (hi : i < d.m), (fwdS[i]'(by omega)).1 = (revS[i]'(by omega)).1 := by
      rw [show dsSymCheckStep (d.m, fwdS, revS) =
        fun acc i => if acc = 1 ∧ (fwdS.getD i (0, 0)).1 = (revS.getD i (0, 0)).1 then 1 else 0 from rfl,
        dsFoldAll_eq_one_iff]
      constructor
      · intro h i hi
        have h1 := h i hi
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
      · intro h i hi
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact h i hi
    have hU : (List.range d.n).foldl (dsUnifCheckStep ((d.n, piL.getD 0 0), piL)) 1 = 1 ↔
        ∀ v : Fin d.n, d.piNum v = d.piNum ⟨0, hn_pos⟩ := by
      have h0 : piL.getD 0 0 = d.piNum ⟨0, hn_pos⟩ := by
        dsimp only [piL]; rw [List.getD_eq_getElem _ _ (by simp [hn_pos]), List.getElem_ofFn]
      rw [h0, show dsUnifCheckStep ((d.n, d.piNum ⟨0, hn_pos⟩), piL) =
        fun acc i => if acc = 1 ∧ piL.getD i 0 = d.piNum ⟨0, hn_pos⟩ then 1 else 0 from rfl,
        dsFoldAll_eq_one_iff]
      constructor
      · intro h v
        have h1 := h v.val v.isLt
        dsimp only [piL] at h1
        rwa [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn] at h1
      · intro h i hi
        dsimp only [piL]
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
        exact h ⟨i, hi⟩
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨hL.mp a, hS.mp b, hSym.mp c, hU.mp d⟩,
      fun ⟨a, b, c, d⟩ => ⟨hL.mpr a, hS.mpr b, hSym.mpr c, hU.mpr d⟩⟩
  -- Equivalence of uniform measure with constant `piNum`.
  have hunif_iff : (∀ v : Fin d.n, d.piNum v = d.piNum ⟨0, hn_pos⟩) ↔
      (∀ v : Fin d.n, d.toMeasure hd v = 1 / (d.n : ℝ)) := by
    have hnR : (d.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : d.n ≠ 0)
    have hTR : (d.piTotal : ℝ) ≠ 0 := by have := hd.piTotal_pos; exact_mod_cast (by omega : d.piTotal ≠ 0)
    constructor
    · intro h v
      have hT : d.piTotal = d.n * d.piNum ⟨0, hn_pos⟩ := by
        unfold DirectedCutData.piTotal
        calc ∑ u : Fin d.n, d.piNum u = ∑ _u : Fin d.n, d.piNum ⟨0, hn_pos⟩ :=
              Finset.sum_congr rfl fun u _ => h u
          _ = d.n * d.piNum ⟨0, hn_pos⟩ := by simp
      have hp0 : (d.piNum ⟨0, hn_pos⟩ : ℝ) ≠ 0 := by
        have := hd.pi_pos ⟨0, hn_pos⟩; exact_mod_cast (by omega : d.piNum ⟨0, hn_pos⟩ ≠ 0)
      unfold DirectedCutData.toMeasure DirectedSpectralData.toMeasure DirectedCutData.toSpectralData
      change (d.piNum v : ℝ) / (d.piTotal : ℝ) = 1 / (d.n : ℝ)
      rw [h v, hT]; push_cast; field_simp [hp0, hnR]
    · intro h v
      have hv := h v
      have h0 := h ⟨0, hn_pos⟩
      have heq : (d.piNum v : ℝ) / (d.piTotal : ℝ) = (d.piNum ⟨0, hn_pos⟩ : ℝ) / (d.piTotal : ℝ) :=
        hv.trans h0.symm
      have heq' : (d.piNum v : ℝ) = (d.piNum ⟨0, hn_pos⟩ : ℝ) := (div_left_inj' hTR).mp heq
      exact_mod_cast heq'
  rw [hflag_iff]
  constructor
  · rintro ⟨hLoop, hStrict, hSym, hUnif⟩
    refine ⟨?_, hunif_iff.mp hUnif⟩
    -- Build `Γ` from `fwdS` strictness + `fwdS.map fst = revS.map fst`.
    have hmap_eq : fwdS.map Prod.fst = revS.map Prod.fst := by
      apply List.ext_getElem (by simp [hfwdS_len, hrevS_len])
      intro i hi1 _
      have hi : i < d.m := by simpa [hfwdS_len] using hi1
      simp only [List.getElem_map]
      exact hSym i hi
    have hperm_fst : (fwd.map Prod.fst).Perm (rev.map Prod.fst) :=
      (hfwdS_perm.map Prod.fst).symm.trans (hmap_eq ▸ (hrevS_perm.map Prod.fst))
    have hfwdS_nodup : (fwdS.map Prod.fst).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j heq
      have hmono : ∀ a b (ha : a < d.m) (hb : b < d.m), a < b →
          (fwdS[a]'(by omega)).1 < (fwdS[b]'(by omega)).1 := by
        intro a b ha hb hab
        induction b with
        | zero => omega
        | succ b ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq'
          · exact lt_trans (ih (by omega) hlt) (hStrict b (by omega))
          · subst heq'; exact hStrict a (by omega)
      simp only [List.getElem_map] at heq
      have hi' : i.val < d.m := by have := i.isLt; simp [hfwdS_len] at this; exact this
      have hj' : j.val < d.m := by have := j.isLt; simp [hfwdS_len] at this; exact this
      rcases lt_trichotomy i.val j.val with hlt | heq_val | hgt
      · exact absurd heq (ne_of_lt (hmono i.val j.val hi' hj' hlt))
      · exact Fin.ext heq_val
      · exact absurd heq.symm (ne_of_lt (hmono j.val i.val hj' hi' hgt))
    have hfwd_nodup : (fwd.map Prod.fst).Nodup := (hfwdS_perm.map Prod.fst).nodup_iff.mp hfwdS_nodup
    have hrev_ex : ∀ e : Fin d.m, ∃ e' : Fin d.m, d.tail e' = d.head e ∧ d.head e' = d.tail e := by
      intro e
      have hmem_rev : (d.head e).val * d.n + (d.tail e).val ∈ rev.map Prod.fst := by
        rw [List.mem_iff_getElem]
        refine ⟨e.val, by simp [hrev_len, e.isLt], ?_⟩
        rw [List.getElem_map, hrev_get e]
      have hmem_fwd : (d.head e).val * d.n + (d.tail e).val ∈ fwd.map Prod.fst :=
        hperm_fst.symm.subset hmem_rev
      rcases List.mem_iff_getElem.mp hmem_fwd with ⟨i, hi, heq⟩
      have hi' : i < d.m := by simpa [hfwd_len] using hi
      rw [List.getElem_map, hfwd_get ⟨i, hi'⟩] at heq
      obtain ⟨ht, hh⟩ := hpair_inj (d.tail ⟨i, hi'⟩) (d.head ⟨i, hi'⟩) (d.head e) (d.tail e) heq
      exact ⟨⟨i, hi'⟩, ht, hh⟩
    let Γ : SimpleGraph (Fin d.n) :=
      { Adj := fun u v => ∃ e : Fin d.m, d.tail e = u ∧ d.head e = v
        symm := ⟨fun u v h => by rcases h with ⟨e, rfl, rfl⟩; exact hrev_ex e⟩
        loopless := ⟨fun u h => by rcases h with ⟨e, hu1, hu2⟩; exact hLoop e (hu1.trans hu2.symm)⟩ }
    refine ⟨Γ, { adj_of_arc := fun e => ⟨e, rfl, rfl⟩, exists_arc := fun _ _ h => h, injective := ?_ }⟩
    intro e1 e2 ht hh
    change d.tail e1 = d.tail e2 at ht
    change d.head e1 = d.head e2 at hh
    have hidx := (List.nodup_iff_injective_getElem.mp hfwd_nodup)
      (a₁ := ⟨e1.val, by simp [hfwd_len, e1.isLt]⟩)
      (a₂ := ⟨e2.val, by simp [hfwd_len, e2.isLt]⟩) (by
        simp only [List.getElem_map, hfwd_get e1, hfwd_get e2, ht, hh])
    have hval : e1.val = e2.val := by simpa using congrArg Fin.val hidx
    exact Fin.ext hval
  · rintro ⟨⟨Γ, hB⟩, hUnif⟩
    refine ⟨fun e => Γ.ne_of_adj (hB.adj_of_arc e), ?_, ?_, hunif_iff.mpr hUnif⟩
    · have hnd : (fwd.map Prod.fst).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro i j heq
        have hi' : i.val < d.m := by have := i.isLt; simp [hfwd_len] at this; exact this
        have hj' : j.val < d.m := by have := j.isLt; simp [hfwd_len] at this; exact this
        simp only [List.getElem_map, hfwd_get ⟨i.val, hi'⟩, hfwd_get ⟨j.val, hj'⟩] at heq
        obtain ⟨ht, hh⟩ := hpair_inj _ _ _ _ heq
        have heq_e := hB.injective ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ ht hh
        have hval : i.val = j.val := by simpa using congrArg Fin.val heq_e
        exact Fin.ext hval
      have hpw := radixSort_strict (d.n * d.n) fwd hfwd_M hnd
      intro i hi
      exact (List.pairwise_iff_getElem.mp hpw) i (i + 1)
        (by rw [show radixSort (d.n * d.n) fwd = fwdS from rfl, hfwdS_len]; omega)
        (by rw [show radixSort (d.n * d.n) fwd = fwdS from rfl, hfwdS_len]; omega)
        (Nat.lt_succ_self i)
    · -- `fwd.map fst` and `rev.map fst` are permutations of each other via the arc-reversal bijection.
      classical
      have hrev_fn : ∀ e : Fin d.m, ∃! e' : Fin d.m, d.tail e' = d.head e ∧ d.head e' = d.tail e := by
        intro e
        obtain ⟨e', ht', hh'⟩ := hB.exists_arc (d.head e) (d.tail e) (hB.adj_of_arc e).symm
        exact ⟨e', ⟨ht', hh'⟩, fun e'' ⟨ht'', hh''⟩ => hB.injective e'' e' (ht''.trans ht'.symm) (hh''.trans hh'.symm)⟩
      let σ : Fin d.m → Fin d.m := fun e => Classical.choose (hrev_fn e)
      have hσ_spec : ∀ e : Fin d.m, d.tail (σ e) = d.head e ∧ d.head (σ e) = d.tail e :=
        fun e => (Classical.choose_spec (hrev_fn e)).1
      have hσ_inj : Function.Injective σ := by
        intro e1 e2 heq
        have h1 := hσ_spec e1; have h2 := hσ_spec e2
        rw [heq] at h1
        exact hB.injective e1 e2 (h1.2.symm.trans h2.2) (h1.1.symm.trans h2.1)
      have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
      let eσ : Fin d.m ≃ Fin d.m := Equiv.ofBijective σ hσ_bij
      have hperm_fst : (fwd.map Prod.fst).Perm (rev.map Prod.fst) := by
        rw [List.perm_iff_count]
        intro a
        have hcnt : ∀ (f : Fin d.m → ℕ) (l : List Entry), (hl : l.length = d.m) →
            (∀ e : Fin d.m, (l[e.val]'(by rw [hl]; exact e.isLt)).1 = f e) →
            (l.map Prod.fst).count a = (Finset.univ.filter fun e : Fin d.m => f e = a).card := by
          intro f l hl hget
          have hl_eq : l.map Prod.fst = List.ofFn f := by
            apply List.ext_getElem (by simp [hl])
            intro i hi1 _; have hi : i < d.m := by simpa [hl] using hi1
            rw [List.getElem_map, List.getElem_ofFn]; exact hget ⟨i, hi⟩
          rw [hl_eq]
          have hfin : (List.ofFn f).count a = ∑ e : Fin d.m, if f e = a then 1 else 0 := by
            rw [List.count_eq_countP, List.countP_eq_length_filter]
            have : ∀ {k : ℕ} (g : Fin k → ℕ),
                ((List.ofFn g).filter (fun x => x == a)).length =
                  ∑ e : Fin k, if g e = a then 1 else 0 := by
              intro k
              induction k with
              | zero => intro g; simp
              | succ k ih =>
                intro g
                rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
                by_cases h0 : g 0 = a
                · simp [h0, ih, Nat.add_comm]
                · simp [h0, ih]
            exact this f
          rw [hfin, Finset.sum_boole]
          rfl
        rw [hcnt (fun e => (d.tail e).val * d.n + (d.head e).val) fwd hfwd_len
              (fun e => by rw [hfwd_get e]),
            hcnt (fun e => (d.head e).val * d.n + (d.tail e).val) rev hrev_len
              (fun e => by rw [hrev_get e])]
        refine Finset.card_bij (fun e _ => eσ.symm e) (fun e he => ?_) (fun _ _ _ _ h => eσ.symm.injective h)
          (fun e he => ⟨eσ e, ?_, eσ.symm_apply_apply e⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have h1 := hσ_spec (eσ.symm e)
          have h2 : σ (eσ.symm e) = e := eσ.apply_symm_apply e
          rw [h2] at h1
          rwa [← h1.1, ← h1.2]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have h1 := hσ_spec e
          change (d.tail (σ e)).val * d.n + (d.head (σ e)).val = a
          rwa [h1.1, h1.2]
      have hperm_sorted : (fwdS.map Prod.fst).Perm (revS.map Prod.fst) :=
        (hfwdS_perm.map Prod.fst).trans (hperm_fst.trans (hrevS_perm.map Prod.fst).symm)
      have hpw1 : (fwdS.map Prod.fst).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr (radixSort_sorted (d.n * d.n) fwd hfwd_M)
      have hpw2 : (revS.map Prod.fst).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr (radixSort_sorted (d.n * d.n) rev hrev_M)
      have hlist_eq : fwdS.map Prod.fst = revS.map Prod.fst :=
        hperm_sorted.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
      intro i hi
      have hget := congrArg (fun l => l.getD i 0) hlist_eq
      rwa [List.getD_eq_getElem _ _ (by simp [hfwdS_len, hi]), List.getElem_map,
        List.getD_eq_getElem _ _ (by simp [hrevS_len, hi]), List.getElem_map] at hget

/-! ## Section 5: Dual-to-Length Extraction & Compiled `spectralDegreeSignCoreRegion` -/

/-- Pure-mathematics bridge from a valid `DualCertData` output `out` on a bidirected graph
`(I_unif, Γ)` with vertex-only capacities `c_sub` (`0 < cV(v) ≤ 2`, `cE = ∞`) to a valid
`DegreeRoundData` `J` whose rational vertex lengths `ℓ(v)` satisfy BOTH:
1. `J.Valid Γ` (exact Lipschitz condition `√(sqDist (normalizeEmbed π f) u v) ≤ (ℓ u + ℓ v) / 2`), and
2. Energy bound `∑ v, cV(v) * ℓ(v)² ≤ 16 * embedCost G c_sub (normalizeEmbed π f) + 9 * I_unif.deltaReal`. -/
theorem dsDualToEll_lip_and_energy
    (I_unif : RoundCoreData) (hIu : I_unif.Valid)
    {Γ : SimpleGraph (Fin I_unif.d.n)}
    (hBidir : IsBidirectedOf I_unif.d.toDigraph Γ)
    (hUnif : ∀ v : Fin I_unif.d.n, I_unif.d.toMeasure hIu.d_valid v = 1 / (I_unif.d.n : ℝ))
    (d_sub : DirectedCutData) (hd_sub : d_sub.Valid)
    (hn_eq : d_sub.n = I_unif.d.n) (hm_eq : d_sub.m = I_unif.d.m)
    (htail_eq : ∀ e : Fin d_sub.m, (d_sub.tail e).val = (I_unif.d.tail (Fin.cast hm_eq e)).val)
    (hhead_eq : ∀ e : Fin d_sub.m, (d_sub.head e).val = (I_unif.d.head (Fin.cast hm_eq e)).val)
    (hcE_zero : ∀ e : Fin d_sub.m, d_sub.cENum e = 0)
    (hcV_pos : ∀ v : Fin d_sub.n, 1 ≤ d_sub.cVNum v)
    (hcV_le2 : ∀ v : Fin d_sub.n, (d_sub.cVNum v : ℝ) / (d_sub.U : ℝ) ≤ 2)
    (I_dc : DualCertData) (hIdc : I_dc.Valid)
    (hIdc_d : I_dc.d = d_sub)
    (hIdc_Dell : I_dc.D_ell =
      let norm := roundComputeNorm I_unif.toFlat
      norm.1.2.2.2.2.1 * norm.1.2.2.2.2.1 * (I_unif.embedDen * I_unif.embedDen))
    (hIdc_ell : ∀ e : Fin I_dc.d.m,
      I_dc.ellNum e =
        let norm := roundComputeNorm I_unif.toFlat
        norm.1.2.2.2.1 * norm.1.2.2.2.1 *
          dsRawArcSq I_unif (Fin.cast (by rw [hIdc_d, hm_eq]) e))
    (hIdc_delta : I_dc.deltaReal = I_unif.deltaReal)
    (out : DualCertOut) (hAcc : I_dc.Accepts hIdc out)
    (yV : List ℕ)
    (hyV_cov : ∀ e : Fin I_unif.d.m,
      let norm := roundComputeNorm I_unif.toFlat
      let qNum := norm.1.2.2.2.1
      let D_ell := I_dc.D_ell
      let D_phi := out.1.2
      (qNum * qNum * dsRawArcSq I_unif e) * D_phi +
        D_ell * (out.2.1.getD (I_unif.d.head e).val 0 + out.2.2.getD (I_unif.d.tail e).val 0) -
        D_ell * (out.2.1.getD (I_unif.d.tail e).val 0 + out.2.2.getD (I_unif.d.head e).val 0) ≤
        yV.getD (I_unif.d.head e).val 0)
    (hyV_up : ∀ (v : Fin I_unif.d.n) (B : ℕ),
      (∀ e : Fin I_unif.d.m, I_unif.d.head e = v →
        let norm := roundComputeNorm I_unif.toFlat
        let qNum := norm.1.2.2.2.1
        let D_ell := I_dc.D_ell
        let D_phi := out.1.2
        (qNum * qNum * dsRawArcSq I_unif e) * D_phi +
          D_ell * (out.2.1.getD v.val 0 + out.2.2.getD (I_unif.d.tail e).val 0) -
          D_ell * (out.2.1.getD (I_unif.d.tail e).val 0 + out.2.2.getD v.val 0) ≤ B) →
      yV.getD v.val 0 ≤ B) :
    let D_L := 6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen
    let Dy := I_dc.D_ell * out.1.2
    let ellNum : Fin I_unif.d.n → ℕ := fun v =>
      Nat.sqrt (4 * D_L * D_L * yV.getD v.val 0 / Dy + 1) + 1
    let J : DegreeRoundData := { core := I_unif, ellNum := ellNum, ellDen := D_L }
    J.Valid Γ ∧
    ∑ v : Fin d_sub.n, ((d_sub.cVNum v : ℝ) / (d_sub.U : ℝ)) *
        (J.ellReal (Fin.cast hn_eq v)) ^ 2 ≤
      16 * embedCost d_sub.toDigraph (d_sub.toCapacities hd_sub)
        (fun v => normalizeEmbed (I_unif.d.toMeasure hIu.d_valid)
          I_unif.toEmbedding (Fin.cast hn_eq v)) +
        9 * I_unif.deltaReal := by
  intro D_L Dy ellNum J
  have hnorm := roundComputeNorm_spec I_unif hIu
  set norm := roundComputeNorm I_unif.toFlat
  set qNum := norm.1.2.2.2.1
  set qDen := norm.1.2.2.2.2.1
  set fNorm := normalizeEmbed (I_unif.d.toMeasure hIu.d_valid) I_unif.toEmbedding
  set fTilde := roundScaledEmbed I_unif
  obtain ⟨hDphi_pos, _, _, yV_r, yE_r, hcert, hobj⟩ := hAcc
  have hDell_pos : (0 : ℝ) < (I_dc.D_ell : ℝ) := by exact_mod_cast hIdc.D_ell_pos
  have hDphi_Rpos : (0 : ℝ) < (out.1.2 : ℝ) := by exact_mod_cast hDphi_pos
  have hDy_pos : 0 < Dy := Nat.mul_pos hIdc.D_ell_pos hDphi_pos
  have hDy_Rpos : (0 : ℝ) < (Dy : ℝ) := by exact_mod_cast hDy_pos
  have hDL_pos : 1 ≤ D_L := by
    have hR : 1 ≤ d_sub.R := by unfold DirectedCutData.R; omega
    have hdd : 1 ≤ I_unif.deltaDen := hIu.deltaDen_pos
    have : 1 ≤ 6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) hR) hdd
    exact this
  have hDL_Rpos : (0 : ℝ) < (D_L : ℝ) := by exact_mod_cast (by omega : 0 < D_L)
  -- `yV_star v = yV[v] / (D_ell * D_phi)`
  let yV_star : Fin I_unif.d.n → ℝ := fun v => (yV.getD v.val 0 : ℝ) / (Dy : ℝ)
  have hyV_star_nn : ∀ v : Fin I_unif.d.n, 0 ≤ yV_star v := fun v =>
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hDy_Rpos)
  -- Helper: real arc length `qNum^2 * dsRawArcSq I_unif e / D_ell = sqDist fTilde u v`.
  have hsq_eq : ∀ e : Fin I_unif.d.m,
      ((qNum * qNum * dsRawArcSq I_unif e : ℕ) : ℝ) / (I_dc.D_ell : ℝ) =
        sqDist fTilde (I_unif.d.tail e) (I_unif.d.head e) := by
    intro e
    rw [hIdc_Dell]
    exact dsRawArcSq_real I_unif hIu e
  -- 1. Covering inequality for `yV_star` on every arc `e : Fin I_unif.d.m`.
  have hcov_star : ∀ e : Fin I_unif.d.m,
      sqDist fTilde (I_unif.d.tail e) (I_unif.d.head e) +
        out.phi (I_unif.d.head e) - out.phi (I_unif.d.tail e) ≤ yV_star (I_unif.d.head e) := by
    intro e
    rw [← hsq_eq e]
    unfold DualCertOut.phi yV_star
    set a := (qNum * qNum * dsRawArcSq I_unif e) * out.1.2 +
      I_dc.D_ell * (out.2.1.getD (I_unif.d.head e).val 0 + out.2.2.getD (I_unif.d.tail e).val 0)
    set b := I_dc.D_ell * (out.2.1.getD (I_unif.d.tail e).val 0 + out.2.2.getD (I_unif.d.head e).val 0)
    have hsub_le : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
      by_cases hab : b ≤ a
      · rw [Nat.cast_sub hab]
      · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hab)
        rw [h0, Nat.cast_zero]
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_not_ge hab
        linarith
    have hnat : a - b ≤ yV.getD (I_unif.d.head e).val 0 := hyV_cov e
    have hreal : ((a - b : ℕ) : ℝ) ≤ (yV.getD (I_unif.d.head e).val 0 : ℝ) := by exact_mod_cast hnat
    have halg :
        ((qNum * qNum * dsRawArcSq I_unif e : ℕ) : ℝ) / (I_dc.D_ell : ℝ) +
          ((out.2.1.getD (I_unif.d.head e).val 0 : ℝ) - (out.2.2.getD (I_unif.d.head e).val 0 : ℝ)) / (out.1.2 : ℝ) -
          ((out.2.1.getD (I_unif.d.tail e).val 0 : ℝ) - (out.2.2.getD (I_unif.d.tail e).val 0 : ℝ)) / (out.1.2 : ℝ) =
        ((a : ℝ) - (b : ℝ)) / (Dy : ℝ) := by
      dsimp only [a, b, Dy]
      push_cast
      field_simp [ne_of_gt hDell_pos, ne_of_gt hDphi_Rpos]
      ring
    rw [halg]
    exact div_le_div_of_nonneg_right (hsub_le.trans hreal) (le_of_lt hDy_Rpos)
  -- 2. Relation `sqDist fTilde u v = normSq π fTilde * sqDist fNorm u v`, with `3/4 ≤ normSq π fTilde ≤ 1`.
  have hnorm_pos : 0 < normSq (I_unif.d.toMeasure hIu.d_valid) I_unif.toEmbedding := by
    have h1 := hnorm.2.1; have h2 := hnorm.2.2.1; have h3 := hnorm.2.2.2.2.2.2.2.1
    rw [← h3]; positivity
  have hsq_scale : ∀ u v : Fin I_unif.d.n,
      sqDist fTilde u v = normSq (I_unif.d.toMeasure hIu.d_valid) fTilde * sqDist fNorm u v := by
    intro u v
    set c : ℝ := (qNum : ℝ) / (qDen : ℝ)
    set s : ℝ := Real.sqrt (normSq (I_unif.d.toMeasure hIu.d_valid) I_unif.toEmbedding)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hnorm_pos
    have hs_sq : s ^ 2 = normSq (I_unif.d.toMeasure hIu.d_valid) I_unif.toEmbedding :=
      Real.sq_sqrt (le_of_lt hnorm_pos)
    have hns_tilde : normSq (I_unif.d.toMeasure hIu.d_valid) fTilde = c ^ 2 * s ^ 2 := by
      rw [hs_sq]
      unfold normSq vecNormSq fTilde roundScaledEmbed
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hterm : ∑ j : Fin I_unif.k, (c * I_unif.toEmbedding w j) ^ 2 =
          c ^ 2 * ∑ j : Fin I_unif.k, (I_unif.toEmbedding w j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      change (I_unif.d.toMeasure hIu.d_valid w) * (∑ j : Fin I_unif.k, (c * I_unif.toEmbedding w j) ^ 2) = _
      rw [hterm]; ring
    have hsq_t : sqDist fTilde u v = c ^ 2 * sqDist I_unif.toEmbedding u v := by
      unfold sqDist fTilde roundScaledEmbed
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (c * I_unif.toEmbedding u j - c * I_unif.toEmbedding v j) ^ 2 = _
      ring
    have hsq_n : sqDist fNorm u v = (1 / s ^ 2) * sqDist I_unif.toEmbedding u v := by
      unfold sqDist fNorm normalizeEmbed
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : s ≠ 0 := ne_of_gt hs_pos
      change (I_unif.toEmbedding u j / s - I_unif.toEmbedding v j / s) ^ 2 = _
      field_simp [hne]
    rw [hns_tilde, hsq_t, hsq_n]
    have hne : s ≠ 0 := ne_of_gt hs_pos
    field_simp [hne]
  have hns_lo : (3 : ℝ) / 4 ≤ normSq (I_unif.d.toMeasure hIu.d_valid) fTilde :=
    hnorm.2.2.2.2.2.2.2.2.2.1
  have hns_hi : normSq (I_unif.d.toMeasure hIu.d_valid) fTilde ≤ 1 :=
    hnorm.2.2.2.2.2.2.2.2.2.2.1
  -- 3. `J.ellReal v ^ 2 ≥ 4 * yV_star v` and `≤ 8 * yV_star v + 4 / D_L^2`.
  have hell_lb : ∀ v : Fin I_unif.d.n, 4 * yV_star v ≤ (J.ellReal v) ^ 2 := by
    intro v
    set A := 4 * D_L * D_L * yV.getD v.val 0 / Dy + 1
    have hlt : A < (Nat.sqrt A + 1) * (Nat.sqrt A + 1) := Nat.lt_succ_sqrt A
    have hdiv_lt : (4 * D_L * D_L * yV.getD v.val 0 : ℝ) / (Dy : ℝ) < (A : ℝ) := by
      have h1 := Nat.div_add_mod (4 * D_L * D_L * yV.getD v.val 0) Dy
      have h2 : (4 * D_L * D_L * yV.getD v.val 0) % Dy < Dy := Nat.mod_lt _ hDy_pos
      have hnat : 4 * D_L * D_L * yV.getD v.val 0 < A * Dy := by
        dsimp only [A]
        have : (4 * D_L * D_L * yV.getD v.val 0 / Dy + 1) * Dy =
            Dy * (4 * D_L * D_L * yV.getD v.val 0 / Dy) + Dy := by ring
        omega
      rw [div_lt_iff₀ hDy_Rpos]
      exact_mod_cast hnat
    have hsq_gt : (A : ℝ) ≤ ((ellNum v : ℕ) : ℝ) ^ 2 := by
      have h1 : A ≤ (Nat.sqrt A + 1) * (Nat.sqrt A + 1) := le_of_lt hlt
      have h2 : (A : ℝ) ≤ ((Nat.sqrt A + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast h1
      exact h2
    have h4 : 4 * (D_L : ℝ) ^ 2 * yV_star v ≤ ((ellNum v : ℕ) : ℝ) ^ 2 := by
      have hrew : 4 * (D_L : ℝ) ^ 2 * yV_star v =
          (4 * D_L * D_L * yV.getD v.val 0 : ℝ) / (Dy : ℝ) := by
        unfold yV_star; push_cast; ring
      rw [hrew]; exact (le_of_lt hdiv_lt).trans hsq_gt
    unfold DegreeRoundData.ellReal
    change 4 * yV_star v ≤ ((ellNum v : ℝ) / (D_L : ℝ)) ^ 2
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hDL_Rpos)]
    linarith
  have hell_ub : ∀ v : Fin I_unif.d.n, (J.ellReal v) ^ 2 ≤ 8 * yV_star v + 4 / (D_L : ℝ) ^ 2 := by
    intro v
    set A := 4 * D_L * D_L * yV.getD v.val 0 / Dy + 1
    have hsq_le : (Nat.sqrt A + 1) * (Nat.sqrt A + 1) ≤ 2 * A + 2 := by
      have h1 : Nat.sqrt A * Nat.sqrt A ≤ A := Nat.sqrt_le A
      have h2 : 2 * Nat.sqrt A ≤ Nat.sqrt A * Nat.sqrt A + 1 := by
        cases h : Nat.sqrt A with
        | zero => omega
        | succ s => nlinarith
      nlinarith
    have hA_le : (A : ℝ) ≤ 4 * (D_L : ℝ) ^ 2 * yV_star v + 1 := by
      dsimp only [A, yV_star]
      have h1 : ((4 * D_L * D_L * yV.getD v.val 0 / Dy : ℕ) : ℝ) ≤
          (4 * D_L * D_L * yV.getD v.val 0 : ℝ) / (Dy : ℝ) := by
        rw [le_div_iff₀ hDy_Rpos]
        exact_mod_cast Nat.div_mul_le_self (4 * D_L * D_L * yV.getD v.val 0) Dy
      push_cast
      have hrew : (4 * (D_L : ℝ) * (D_L : ℝ) * (yV.getD v.val 0 : ℝ)) / (Dy : ℝ) =
          4 * (D_L : ℝ) ^ 2 * ((yV.getD v.val 0 : ℝ) / (Dy : ℝ)) := by ring
      linarith
    have hnum_le : ((ellNum v : ℕ) : ℝ) ^ 2 ≤ 8 * (D_L : ℝ) ^ 2 * yV_star v + 4 := by
      have h1 : ((ellNum v : ℕ) : ℝ) ^ 2 ≤ 2 * (A : ℝ) + 2 := by
        rw [sq]; exact_mod_cast hsq_le
      linarith
    unfold DegreeRoundData.ellReal
    change ((ellNum v : ℝ) / (D_L : ℝ)) ^ 2 ≤ 8 * yV_star v + 4 / (D_L : ℝ) ^ 2
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hDL_Rpos)]
    have hrew : (8 * yV_star v + 4 / (D_L : ℝ) ^ 2) * (D_L : ℝ) ^ 2 =
        8 * (D_L : ℝ) ^ 2 * yV_star v + 4 := by
      field_simp [ne_of_gt hDL_Rpos]
    linarith
  -- 4. Prove `J.Valid Γ`.
  have hJ_valid : J.Valid Γ := by
    refine ⟨hIu, hDL_pos, hBidir, hUnif, fun u v huv => ?_⟩
    obtain ⟨e1, ht1, hh1⟩ := hBidir.exists_arc u v huv
    obtain ⟨e2, ht2, hh2⟩ := hBidir.exists_arc v u huv.symm
    change I_unif.d.tail e1 = u at ht1
    change I_unif.d.head e1 = v at hh1
    change I_unif.d.tail e2 = v at ht2
    change I_unif.d.head e2 = u at hh2
    have hc1 := hcov_star e1
    have hc2 := hcov_star e2
    rw [ht1, hh1] at hc1
    rw [ht2, hh2] at hc2
    have hsym_sq : sqDist fTilde v u = sqDist fTilde u v := by
      unfold sqDist; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsym_sq] at hc2
    have h2sq : 2 * sqDist fTilde u v ≤ yV_star u + yV_star v := by linarith
    have hsq_nn : 0 ≤ sqDist fNorm u v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_le : sqDist fNorm u v ≤ yV_star u + yV_star v := by
      rw [hsq_scale u v] at h2sq
      nlinarith
    have hlu : 2 * Real.sqrt (yV_star u) ≤ J.ellReal u := by
      have h1 : (2 * Real.sqrt (yV_star u)) ^ 2 ≤ (J.ellReal u) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hyV_star_nn u)]; norm_num; exact hell_lb u
      exact le_of_sq_le_sq h1 (J.ellReal_nonneg u)
    have hlv : 2 * Real.sqrt (yV_star v) ≤ J.ellReal v := by
      have h1 : (2 * Real.sqrt (yV_star v)) ^ 2 ≤ (J.ellReal v) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hyV_star_nn v)]; norm_num; exact hell_lb v
      exact le_of_sq_le_sq h1 (J.ellReal_nonneg v)
    have hsum_ge : Real.sqrt (yV_star u) + Real.sqrt (yV_star v) ≤ (J.ellReal u + J.ellReal v) / 2 := by
      linarith
    have hsq_sum : yV_star u + yV_star v ≤ (Real.sqrt (yV_star u) + Real.sqrt (yV_star v)) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (yV_star u) * Real.sqrt (yV_star v) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have : (Real.sqrt (yV_star u) + Real.sqrt (yV_star v)) ^ 2 =
          yV_star u + yV_star v + 2 * (Real.sqrt (yV_star u) * Real.sqrt (yV_star v)) := by
        rw [add_sq, Real.sq_sqrt (hyV_star_nn u), Real.sq_sqrt (hyV_star_nn v)]; ring
      linarith
    exact (Real.sqrt_le_sqrt (hsq_le.trans hsq_sum)).trans
      ((Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).le.trans hsum_ge)
  -- 5. Upper bound `yV_star (Fin.cast hn_eq v) ≤ yV_r (Fin.cast hIdc_d.symm v)` and sum energy.
  refine ⟨hJ_valid, ?_⟩
  -- Transport `I_dc.d = d_sub` cleanly via `subst hIdc_d`.
  subst hIdc_d
  have hyE_zero : ∀ e : Fin I_dc.d.m, yE_r e = 0 := by
    intro e
    apply hcert.yE_zero_of_inf e
    unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities DirectedCutData.toSpectralData
    simp [hcE_zero e]
  have hyV_le_r : ∀ v : Fin I_dc.d.n, yV_star (Fin.cast hn_eq v) ≤ yV_r v := by
    intro v
    have hvr_nn : 0 ≤ yV_r v := hcert.yV_nonneg v
    set B := Nat.floor (yV_r v * (Dy : ℝ))
    have hB_le : (B : ℝ) ≤ yV_r v * (Dy : ℝ) :=
      Nat.floor_le (mul_nonneg hvr_nn (le_of_lt hDy_Rpos))
    have hup : yV.getD (Fin.cast hn_eq v).val 0 ≤ B := by
      refine hyV_up (Fin.cast hn_eq v) B fun e hhe => ?_
      let eSub : Fin I_dc.d.m := Fin.cast hm_eq.symm e
      have ht_sub : (I_dc.d.tail eSub).val = (I_unif.d.tail e).val := by
        have := htail_eq eSub; simpa [eSub] using this
      have hh_sub : (I_dc.d.head eSub).val = (I_unif.d.head e).val := by
        have := hhead_eq eSub; simpa [eSub] using this
      have hhead_v : I_dc.d.head eSub = v := Fin.ext (by rw [hh_sub, hhe]; rfl)
      have hcov_e := hcert.cover eSub
      rw [hyE_zero eSub, add_zero] at hcov_e
      change I_dc.ellReal eSub ≤ yV_r (I_dc.d.head eSub) + out.phi (I_dc.d.tail eSub) - out.phi (I_dc.d.head eSub) at hcov_e
      rw [hhead_v] at hcov_e
      have hell_e : I_dc.ellReal eSub =
          ((qNum * qNum * dsRawArcSq I_unif e : ℕ) : ℝ) / (I_dc.D_ell : ℝ) := by
        unfold DualCertData.ellReal
        rw [hIdc_ell eSub]
        have hcast : Fin.cast hm_eq eSub = e := by ext; rfl
        rw [hcast]
      rw [hell_e] at hcov_e
      have hphi_v : out.phi v =
          ((out.2.1.getD v.val 0 : ℝ) - (out.2.2.getD v.val 0 : ℝ)) / (out.1.2 : ℝ) := rfl
      have hphi_u : out.phi (I_dc.d.tail eSub) =
          ((out.2.1.getD (I_unif.d.tail e).val 0 : ℝ) - (out.2.2.getD (I_unif.d.tail e).val 0 : ℝ)) /
            (out.1.2 : ℝ) := by
        unfold DualCertOut.phi; rw [ht_sub]
      rw [hphi_v, hphi_u] at hcov_e
      have hcov_rearr : ((qNum * qNum * dsRawArcSq I_unif e : ℕ) : ℝ) / (I_dc.D_ell : ℝ) +
          ((out.2.1.getD v.val 0 : ℝ) - (out.2.2.getD v.val 0 : ℝ)) / (out.1.2 : ℝ) -
          ((out.2.1.getD (I_unif.d.tail e).val 0 : ℝ) - (out.2.2.getD (I_unif.d.tail e).val 0 : ℝ)) /
            (out.1.2 : ℝ) ≤ yV_r v := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcov_rearr (le_of_lt hDy_Rpos)
      set a := (qNum * qNum * dsRawArcSq I_unif e) * out.1.2 +
        I_dc.D_ell * (out.2.1.getD v.val 0 + out.2.2.getD (I_unif.d.tail e).val 0)
      set b := I_dc.D_ell * (out.2.1.getD (I_unif.d.tail e).val 0 + out.2.2.getD v.val 0)
      have halg : (((qNum * qNum * dsRawArcSq I_unif e : ℕ) : ℝ) / (I_dc.D_ell : ℝ) +
          ((out.2.1.getD v.val 0 : ℝ) - (out.2.2.getD v.val 0 : ℝ)) / (out.1.2 : ℝ) -
          ((out.2.1.getD (I_unif.d.tail e).val 0 : ℝ) - (out.2.2.getD (I_unif.d.tail e).val 0 : ℝ)) /
            (out.1.2 : ℝ)) * (Dy : ℝ) = (a : ℝ) - (b : ℝ) := by
        dsimp only [a, b, Dy]; push_cast; field_simp [ne_of_gt hDell_pos, ne_of_gt hDphi_Rpos]; ring
      rw [halg] at hmul
      have hsub_le_r : ((a - b : ℕ) : ℝ) ≤ yV_r v * (Dy : ℝ) := by
        by_cases hab : b ≤ a
        · rw [Nat.cast_sub hab]; exact hmul
        · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hab), Nat.cast_zero]
          exact mul_nonneg hvr_nn (le_of_lt hDy_Rpos)
      exact Nat.le_floor hsub_le_r
    unfold yV_star
    rw [div_le_iff₀ hDy_Rpos]
    exact ((Nat.cast_le (α := ℝ)).mpr hup).trans hB_le
  -- Relate `dualObj` to `∑ cV(v) * yV_r v`.
  have hdual_eq : dualObj I_dc.d.toDigraph (I_dc.d.toCapacities hd_sub) yV_r yE_r =
      ∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) * yV_r v := by
    unfold dualObj
    have hE0 : ∑ e : Fin I_dc.d.m, ((I_dc.d.toCapacities hd_sub).cE e).toReal * yE_r e = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [hyE_zero e, mul_zero]
    rw [hE0, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hne : I_dc.d.cVNum v ≠ 0 := by have := hcV_pos v; omega
    have hcap : ((I_dc.d.toCapacities hd_sub).cV v).toReal = (I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ) := by
      unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities DirectedCutData.toSpectralData
      dsimp only; rw [if_neg hne]; rfl
    rw [hcap]
  -- Relate `circCost I_dc.d.toDigraph c_sub I_dc.ellReal ≤ embedCost I_dc.d.toDigraph c_sub (fNorm ∘ cast)`.
  have hcirc_le : circCost I_dc.d.toDigraph (I_dc.d.toCapacities hd_sub) I_dc.ellReal ≤
      embedCost I_dc.d.toDigraph (I_dc.d.toCapacities hd_sub) (fun v => fNorm (Fin.cast hn_eq v)) := by
    unfold embedCost
    refine circCost_le _ _ _ (fun x hx => ?_)
    have hpt : ∀ e : Fin I_dc.d.m,
        I_dc.ellReal e ≤ sqDist (fun v => fNorm (Fin.cast hn_eq v)) (I_dc.d.toDigraph.tail e) (I_dc.d.toDigraph.head e) := by
      intro e
      unfold DualCertData.ellReal
      rw [hIdc_ell e]
      set eU : Fin I_unif.d.m := Fin.cast hm_eq e
      have h1 := hsq_eq eU
      rw [h1, hsq_scale (I_unif.d.tail eU) (I_unif.d.head eU)]
      have ht_eq' : Fin.cast hn_eq (I_dc.d.toDigraph.tail e) = I_unif.d.tail eU := Fin.ext (htail_eq e)
      have hh_eq' : Fin.cast hn_eq (I_dc.d.toDigraph.head e) = I_unif.d.head eU := Fin.ext (hhead_eq e)
      have hsq_cast : sqDist (fun v => fNorm (Fin.cast hn_eq v))
          (I_dc.d.toDigraph.tail e) (I_dc.d.toDigraph.head e) =
          sqDist fNorm (I_unif.d.tail eU) (I_unif.d.head eU) := by
        unfold sqDist; dsimp only; rw [ht_eq', hh_eq']
      rw [hsq_cast]
      have hsq_nn : 0 ≤ sqDist fNorm (I_unif.d.tail eU) (I_unif.d.head eU) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (mul_le_mul_of_nonneg_right hns_hi hsq_nn).trans_eq (one_mul _)
    have hsum : ∑ e : Fin I_dc.d.m, x e * I_dc.ellReal e ≤
        ∑ e : Fin I_dc.d.m, x e *
          sqDist (fun v => fNorm (Fin.cast hn_eq v)) (I_dc.d.toDigraph.tail e) (I_dc.d.toDigraph.head e) :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpt e) (hx.nonneg e)
    exact hsum.trans (le_csSup (circCost_set_bddAbove _ _ _) ⟨x, hx, rfl⟩)
  -- Error term `∑ cV(v) * (4 / D_L^2) ≤ I_unif.deltaReal`.
  have herr_le : ∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) * (4 / (D_L : ℝ) ^ 2) ≤
      I_unif.deltaReal := by
    have h1 : ∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) * (4 / (D_L : ℝ) ^ 2) ≤
        ∑ _v : Fin I_dc.d.n, 2 * (4 / (D_L : ℝ) ^ 2) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcV_le2 v) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h1' : (I_dc.d.n : ℝ) * (2 * (4 / (D_L : ℝ) ^ 2)) =
        (I_unif.d.n : ℝ) * (2 * (4 / (D_L : ℝ) ^ 2)) := by rw [hn_eq]
    rw [h1'] at h1
    have hDL_ge : (6 * (I_unif.d.n + 1) * I_unif.deltaDen : ℝ) ≤ (D_L : ℝ) := by
      have hR : 1 ≤ I_dc.d.R := by unfold DirectedCutData.R; omega
      have hnat : 6 * (I_unif.d.n + 1) * 1 * I_unif.deltaDen ≤
          6 * (I_unif.d.n + 1) * I_dc.d.R * I_unif.deltaDen :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)
      have hreal : ((6 * (I_unif.d.n + 1) * 1 * I_unif.deltaDen : ℕ) : ℝ) ≤ (D_L : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal; linarith
    have h2 : (I_unif.d.n : ℝ) * (2 * (4 / (D_L : ℝ) ^ 2)) ≤ 1 / (I_unif.deltaDen : ℝ) := by
      have hdd_pos : (0 : ℝ) < (I_unif.deltaDen : ℝ) := by exact_mod_cast hIu.deltaDen_pos
      have hdd_ge1 : (1 : ℝ) ≤ (I_unif.deltaDen : ℝ) := by exact_mod_cast hIu.deltaDen_pos
      have hn_nn : (0 : ℝ) ≤ (I_unif.d.n : ℝ) := Nat.cast_nonneg _
      have hsq : (6 * ((I_unif.d.n : ℝ) + 1) * (I_unif.deltaDen : ℝ)) ^ 2 ≤ (D_L : ℝ) ^ 2 := by
        have hbase_nn : 0 ≤ 6 * ((I_unif.d.n : ℝ) + 1) * (I_unif.deltaDen : ℝ) := by positivity
        exact pow_le_pow_left₀ hbase_nn hDL_ge 2
      have h8 : 8 * (I_unif.d.n : ℝ) * (I_unif.deltaDen : ℝ) ≤
          (6 * ((I_unif.d.n : ℝ) + 1) * (I_unif.deltaDen : ℝ)) ^ 2 := by
        have h1 : 8 * (I_unif.d.n : ℝ) ≤ 36 * ((I_unif.d.n : ℝ) + 1) ^ 2 := by
          have : 0 ≤ 36 * (I_unif.d.n : ℝ) ^ 2 + 64 * (I_unif.d.n : ℝ) + 36 := by positivity
          linarith [show 36 * ((I_unif.d.n : ℝ) + 1) ^ 2 =
            36 * (I_unif.d.n : ℝ) ^ 2 + 72 * (I_unif.d.n : ℝ) + 36 by ring]
        have h2' : (I_unif.deltaDen : ℝ) ≤ (I_unif.deltaDen : ℝ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (le_of_lt hdd_pos) hdd_ge1
        calc 8 * (I_unif.d.n : ℝ) * (I_unif.deltaDen : ℝ)
            ≤ 36 * ((I_unif.d.n : ℝ) + 1) ^ 2 * (I_unif.deltaDen : ℝ) ^ 2 :=
              mul_le_mul h1 h2' (le_of_lt hdd_pos) (by positivity)
          _ = (6 * ((I_unif.d.n : ℝ) + 1) * (I_unif.deltaDen : ℝ)) ^ 2 := by ring
      have hrew : (I_unif.d.n : ℝ) * (2 * (4 / (D_L : ℝ) ^ 2)) = 8 * (I_unif.d.n : ℝ) / (D_L : ℝ) ^ 2 := by
        ring
      rw [hrew, div_le_div_iff₀ (sq_pos_of_pos hDL_Rpos) hdd_pos, one_mul]
      exact h8.trans hsq
    have h3 : 1 / (I_unif.deltaDen : ℝ) ≤ I_unif.deltaReal := by
      unfold RoundCoreData.deltaReal
      have h1 : (1 : ℝ) ≤ (I_unif.deltaNum : ℝ) := by exact_mod_cast hIu.deltaNum_pos
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    exact h1.trans (h2.trans h3)
  -- Final energy bound assembly.
  calc ∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) * (J.ellReal (Fin.cast hn_eq v)) ^ 2
      ≤ ∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) *
          (8 * yV_r v + 4 / (D_L : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := hell_ub (Fin.cast hn_eq v)
        have h2 := hyV_le_r v
        linarith
    _ = 8 * (∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) * yV_r v) +
        ∑ v : Fin I_dc.d.n, ((I_dc.d.cVNum v : ℝ) / (I_dc.d.U : ℝ)) * (4 / (D_L : ℝ) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ ≤ 8 * (2 * circCost I_dc.d.toDigraph (I_dc.d.toCapacities hd_sub) I_dc.ellReal + I_dc.deltaReal) +
        I_unif.deltaReal := by
        rw [← hdual_eq]; linarith
    _ ≤ 16 * embedCost I_dc.d.toDigraph (I_dc.d.toCapacities hd_sub)
          (fun v => fNorm (Fin.cast hn_eq v)) + 9 * I_unif.deltaReal := by
        rw [hIdc_delta]; linarith

/-! ### Section 5.2: Modular Compiled Sub-Regions & `spectralDegreeSignCoreRegion` -/

/-- Reconstruct `UnifiedVertexCutData` directly from a uniform-projected `I_unif = I.withUniformVertexCaps`. -/
def uOfUnifRoundCore (I_unif : RoundCoreData) : UnifiedVertexCutData where
  n := I_unif.d.n
  m := I_unif.d.m
  U := max 3 (I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal))
  delta := 1
  tail := I_unif.d.tail
  head := I_unif.d.head

theorem uOfUnifRoundCore_valid {I_unif : RoundCoreData} (h : I_unif.Valid) :
    (uOfUnifRoundCore I_unif).Valid where
  n_ge_two := h.d_valid.n_ge_two
  U_pos := by dsimp only [uOfUnifRoundCore]; omega
  delta_pos := by dsimp only [uOfUnifRoundCore]; omega
  delta_le := by dsimp only [uOfUnifRoundCore]; omega

theorem uOfUnifRoundCore_withUniformVertexCaps {I : RoundCoreData} (hI : I.Valid) :
    uOfUnifRoundCore I.withUniformVertexCaps = uOfRoundCore I := by
  have hT_pos : 0 < I.d.piTotal := hI.d_valid.piTotal_pos
  unfold uOfUnifRoundCore uOfRoundCore RoundCoreData.withUniformVertexCaps
    DirectedCutData.withUniformVertexCaps
  dsimp only
  congr 1
  change max 3 (I.d.U * I.d.piTotal / (I.d.n * I.d.piTotal)) = max 3 (I.d.U / I.d.n)
  rw [Nat.mul_div_mul_right I.d.U I.d.n hT_pos]

theorem uOfUnifRoundCore_K_le (I_unif : RoundCoreData) :
    (uOfUnifRoundCore I_unif).K ≤ I_unif.d.U + 3 := by
  unfold uOfUnifRoundCore UnifiedVertexCutData.K
  dsimp only
  have hdiv : I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal) ≤ I_unif.d.U := Nat.div_le_self _ _
  omega

/-- `O(len)` compiled max-of-prefix fold keeping `(len, xs)`. -/
private def dsMaxStep (z : ℕ × List ℕ) (acc i : ℕ) : ℕ :=
  let v := z.2.getD i 0; if acc ≤ v then v else acc
private def dsMaxWork (p : (ℕ × List ℕ) × ℕ) : ℕ := 4 * p.1.1 + 3
private instance : Growth dsMaxWork := by unfold dsMaxWork; infer_instance

private noncomputable def dsMaxListReg :
    VerifiedRegion (fun p : (ℕ × List ℕ) × ℕ =>
      (p.1, (List.range p.1.1).foldl (dsMaxStep p.1) p.2)) :=
  verified_bounded(foldPlan (fun z : ℕ × List ℕ => z.1) dsMaxStep,
    dsMaxWork, foldPlan_cost (fun z : ℕ × List ℕ => z.1) dsMaxStep)

private theorem dsMaxList_ge (len : ℕ) (xs : List ℕ) :
    ∀ i < len, xs.getD i 0 ≤ (List.range len).foldl (dsMaxStep (len, xs)) 0 := by
  have haux : ∀ k : ℕ, ∀ i < k, xs.getD i 0 ≤ (List.range k).foldl (dsMaxStep (len, xs)) 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (dsMaxStep (len, xs)) 0
      change xs.getD i 0 ≤ if cur ≤ xs.getD k 0 then xs.getD k 0 else cur
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · have h1 := ih i hlt; split_ifs <;> omega
      · split_ifs <;> omega
  exact haux len

private theorem dsMaxList_le (len B : ℕ) (xs : List ℕ)
    (hB : ∀ i < len, xs.getD i 0 ≤ B) :
    (List.range len).foldl (dsMaxStep (len, xs)) 0 ≤ B := by
  have haux : ∀ k ≤ len, (List.range k).foldl (dsMaxStep (len, xs)) 0 ≤ B := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (dsMaxStep (len, xs)) 0
      change (if cur ≤ xs.getD k 0 then xs.getD k 0 else cur) ≤ B
      have h1 := ih (by omega)
      have h2 := hB k (by omega)
      split_ifs <;> omega
  exact haux len le_rfl

/-- `O(n + m + n * k)` compiled duplicator for `RoundCoreFlat`. -/
private abbrev RCHdr := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
private abbrev CopyL := List ℕ × List ℕ

private noncomputable def dsCopyRoundFlatReg :
    VerifiedRegion (fun x : RoundCoreFlat => (x, x)) :=
  ((verified_moving_action (fun x : RoundCoreFlat =>
      (x.2.1, (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (RCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (RCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.1, (z.1, z.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (CopyL × RCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (CopyL × RCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.2.1, (z.2.1, z.1, z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (CopyL × CopyL × RCHdr × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (CopyL × CopyL × RCHdr × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.2.2.1, (z.2.1, z.2.2.1, z.1, z.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (CopyL × CopyL × CopyL × RCHdr × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (CopyL × CopyL × CopyL × RCHdr × List ℕ × List ℕ × List ℕ) =>
        (z.2.2.2.2.2.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.1, z.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (CopyL × CopyL × CopyL × CopyL × RCHdr × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (CopyL × CopyL × CopyL × CopyL × RCHdr × List ℕ × List ℕ) =>
        (z.2.2.2.2.2.2.1, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.2))))
    |>.thenDo (copyNatListRegion.first (CopyL × CopyL × CopyL × CopyL × CopyL × RCHdr × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (CopyL × CopyL × CopyL × CopyL × CopyL × RCHdr × List ℕ) =>
        (z.2.2.2.2.2.2.2, (z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.1, z.2.2.2.2.2.2.1))))
    |>.thenDo (copyNatListRegion.first (CopyL × CopyL × CopyL × CopyL × CopyL × CopyL × RCHdr))
    |>.thenDo (verified_moving_action
      (fun z : CopyL × (CopyL × CopyL × CopyL × CopyL × CopyL × CopyL × RCHdr) =>
        let hdr := z.2.2.2.2.2.2.2
        (((hdr, (z.2.1.1, z.2.2.1.1, z.2.2.2.1.1, z.2.2.2.2.1.1, z.2.2.2.2.2.1.1, z.2.2.2.2.2.2.1.1, z.1.1)) : RoundCoreFlat),
         ((hdr, (z.2.1.2, z.2.2.1.2, z.2.2.2.1.2, z.2.2.2.2.1.2, z.2.2.2.2.2.1.2, z.2.2.2.2.2.2.1.2, z.1.2)) : RoundCoreFlat)))))
    |>.congr (fun _ => rfl)

private theorem dsCopyRoundFlatReg_cost (x : RoundCoreFlat) :
    dsCopyRoundFlatReg.plan.cost x ≤
      7 * (x.2.1.length + x.2.2.1.length + x.2.2.2.1.length + x.2.2.2.2.1.length +
        x.2.2.2.2.2.1.length + x.2.2.2.2.2.2.1.length + x.2.2.2.2.2.2.2.length) + 40 := by
  dsimp only [dsCopyRoundFlatReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

/-- Deterministic fallback balanced 2-way cut `(1, 1, [v < n / 2], [])`. -/
private def dsFallbackWord (n v : ℕ) : ℕ × ℕ := if v < n / 2 then (1, 0) else (0, 1)
private def dsFallbackWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth dsFallbackWork := by unfold dsFallbackWork; infer_instance
private noncomputable def dsFallbackFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (dsFallbackWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) dsFallbackWord,
    dsFallbackWork, fill_cost (fun n : ℕ => n) dsFallbackWord)

private def dsFallbackCutFn (n : ℕ) : Output :=
  (1, 1, (List.range n).map (dsFallbackWord n), [])

private noncomputable def dsFallbackCutReg : VerifiedRegion dsFallbackCutFn :=
  (dsFallbackFillReg
    |>.thenDo (verified_moving_action (fun z : ℕ × List (ℕ × ℕ) => ((0 : ℕ), z.2)))
    |>.thenDo (dsZeroPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      (((1 : ℕ), (1 : ℕ), z.2, z.1.2) : Output))))
    |>.congr (fun _ => rfl)

private theorem dsFallbackCutReg_cost (n : ℕ) :
    dsFallbackCutReg.plan.cost n ≤ 3 * n + 15 := by
  dsimp only [dsFallbackCutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 : dsFallbackFillReg.plan.cost n = 3 * n + 4 := rfl
  have h2 : dsZeroPairFillReg.plan.cost 0 = 4 := rfl
  rw [h1, h2]; omega

private theorem dsFallbackCut_eq_sepToCut (n kapNum kapDen : ℕ) :
    dsFallbackCutFn n = dsSepToCutFn ((n, kapNum, kapDen), (0, 0, [], [])) := by
  unfold dsFallbackCutFn dsSepToCutFn dsSepToCutMode
  dsimp only
  simp only [Nat.zero_ne_one, false_and, ↓reduceIte]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  apply List.map_congr_left
  intro v _
  unfold dsFallbackWord; by_cases hv : v < n / 2 <;> simp [hv]

/-- Alias-free `O(n)` picker that ALWAYS outputs `flag = 1`, `length = n`, and selects whichever
of `y1, y2` has smaller `bnd`. -/
private abbrev DSPickIn := (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)
private def dsPickWord (z : DSPickIn) (v : ℕ) : ℕ × ℕ :=
  if z.1.2 = 1 then z.2.1.getD v (0, 1) else z.2.2.getD v (0, 1)
private def dsPickWork (z : DSPickIn) : ℕ := 3 * z.1.1 + 4
private instance : Growth dsPickWork := by unfold dsPickWork; infer_instance
private noncomputable def dsPickArrReg :
    VerifiedRegion (fun z : DSPickIn => (z, (List.range z.1.1).map (dsPickWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : DSPickIn => z.1.1)
    dsPickWord, dsPickWork, fill_cost (fun z : DSPickIn => z.1.1) dsPickWord)

private def dsPickBetterCutFn (p : ℕ × (ℕ × Output) × (ℕ × Output)) : Output :=
  let n := p.1; let bnd1 := p.2.1.1; let y1 := p.2.1.2
  let bnd2 := p.2.2.1; let y2 := p.2.2.2
  let pick1 := if bnd1 ≤ bnd2 then 1 else 0
  (1, 1, (List.range n).map (dsPickWord ((n, pick1), y1.2.2.1, y2.2.2.1)), [])

private noncomputable def dsPickBetterCutReg : VerifiedRegion dsPickBetterCutFn :=
  ((verified_moving_action (fun p : ℕ × (ℕ × Output) × (ℕ × Output) =>
      let pick1 := if p.2.1.1 ≤ p.2.2.1 then 1 else 0
      ((((p.1, pick1), p.2.1.2.2.2.1, p.2.2.2.2.2.1) : DSPickIn), (0 : ℕ))))
    |>.thenDo (dsPickArrReg.first ℕ)
    |>.thenDo (verified_moving_action (fun z : (DSPickIn × List (ℕ × ℕ)) × ℕ => (z.2, z.1.2)))
    |>.thenDo (dsZeroPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      (((1 : ℕ), (1 : ℕ), z.2, z.1.2) : Output))))
    |>.congr (fun _ => rfl)

private theorem dsPickBetterCutReg_cost (p : ℕ × (ℕ × Output) × (ℕ × Output)) :
    dsPickBetterCutReg.plan.cost p ≤ 3 * p.1 + 15 := by
  dsimp only [dsPickBetterCutReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 : ∀ pk l1 l2, dsPickArrReg.plan.cost ((p.1, pk), l1, l2) = 3 * p.1 + 4 := fun _ _ _ => rfl
  have h2 : dsZeroPairFillReg.plan.cost 0 = 4 := rfl
  rw [h1, h2]; omega

private theorem dsPickBetterCut_sound (n bnd1 bnd2 : ℕ) (y1 y2 : Output) :
    let y := dsPickBetterCutFn (n, (bnd1, y1), (bnd2, y2))
    let C : Finset (Fin n) := Output.cutSet y
    y.1 = 1 ∧ y.2.2.1.length = n ∧
    ((C = Output.cutSet y1 ∧ bnd1 ≤ bnd2) ∨ (C = Output.cutSet y2 ∧ bnd2 < bnd1)) := by
  intro y C
  refine ⟨rfl, by simp [y, dsPickBetterCutFn], ?_⟩
  by_cases hle : bnd1 ≤ bnd2
  · left
    refine ⟨?_, hle⟩
    ext v
    simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsPickBetterCutFn]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold dsPickWord; dsimp only
    rw [if_pos hle, if_pos rfl]
    by_cases hv : v.val < y1.2.2.1.length
    · rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hv]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      decide
  · right
    refine ⟨?_, by omega⟩
    ext v
    simp only [C, Output.cutSet, Finset.mem_filter, Finset.mem_univ, true_and, y, dsPickBetterCutFn]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    unfold dsPickWord; dsimp only
    rw [if_neg hle, if_neg (by decide)]
    by_cases hv : v.val < y2.2.2.1.length
    · rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ hv]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      decide

/-! #### Single-Branch Compiled Pipeline (`dsOneBranchReg`) -/

private abbrev DSBranchMeta := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev DSBranchIn :=
  (DSBranchMeta × (RoundCoreFlat × DirectedCutFlat × List ℕ)) × (List ℕ × List ℕ)
private abbrev DSBranchRest :=
  DSBranchMeta × (RoundCoreFlat × List ℕ × List ℕ × List ℕ × List ℕ)
private abbrev DSBranchPostIn := DualCertOut × DSBranchRest
private abbrev DCHdr := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Step A of one branch: run `certRun` on `(dcFlat, xs_cert)` while keeping
`(tail, head, ellEdge, I_unif_flat, xs_deg, md)`. -/
private def dsBranchCertFn (certRun : DualCertFlat × List ℕ → DualCertOut) (p : DSBranchIn) :
    DSBranchPostIn :=
  let md := p.1.1
  let D_ell := md.1; let deltaNum_dc := md.2.2.1; let deltaDen_dc := md.2.2.2.1
  let x := p.1.2.1; let dSub := p.1.2.2.1; let ellEdge := p.1.2.2.2
  let xs_cert := p.2.1; let xs_deg := p.2.2
  let dcFlat : DualCertFlat :=
    ((dSub.1.1, dSub.1.2.1, dSub.1.2.2.1, D_ell, deltaNum_dc, deltaDen_dc),
     (dSub.2.1, dSub.2.2.1, dSub.2.2.2.2.2, dSub.2.2.2.1, ellEdge))
  (certRun (dcFlat, xs_cert), (md, (x, dSub.2.1, dSub.2.2.1, ellEdge, xs_deg)))

private abbrev DBCertR1 := DSBranchMeta × RoundCoreFlat × DCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev DBCertR2 := CopyL × DSBranchMeta × RoundCoreFlat × DCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev DBCertR3 := CopyL × CopyL × DSBranchMeta × RoundCoreFlat × DCHdr × List ℕ × List ℕ × List ℕ × List ℕ

private noncomputable def dsBranchCertReg
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun) :
    VerifiedRegion (dsBranchCertFn certRun) :=
  ((verified_moving_action (fun p : DSBranchIn =>
      (p.1.2.2.1.2.1,
       ((p.1.1, p.1.2.1, p.1.2.2.1.1, p.1.2.2.1.2.2.1, p.1.2.2.1.2.2.2.1,
         p.1.2.2.1.2.2.2.2.2, p.1.2.2.2, p.2.1, p.2.2) : DBCertR1))))
    |>.thenDo (copyNatListRegion.first DBCertR1)
    |>.thenDo (verified_moving_action (fun z : CopyL × DBCertR1 =>
      (z.2.2.2.2.1,
       ((z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1,
         z.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2) : DBCertR2))))
    |>.thenDo (copyNatListRegion.first DBCertR2)
    |>.thenDo (verified_moving_action (fun z : CopyL × DBCertR2 =>
      (z.2.2.2.2.2.2.2.1,
       ((z.2.1, z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1,
         z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2.2.2) : DBCertR3))))
    |>.thenDo (copyNatListRegion.first DBCertR3)
    |>.thenDo (verified_moving_action (fun z : CopyL × DBCertR3 =>
      let tail1 := z.2.1.1; let tail2 := z.2.1.2
      let head1 := z.2.2.1.1; let head2 := z.2.2.1.2
      let ell1 := z.1.1; let ell2 := z.1.2
      let md := z.2.2.2.1; let x := z.2.2.2.2.1; let dh := z.2.2.2.2.2.1
      let cE := z.2.2.2.2.2.2.1; let cV := z.2.2.2.2.2.2.2.1
      let xs_c := z.2.2.2.2.2.2.2.2.1; let xs_d := z.2.2.2.2.2.2.2.2.2
      let dcFlat : DualCertFlat :=
        ((dh.1, dh.2.1, dh.2.2.1, md.1, md.2.2.1, md.2.2.2.1),
         (tail1, head1, cV, cE, ell1))
      ((dcFlat, xs_c), ((md, (x, tail2, head2, ell2, xs_d)) : DSBranchRest))))
    |>.thenDo (certReg.first DSBranchRest))
    |>.congr (fun _ => rfl)

private theorem dsBranchCertReg_cost
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun)
    (p : DSBranchIn) :
    let md := p.1.1; let dSub := p.1.2.2.1; let ellEdge := p.1.2.2.2
    let dcFlat : DualCertFlat :=
      ((dSub.1.1, dSub.1.2.1, dSub.1.2.2.1, md.1, md.2.2.1, md.2.2.2.1),
       (dSub.2.1, dSub.2.2.1, dSub.2.2.2.2.2, dSub.2.2.2.1, ellEdge))
    (dsBranchCertReg certRun certReg).plan.cost p ≤
      certReg.plan.cost (dcFlat, p.2.1) +
        7 * (dSub.2.1.length + dSub.2.2.1.length + ellEdge.length) + 20 := by
  dsimp only [dsBranchCertReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

/-- Step B1: extract `yV` and `ellV` when `certRun` succeeded. -/
private abbrev DSYVScal := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev DSYVOut := (List ℕ × DSYVScal) × (RoundCoreFlat × List ℕ)

private def dsBranchBuildEllFn (q : DSBranchPostIn) :
    DegreeRoundFlat × List ℕ × (ℕ × ℕ × ℕ) :=
  let out := q.1; let D_phi := out.1.2; let phiP := out.2.1; let phiN := out.2.2
  let md := q.2.1; let D_ell := md.1; let ellMax := md.2.1; let dSubR := md.2.2.2.2
  let x := q.2.2.1; let tail := q.2.2.2.1; let head := q.2.2.2.2.1
  let ellEdge := q.2.2.2.2.2.1; let xs_deg := q.2.2.2.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1
  let kapNum := x.1.2.1; let kapDen := x.1.2.2.1; let deltaDen := x.1.2.2.2.2
  let maxPhiP := (List.range n).foldl (dsMaxStep (n, phiP)) 0
  let maxPhiN := (List.range n).foldl (dsMaxStep (n, phiN)) 0
  let capY := (ellMax + 1) * D_phi + 2 * D_ell * (maxPhiP + maxPhiN + 1) + 1
  let yV := (Countdown.output dsYVRem dsYVFlag dsYVStep
    ((m, 0, D_ell, D_phi, capY), (tail, head, ellEdge, phiP, phiN, List.replicate n 0))).2.2.2.2.2.2
  let maxY := (List.range n).foldl (dsMaxStep (n, yV)) 0
  let D_L := 6 * (n + 1) * dSubR * deltaDen
  let Dy := D_ell * D_phi
  let mul4DL2 := 4 * D_L * D_L
  let maxA := mul4DL2 * maxY / Dy + 1
  let hiInit := maxA + 1
  let steps := (maxA + 2).log2 + 2
  let ellV := (Countdown.output dsEllVRem dsEllVFlag dsEllVStep
    ((n * steps, 0, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, hiInit),
     (yV, List.replicate n 0))).2.2
  ((x, D_L, ellV), xs_deg, (n, kapNum, kapDen))

private def dsBranchYVStageFn (q : DSBranchPostIn) : DSYVOut :=
  let out := q.1; let D_phi := out.1.2; let phiP := out.2.1; let phiN := out.2.2
  let md := q.2.1; let D_ell := md.1; let ellMax := md.2.1; let dSubR := md.2.2.2.2
  let x := q.2.2.1; let tail := q.2.2.2.1; let head := q.2.2.2.2.1
  let ellEdge := q.2.2.2.2.2.1; let xs_deg := q.2.2.2.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1
  let kapNum := x.1.2.1; let kapDen := x.1.2.2.1; let deltaDen := x.1.2.2.2.2
  let maxPhiP := (List.range n).foldl (dsMaxStep (n, phiP)) 0
  let maxPhiN := (List.range n).foldl (dsMaxStep (n, phiN)) 0
  let capY := (ellMax + 1) * D_phi + 2 * D_ell * (maxPhiP + maxPhiN + 1) + 1
  let yV := (Countdown.output dsYVRem dsYVFlag dsYVStep
    ((m, 0, D_ell, D_phi, capY), (tail, head, ellEdge, phiP, phiN, List.replicate n 0))).2.2.2.2.2.2
  ((yV, (n, kapNum, kapDen, deltaDen, dSubR, D_ell, D_phi)), (x, xs_deg))

private abbrev DSYVR1 := ℕ × List ℕ × DSBranchRest
private abbrev DSYVR2 := ℕ × List ℕ × ℕ × DSBranchRest
private abbrev DSYVR3 := ℕ × ℕ × List ℕ × List ℕ × ℕ × DSBranchRest

private noncomputable def dsBranchYVStageReg : VerifiedRegion dsBranchYVStageFn :=
  ((verified_moving_action (fun q : DSBranchPostIn =>
      let n := q.2.2.1.1.1.1
      (((n, q.1.2.1), (0 : ℕ)), ((q.1.1.2, q.1.2.2, q.2) : DSYVR1))))
    |>.thenDo (dsMaxListReg.first DSYVR1)
    |>.thenDo (verified_moving_action (fun z : ((ℕ × List ℕ) × ℕ) × DSYVR1 =>
      let n := z.1.1.1
      (((n, z.2.2.1), (0 : ℕ)), ((z.1.2, z.1.1.2, z.2.1, z.2.2.2) : DSYVR2))))
    |>.thenDo (dsMaxListReg.first DSYVR2)
    |>.thenDo (verified_moving_action (fun z : ((ℕ × List ℕ) × ℕ) × DSYVR2 =>
      let n := z.1.1.1
      (n, ((z.2.1, z.1.2, z.2.2.1, z.1.1.2, z.2.2.2.1, z.2.2.2.2) : DSYVR3))))
    |>.thenDo (zerosRegion.first DSYVR3)
    |>.thenDo (verified_moving_action (fun z : List ℕ × DSYVR3 =>
      let yInit := z.1
      let maxPhiP := z.2.1; let maxPhiN := z.2.2.1
      let phiP := z.2.2.2.1; let phiN := z.2.2.2.2.1
      let D_phi := z.2.2.2.2.2.1; let rest := z.2.2.2.2.2.2
      let md := rest.1; let x := rest.2.1; let tail := rest.2.2.1
      let head := rest.2.2.2.1; let ellEdge := rest.2.2.2.2.1; let xs_deg := rest.2.2.2.2.2
      let n := x.1.1.1; let m := x.1.1.2.1
      let kapNum := x.1.2.1; let kapDen := x.1.2.2.1; let deltaDen := x.1.2.2.2.2
      let D_ell := md.1; let ellMax := md.2.1; let dSubR := md.2.2.2.2
      let capY := (ellMax + 1) * D_phi + 2 * D_ell * (maxPhiP + maxPhiN + 1) + 1
      ((((m, 0, D_ell, D_phi, capY), (tail, head, ellEdge, phiP, phiN, yInit)) : DSYVState),
       (((n, kapNum, kapDen, deltaDen, dSubR, D_ell, D_phi) : DSYVScal), (x, xs_deg)))))
    |>.thenDo (dsYVLoopReg.first (DSYVScal × (RoundCoreFlat × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : DSYVState × (DSYVScal × (RoundCoreFlat × List ℕ)) =>
        (((z.1.2.2.2.2.2.2, z.2.1), z.2.2) : DSYVOut))))
    |>.congr (fun _ => rfl)

private def dsBranchEllStageFn (s : DSYVOut) :
    DegreeRoundFlat × List ℕ × (ℕ × ℕ × ℕ) :=
  let yV := s.1.1; let sc := s.1.2
  let n := sc.1; let kapNum := sc.2.1; let kapDen := sc.2.2.1
  let deltaDen := sc.2.2.2.1; let dSubR := sc.2.2.2.2.1
  let D_ell := sc.2.2.2.2.2.1; let D_phi := sc.2.2.2.2.2.2
  let x := s.2.1; let xs_deg := s.2.2
  let maxY := (List.range n).foldl (dsMaxStep (n, yV)) 0
  let D_L := 6 * (n + 1) * dSubR * deltaDen
  let Dy := D_ell * D_phi
  let mul4DL2 := 4 * D_L * D_L
  let maxA := mul4DL2 * maxY / Dy + 1
  let hiInit := maxA + 1
  let steps := (maxA + 2).log2 + 2
  let ellV := (Countdown.output dsEllVRem dsEllVFlag dsEllVStep
    ((n * steps, 0, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, hiInit),
     (yV, List.replicate n 0))).2.2
  ((x, D_L, ellV), xs_deg, (n, kapNum, kapDen))

private abbrev DSEllR1 := DSYVScal × (RoundCoreFlat × List ℕ)
private abbrev DSEllR2 := (ℕ × ℕ × ℕ × ℕ) × List ℕ × DSYVScal × (RoundCoreFlat × List ℕ)
private abbrev DSEllR3 := (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ × DSYVScal × (RoundCoreFlat × List ℕ)
private abbrev DSEllR4 := (ℕ × ℕ × ℕ × ℕ) × (RoundCoreFlat × List ℕ)

private noncomputable def dsBranchEllStageReg : VerifiedRegion dsBranchEllStageFn :=
  ((verified_moving_action (fun s : DSYVOut =>
      (((s.1.2.1, s.1.1), (0 : ℕ)), ((s.1.2, s.2) : DSEllR1))))
    |>.thenDo (dsMaxListReg.first DSEllR1)
    |>.thenDo (verified_moving_action (fun z : ((ℕ × List ℕ) × ℕ) × DSEllR1 =>
      let sc := z.2.1; let n := sc.1; let deltaDen := sc.2.2.2.1
      let dSubR := sc.2.2.2.2.1; let D_ell := sc.2.2.2.2.2.1; let D_phi := sc.2.2.2.2.2.2
      let D_L := 6 * (n + 1) * dSubR * deltaDen
      let Dy := D_ell * D_phi
      let mul4DL2 := 4 * D_L * D_L
      let maxA := mul4DL2 * z.1.2 / Dy + 1
      (maxA + 2, (((maxA, D_L, Dy, mul4DL2), z.1.1.2, sc, z.2.2) : DSEllR2))))
    |>.thenDo (logRegion.first DSEllR2)
    |>.thenDo (verified_moving_action (fun z : ℕ × DSEllR2 =>
      let sc := z.2.2.2.1
      (sc.1, (((z.1 + 2, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2), z.2.2.1, sc, z.2.2.2.2) : DSEllR3))))
    |>.thenDo (zerosRegion.first DSEllR3)
    |>.thenDo (verified_moving_action (fun z : List ℕ × DSEllR3 =>
      let ellInit := z.1
      let p5 := z.2.1
      let steps := p5.1; let maxA := p5.2.1; let D_L := p5.2.2.1
      let Dy := p5.2.2.2.1; let mul4DL2 := p5.2.2.2.2
      let yV := z.2.2.1; let sc := z.2.2.2.1; let rest := z.2.2.2.2
      let n := sc.1; let hiInit := maxA + 1
      ((((n * steps, 0, 0, 0, hiInit, steps, hiInit, mul4DL2, Dy, hiInit), (yV, ellInit)) : DSEllVState),
       (((D_L, sc.1, sc.2.1, sc.2.2.1), rest) : DSEllR4))))
    |>.thenDo (dsEllVLoopReg.first DSEllR4)
    |>.thenDo (verified_moving_action (fun z : DSEllVState × DSEllR4 =>
      let D_L := z.2.1.1; let n := z.2.1.2.1; let kapNum := z.2.1.2.2.1; let kapDen := z.2.1.2.2.2
      let x := z.2.2.1; let xs_deg := z.2.2.2
      (((x, D_L, z.1.2.2) : DegreeRoundFlat), xs_deg, (n, kapNum, kapDen)))))
    |>.congr (fun _ => rfl)

private noncomputable def dsBranchBuildEllReg : VerifiedRegion dsBranchBuildEllFn :=
  (dsBranchYVStageReg.thenDo dsBranchEllStageReg).congr (fun _ => rfl)

/-- Full single-branch function: runs `certRun`; if valid, extracts `yV` + `ellV`, runs `degRun`,
and converts to a balanced 2-way cut via `dsSepToCutFn`; else returns `dsFallbackCutFn n`. -/
private def dsBranchGuard (q : DSBranchPostIn) : Prop :=
  q.1.1.1 = 1 ∧ 1 ≤ q.1.1.2 ∧ q.1.2.1.length = q.2.2.1.1.1.1 ∧ q.1.2.2.length = q.2.2.1.1.1.1

private instance : DecidablePred dsBranchGuard :=
  fun q => inferInstanceAs (Decidable
    (q.1.1.1 = 1 ∧ 1 ≤ q.1.1.2 ∧ q.1.2.1.length = q.2.2.1.1.1.1 ∧ q.1.2.2.length = q.2.2.1.1.1.1))

private noncomputable def dsBranchGuardProbe : CheckedProbe dsBranchGuard :=
  compile_checked_probe(dsBranchGuard)

private def dsOneBranchFn
    (certRun : DualCertFlat × List ℕ → DualCertOut)
    (degRun : DegreeRoundFlat × List ℕ → Output) (p : DSBranchIn) : Output :=
  let q := dsBranchCertFn certRun p
  if dsBranchGuard q then
    let built := dsBranchBuildEllFn q
    dsSepToCutFn (built.2.2, degRun (built.1, built.2.1))
  else
    dsFallbackCutFn q.2.2.1.1.1.1

private noncomputable def dsBranchTrueReg
    (degRun : DegreeRoundFlat × List ℕ → Output) (degReg : VerifiedRegion degRun) :
    VerifiedRegion (fun q : DSBranchPostIn =>
      let built := dsBranchBuildEllFn q
      dsSepToCutFn (built.2.2, degRun (built.1, built.2.1))) :=
  (dsBranchBuildEllReg
    |>.thenDo (verified_moving_action (fun b : DegreeRoundFlat × List ℕ × (ℕ × ℕ × ℕ) =>
      ((b.1, b.2.1), b.2.2)))
    |>.thenDo (degReg.first (ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : Output × (ℕ × ℕ × ℕ) => (z.2, z.1)))
    |>.thenDo dsSepToCutReg)
    |>.congr (fun _ => rfl)

private noncomputable def dsBranchFalseReg :
    VerifiedRegion (fun q : DSBranchPostIn => dsFallbackCutFn q.2.2.1.1.1.1) :=
  ((verified_moving_action (fun q : DSBranchPostIn => q.2.2.1.1.1.1))
    |>.thenDo dsFallbackCutReg)
    |>.congr (fun _ => rfl)

private noncomputable def dsOneBranchReg
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun)
    (degRun : DegreeRoundFlat × List ℕ → Output) (degReg : VerifiedRegion degRun) :
    VerifiedRegion (dsOneBranchFn certRun degRun) :=
  ((dsBranchCertReg certRun certReg)
    |>.thenDo (VerifiedRegion.branch dsBranchGuard dsBranchGuardProbe
      (dsBranchTrueReg degRun degReg) dsBranchFalseReg))
    |>.congr (fun _ => rfl)

private theorem dsOneBranchReg_cost
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun)
    (degRun : DegreeRoundFlat × List ℕ → Output) (degReg : VerifiedRegion degRun)
    (p : DSBranchIn) :
    let q := dsBranchCertFn certRun p
    let out := q.1; let x := p.1.2.1; let dSub := p.1.2.2.1; let ellEdge := p.1.2.2.2
    let n := x.1.1.1; let m := x.1.1.2.1
    let md := p.1.1
    let dcFlat : DualCertFlat :=
      ((dSub.1.1, dSub.1.2.1, dSub.1.2.2.1, md.1, md.2.2.1, md.2.2.2.1),
       (dSub.2.1, dSub.2.2.1, dSub.2.2.2.2.2, dSub.2.2.2.1, ellEdge))
    (dsOneBranchReg certRun certReg degRun degReg).plan.cost p ≤
      certReg.plan.cost (dcFlat, p.2.1) +
        7 * (dSub.2.1.length + dSub.2.2.1.length + ellEdge.length) + 30 +
      if dsBranchGuard q then
        let built := dsBranchBuildEllFn q
        let yV := (dsBranchYVStageFn q).1.1
        let maxY := (List.range n).foldl (dsMaxStep (n, yV)) 0
        let D_L := 6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2
        let maxA := 4 * D_L * D_L * maxY / (md.1 * out.1.2) + 1
        let steps := (maxA + 2).log2 + 2
        degReg.plan.cost (built.1, p.2.2) +
          3 * (n * steps) + 38 * n + 3 * m + 2 * (maxA + 2).log2 + 100
      else
        3 * n + 20 := by
  intro q out x dSub ellEdge n m md dcFlat
  have hcert : (dsBranchCertReg certRun certReg).plan.cost p ≤
      certReg.plan.cost (dcFlat, p.2.1) +
        7 * (dSub.2.1.length + dSub.2.2.1.length + ellEdge.length) + 20 :=
    dsBranchCertReg_cost certRun certReg p
  dsimp only [dsOneBranchReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost]
  split_ifs with hg
  · dsimp only [dsBranchTrueReg, dsBranchBuildEllReg, dsBranchYVStageReg, dsBranchEllStageReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost, zerosRegion_cost, logRegion_cost]
    have hsep := dsSepToCutReg_cost ((dsBranchBuildEllFn q).2.2,
      degRun ((dsBranchBuildEllFn q).1, (dsBranchBuildEllFn q).2.1))
    have hsep_n : (dsBranchBuildEllFn q).2.2.1 = n := rfl
    rw [hsep_n] at hsep
    have hyv := dsYVLoopReg_cost
      ((m, 0, md.1, out.1.2,
        (md.2.1 + 1) * out.1.2 +
          2 * md.1 * ((List.range n).foldl (dsMaxStep (n, out.2.1)) 0 +
            (List.range n).foldl (dsMaxStep (n, out.2.2)) 0 + 1) + 1),
       (dSub.2.1, dSub.2.2.1, ellEdge, out.2.1, out.2.2, List.replicate n 0))
    set yV := (dsBranchYVStageFn q).1.1
    set maxY := (List.range n).foldl (dsMaxStep (n, yV)) 0
    set D_L := 6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2
    set maxA := 4 * D_L * D_L * maxY / (md.1 * out.1.2) + 1
    set steps := (maxA + 2).log2 + 2
    have hell := dsEllVLoopReg_cost
      ((n * steps, 0, 0, 0, maxA + 1, steps, maxA + 1, 4 * D_L * D_L, md.1 * out.1.2, maxA + 1),
       (yV, List.replicate n 0))
    have hm1 : dsMaxListReg.plan.cost ((n, out.2.1), 0) = 4 * n + 3 := rfl
    have hm2 : dsMaxListReg.plan.cost ((n, out.2.2), 0) = 4 * n + 3 := rfl
    have hm3 : dsMaxListReg.plan.cost ((n, yV), 0) = 4 * n + 3 := rfl
    have hq_def : dsBranchCertFn certRun p = q := rfl
    have hq_n : q.2.2.1.1.1.1 = n := rfl
    have hq_m : q.2.2.1.1.1.2.1 = m := rfl
    have hq_out : q.1 = out := rfl
    have hq_md : q.2.1 = md := rfl
    have hq_tail : q.2.2.2.1 = dSub.2.1 := rfl
    have hq_head : q.2.2.2.2.1 = dSub.2.2.1 := rfl
    have hq_ell : q.2.2.2.2.2.1 = ellEdge := rfl
    have hq_yV : (dsBranchYVStageFn q).1.1 = yV := rfl
    have hq_sc : (dsBranchYVStageFn q).1.2 =
        (n, x.1.2.1, x.1.2.2.1, x.1.2.2.2.2, md.2.2.2.2, md.1, out.1.2) := rfl
    have hq_rest : (dsBranchYVStageFn q).2 = (x, p.2.2) := rfl
    have hb_snd : (dsBranchBuildEllFn q).2.1 = p.2.2 := rfl
    rw [hq_def, hq_n, hq_m, hq_out, hq_md, hq_tail, hq_head, hq_ell,
      hm1, hm2, hq_yV, hq_sc, hq_rest, hm3, hb_snd] at *
    dsimp only at hyv hell hsep ⊢
    have hlogW : logWork (maxA + 2) = 2 * (maxA + 2).log2 + 3 := rfl
    rw [show logWork (4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
        (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
        (List.range n).foldl (dsMaxStep (n, yV)) 0 / (md.1 * out.1.2) + 1 + 2) =
        logWork (maxA + 2) from rfl, hlogW]
    have hhyv : dsYVLoopReg.plan.cost
        ((m, 0, md.1, out.1.2,
          (md.2.1 + 1) * out.1.2 + 2 * md.1 *
            ((List.range n).foldl (dsMaxStep (n, out.2.1)) 0 +
             (List.range n).foldl (dsMaxStep (n, out.2.2)) 0 + 1) + 1),
         (dSub.2.1, dSub.2.2.1, ellEdge, out.2.1, out.2.2, List.replicate n 0)) ≤ 3 * m + 5 := hyv
    have hsep' : dsSepToCutReg.plan.cost ((dsBranchBuildEllFn q).2.2,
        degRun ((dsBranchBuildEllFn q).1, p.2.2)) ≤ 12 * n + 25 := hsep
    have hhell' : dsEllVLoopReg.plan.cost
        ((n * ((4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
            (List.range n).foldl (dsMaxStep (n, yV)) 0 / (md.1 * out.1.2) + 1 + 2).log2 + 2),
          0, 0, 0,
          4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
            (List.range n).foldl (dsMaxStep (n, yV)) 0 / (md.1 * out.1.2) + 1 + 1,
          (4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
            (List.range n).foldl (dsMaxStep (n, yV)) 0 / (md.1 * out.1.2) + 1 + 2).log2 + 2,
          4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
            (List.range n).foldl (dsMaxStep (n, yV)) 0 / (md.1 * out.1.2) + 1 + 1,
          4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2),
          md.1 * out.1.2,
          4 * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) * (6 * (n + 1) * md.2.2.2.2 * x.1.2.2.2.2) *
            (List.range n).foldl (dsMaxStep (n, yV)) 0 / (md.1 * out.1.2) + 1 + 1),
         (yV, List.replicate n 0)) ≤ 3 * (n * steps) + 5 := hell
    omega
  · dsimp only [dsBranchFalseReg]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
    have hq_n : (dsBranchCertFn certRun p).2.2.1.1.1.1 = n := rfl
    rw [hq_n]
    have hfb := dsFallbackCutReg_cost n
    omega

/-! #### Top-Level Dual-Branch Core Pipeline (`dsCoreRegionImpl` & `spectralDegreeSignCoreRegion`) -/

/-- Exact tape-length computation helper: given `(n, m, k, R_dc)`, computes
`L_cert = C_tc * (n + m + 1) * (clog 2 (R_dc + 2) + 1) ^ d_tc` and
`L_deg = C_td * (k + 1) * ((C_met.log2 + 16) + (d_met + 7) * clog 2 (R_dc + 2) + 1)`. -/
private def dsTapeLensFn (C_tc d_tc C_met d_met C_td : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let n := p.1; let m := p.2.1; let k := p.2.2.1; let R_dc := p.2.2.2
  let c_dc := Nat.clog 2 (R_dc + 2)
  let L_cert := C_tc * (n + m + 1) * (c_dc + 1) ^ d_tc
  let c_deg := (C_met.log2 + 16) + (d_met + 7) * c_dc
  let L_deg := C_td * (k + 1) * (c_deg + 1)
  (L_cert, L_deg)

private abbrev DSTLBase := ℕ × ℕ × (ℕ × ℕ × ℕ)

private noncomputable def dsTapeLensReg (C_tc d_tc C_met d_met C_td : ℕ) :
    VerifiedRegion (dsTapeLensFn C_tc d_tc C_met d_met C_td) :=
  ((verified_moving_action (fun p : ℕ × ℕ × ℕ × ℕ => (p.2.2.2 + 2, (p.1, p.2.1, p.2.2.1))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ) => (z.1 + 1, z)))
    |>.thenDo ((powNatRegion d_tc).first (ℕ × (ℕ × ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : DSTLBase => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion C_tc).first DSTLBase)
    |>.thenDo (verified_moving_action (fun z : ℕ × DSTLBase => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion (C_met.log2 + 16)).first (ℕ × DSTLBase))
    |>.thenDo (verified_moving_action (fun z : ℕ × ℕ × DSTLBase => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion (d_met + 7)).first (ℕ × ℕ × DSTLBase))
    |>.thenDo (verified_moving_action (fun z : ℕ × ℕ × ℕ × DSTLBase => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion C_td).first (ℕ × ℕ × ℕ × DSTLBase))
    |>.thenDo (verified_moving_action (fun z : ℕ × ℕ × ℕ × ℕ × DSTLBase =>
      let cTd := z.1; let dM7 := z.2.1; let cM16 := z.2.2.1; let cTc := z.2.2.2.1
      let b := z.2.2.2.2
      let powVal := b.1; let c_dc := b.2.1
      let n := b.2.2.1; let m := b.2.2.2.1; let k := b.2.2.2.2
      let L_cert := cTc * (n + m + 1) * powVal
      let c_deg := cM16 + dM7 * c_dc
      let L_deg := cTd * (k + 1) * (c_deg + 1)
      (L_cert, L_deg))))
    |>.congr (fun _ => rfl)

private theorem dsTapeLensReg_cost (C_tc d_tc C_met d_met C_td : ℕ) (p : ℕ × ℕ × ℕ × ℕ) :
    (dsTapeLensReg C_tc d_tc C_met d_met C_td).plan.cost p ≤
      2 * (p.2.2.2 + 2).log2 + 2 * d_tc + 30 := by
  dsimp only [dsTapeLensReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have hcl : ceilLogRegion.plan.cost (p.2.2.2 + 2) = 2 * (p.2.2.2 + 2).log2 + 6 := rfl
  have hpw := powNatRegion_cost_le d_tc (Nat.clog 2 (p.2.2.2 + 2) + 1)
  have hs : ∀ c, (BlockFlow.MaxFlow.Public.Write.scalarRegion c).plan.cost 0 = 1 := fun _ => rfl
  rw [hcl, hs, hs, hs, hs]
  omega

/-- Deterministic preparation inside the `flag_bu = 1` branch: computes `norm`, `ellEdge`, `ellMax`,
`uf`, `d1_flat`, `d2_flat`, and slices `xs` into 4 fixed disjoint windows `(xs1, xs2, xs3, xs4)`. -/
private abbrev DSPrepOut :=
  (DSBranchIn × DSBranchIn) × UnifiedVertexCutData.UnifiedFlat

private def dsPrepCoreFn (C_tc d_tc C_met d_met C_td : ℕ) (p : RoundCoreFlat × List ℕ) : DSPrepOut :=
  let x := p.1; let xs := p.2
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
  let embedDen := x.1.1.2.2.2.2
  let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let deltaNum := x.1.2.2.2.1; let deltaDen := x.1.2.2.2.2
  let norm := roundComputeNorm x
  let piTotal := norm.1.1; let qNum := norm.1.2.2.2.1; let qDen := norm.1.2.2.2.2.1
  let eMax := norm.1.2.2.2.2.2.2.2
  let D_ell := qDen * qDen * (embedDen * embedDen)
  let capSq := (qNum * qNum + 1) * (4 * k * eMax * eMax + 1) + 1
  let ellEdge := (Countdown.output dsEdgeSqRem dsEdgeSqFlag dsEdgeSqStep
    ((m * k, 0, 0, 0, k, qNum * qNum, capSq),
     (x.2.1, x.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, List.replicate m 0))).2.2.2.2.2
  let ellMax := (List.range m).foldl (dsMaxStep (m, ellEdge)) 0
  let U0 := U / (n * piTotal)
  let U_rec := if U0 ≤ 3 then 3 else U0
  let uf : UnifiedVertexCutData.UnifiedFlat := ((n, m, U_rec, 1), (x.2.1, x.2.2.1))
  let d1 := (unifiedBuildInvDegKeepFn uf).1
  let d2 := (unifiedBuildDegTwoThirdsKeepFn uf).1
  let R_unif := 128 + 2 * (2 + n + m + U) + 2 * k + embedDen + kapNum + kapDen + deltaNum + deltaDen + eMax
  let deltaNum_dc := deltaNum * R_unif
  let deltaDen_dc := deltaDen * R_unif
  let dSubR := 2 * (2 + n + m + n * U_rec)
  let R_dc := 4 + dSubR + D_ell + ellMax + deltaNum_dc + deltaDen_dc
  let lens := dsTapeLensFn C_tc d_tc C_met d_met C_td (n, m, k, R_dc)
  let L_c := lens.1; let L_d := lens.2
  let xs1 := dcSliceBits 0 L_c xs
  let xs2 := dcSliceBits L_c L_c xs
  let xs3 := dcSliceBits (L_c + L_c) L_d xs
  let xs4 := dcSliceBits (L_c + L_c + L_d) L_d xs
  let md : DSBranchMeta := (D_ell, ellMax, deltaNum_dc, deltaDen_dc, dSubR)
  ((((md, (x, d1, ellEdge)), (xs1, xs3)), ((md, (x, d2, ellEdge)), (xs2, xs4))), uf)

/-- Stage 1 of `dsPrepCoreReg`: compute `norm`, `ellEdge`, `ellMax`, keeping `xRec, xs`. -/
private abbrev DSPrep1Sc := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev DSPrep1Out := DSPrep1Sc × (RoundCoreFlat × List ℕ × List ℕ)

private def dsPrepStage1Fn (p : RoundCoreFlat × List ℕ) : DSPrep1Out :=
  let x := p.1; let xs := p.2
  let m := x.1.1.2.1; let k := x.1.1.2.2.2.1; let embedDen := x.1.1.2.2.2.2
  let norm := roundComputeNorm x
  let piTotal := norm.1.1; let qNum := norm.1.2.2.2.1; let qDen := norm.1.2.2.2.2.1
  let eMax := norm.1.2.2.2.2.2.2.2
  let D_ell := qDen * qDen * (embedDen * embedDen)
  let capSq := (qNum * qNum + 1) * (4 * k * eMax * eMax + 1) + 1
  let st := Countdown.output dsEdgeSqRem dsEdgeSqFlag dsEdgeSqStep
    ((m * k, 0, 0, 0, k, qNum * qNum, capSq),
     (x.2.1, x.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, List.replicate m 0))
  let xRec : RoundCoreFlat :=
    (x.1, (st.2.1, st.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, st.2.2.2.1, st.2.2.2.2.1))
  let ellEdge := st.2.2.2.2.2
  let ellMax := (List.range m).foldl (dsMaxStep (m, ellEdge)) 0
  ((piTotal, eMax, D_ell, ellMax, 0), (xRec, ellEdge, xs))

private abbrev DSP1R1 := RoundCoreFlat × ℕ × ℕ × ℕ × ℕ × List ℕ
private abbrev DSP1R2 := RCHdr × (List ℕ × List ℕ × List ℕ) × ℕ × ℕ × ℕ × List ℕ
private abbrev DSP1R3 := ℕ × ℕ × ℕ × RoundCoreFlat × List ℕ

private noncomputable def dsPrepStage1Reg : VerifiedRegion dsPrepStage1Fn :=
  ((roundComputeNormKeepRegion.first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : (RoundCoreFlat × RoundNormData) × List ℕ =>
      (z.1.1.1.1.2.1,
       ((z.1.1, z.1.2.1.1, z.1.2.1.2.2.2.1, z.1.2.1.2.2.2.2.1,
         z.1.2.1.2.2.2.2.2.2.2, z.2) : DSP1R1))))
    |>.thenDo (zerosRegion.first DSP1R1)
    |>.thenDo (verified_moving_action (fun z : List ℕ × DSP1R1 =>
      let out0 := z.1; let x := z.2.1; let piTot := z.2.2.1
      let qNum := z.2.2.2.1; let qDen := z.2.2.2.2.1; let eMax := z.2.2.2.2.2.1
      let xs := z.2.2.2.2.2.2
      let m := x.1.1.2.1; let k := x.1.1.2.2.2.1; let embedDen := x.1.1.2.2.2.2
      let D_ell := qDen * qDen * (embedDen * embedDen)
      let capSq := (qNum * qNum + 1) * (4 * k * eMax * eMax + 1) + 1
      ((((m * k, 0, 0, 0, k, qNum * qNum, capSq),
         (x.2.1, x.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, out0)) : DSEdgeSqState),
       ((x.1, (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1), piTot, eMax, D_ell, xs) : DSP1R2))))
    |>.thenDo (dsEdgeSqLoopReg.first DSP1R2)
    |>.thenDo (verified_moving_action (fun z : DSEdgeSqState × DSP1R2 =>
      let st := z.1; let xhdr := z.2.1; let mid := z.2.2.1
      let piTot := z.2.2.2.1; let eMax := z.2.2.2.2.1; let D_ell := z.2.2.2.2.2.1
      let xs := z.2.2.2.2.2.2
      let xRec : RoundCoreFlat :=
        (xhdr, (st.2.1, st.2.2.1, mid.1, mid.2.1, mid.2.2, st.2.2.2.1, st.2.2.2.2.1))
      (((xhdr.1.2.1, st.2.2.2.2.2), (0 : ℕ)),
       ((piTot, eMax, D_ell, xRec, xs) : DSP1R3))))
    |>.thenDo (dsMaxListReg.first DSP1R3)
    |>.thenDo (verified_moving_action (fun z : ((ℕ × List ℕ) × ℕ) × DSP1R3 =>
      (((z.2.1, z.2.2.1, z.2.2.2.1, z.1.2, (0 : ℕ)),
        (z.2.2.2.2.1, z.1.1.2, z.2.2.2.2.2)) : DSPrep1Out))))
    |>.congr (fun _ => rfl)

/-- Stage 2 of `dsPrepCoreReg`: build `uf`, `d1`, `d2`, slice `xs` into 4 windows, and duplicate
`x` and `ellEdge` for both branches. -/
private def dsPrepSlice4Fn (p : (ℕ × ℕ) × List ℕ) : List ℕ × List ℕ × List ℕ × List ℕ :=
  let L_c := p.1.1; let L_d := p.1.2; let xs := p.2
  (dcSliceBits 0 L_c xs, dcSliceBits L_c L_c xs,
   dcSliceBits (L_c + L_c) L_d xs, dcSliceBits (L_c + L_c + L_d) L_d xs)

private abbrev SliceWinOut := ((ℕ × ℕ) × List ℕ) × List ℕ

private noncomputable def dsPrepSlice4Reg : VerifiedRegion dsPrepSlice4Fn :=
  ((verified_moving_action (fun p : (ℕ × ℕ) × List ℕ => ((((0 : ℕ), p.1.1), p.2), p.1)))
    |>.thenDo (dsSliceBitWinReg.first (ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : SliceWinOut × (ℕ × ℕ) =>
      let L_c := z.2.1; let L_d := z.2.2
      (((L_c, L_c), z.1.1.2), (z.1.2, L_c, L_d))))
    |>.thenDo (dsSliceBitWinReg.first (List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : SliceWinOut × (List ℕ × ℕ × ℕ) =>
      let L_c := z.2.2.1; let L_d := z.2.2.2
      (((L_c + L_c, L_d), z.1.1.2), (z.2.1, z.1.2, L_c, L_d))))
    |>.thenDo (dsSliceBitWinReg.first (List ℕ × List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : SliceWinOut × (List ℕ × List ℕ × ℕ × ℕ) =>
      let L_c := z.2.2.2.1; let L_d := z.2.2.2.2
      (((L_c + L_c + L_d, L_d), z.1.1.2), (z.2.1, z.2.2.1, z.1.2))))
    |>.thenDo (dsSliceBitWinReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action (fun z : SliceWinOut × (List ℕ × List ℕ × List ℕ) =>
      (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))
    |>.congr (fun _ => rfl)

private theorem dsPrepSlice4Reg_cost (p : (ℕ × ℕ) × List ℕ) :
    dsPrepSlice4Reg.plan.cost p ≤ 6 * p.1.1 + 6 * p.1.2 + 30 := by
  dsimp only [dsPrepSlice4Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 : ∀ off len xs, dsSliceBitWinReg.plan.cost ((off, len), xs) = 3 * len + 4 :=
    fun _ _ _ => rfl
  rw [h1, h1, h1, h1]
  omega

private def dsPrepStage2Fn (C_tc d_tc C_met d_met C_td : ℕ) (s : DSPrep1Out) : DSPrepOut :=
  let piTotal := s.1.1; let eMax := s.1.2.1; let D_ell := s.1.2.2.1; let ellMax := s.1.2.2.2.1
  let x := s.2.1; let ellEdge := s.2.2.1; let xs := s.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1; let k := x.1.1.2.2.2.1
  let embedDen := x.1.1.2.2.2.2; let kapNum := x.1.2.1; let kapDen := x.1.2.2.1
  let deltaNum := x.1.2.2.2.1; let deltaDen := x.1.2.2.2.2
  let U0 := U / (n * piTotal)
  let U_rec := if U0 ≤ 3 then 3 else U0
  let uf : UnifiedVertexCutData.UnifiedFlat := ((n, m, U_rec, 1), (x.2.1, x.2.2.1))
  let d1 := (unifiedBuildInvDegKeepFn uf).1
  let d2 := (unifiedBuildDegTwoThirdsKeepFn uf).1
  let R_unif := 128 + 2 * (2 + n + m + U) + 2 * k + embedDen + kapNum + kapDen + deltaNum + deltaDen + eMax
  let deltaNum_dc := deltaNum * R_unif
  let deltaDen_dc := deltaDen * R_unif
  let dSubR := 2 * (2 + n + m + n * U_rec)
  let R_dc := 4 + dSubR + D_ell + ellMax + deltaNum_dc + deltaDen_dc
  let lens := dsTapeLensFn C_tc d_tc C_met d_met C_td (n, m, k, R_dc)
  let L_c := lens.1; let L_d := lens.2
  let xs1 := dcSliceBits 0 L_c xs
  let xs2 := dcSliceBits L_c L_c xs
  let xs3 := dcSliceBits (L_c + L_c) L_d xs
  let xs4 := dcSliceBits (L_c + L_c + L_d) L_d xs
  let md : DSBranchMeta := (D_ell, ellMax, deltaNum_dc, deltaDen_dc, dSubR)
  ((((md, (x, d1, ellEdge)), (xs1, xs3)), ((md, (x, d2, ellEdge)), (xs2, xs4))), uf)

private abbrev UF := UnifiedVertexCutData.UnifiedFlat
private abbrev DSP2A := DSPrep1Sc × List ℕ × List ℕ
private abbrev DSP2Tail5 := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev DSP2B := RCHdr × List ℕ × DSP2Tail5 × RoundCoreFlat × DSPrep1Sc × List ℕ × List ℕ
private abbrev DSP2C := CopyL × RCHdr × DSP2Tail5 × RoundCoreFlat × DSPrep1Sc × List ℕ × List ℕ
private abbrev DSP2D := ℕ × DSPrep1Sc × RoundCoreFlat × RoundCoreFlat × List ℕ × List ℕ
private abbrev DSP2E := DirectedCutFlat × DSP2D
private abbrev DSP2F := ℕ × DSPrep1Sc × RoundCoreFlat × RoundCoreFlat × DirectedCutFlat × DirectedCutFlat × UF × List ℕ
private abbrev DSP2G := DSBranchMeta × RoundCoreFlat × RoundCoreFlat × DirectedCutFlat × DirectedCutFlat × List ℕ × List ℕ × UF × List ℕ
private abbrev DSP2H := DSBranchMeta × RoundCoreFlat × RoundCoreFlat × DirectedCutFlat × DirectedCutFlat × List ℕ × List ℕ × UF

/-- Stage 2a-1: duplicate `x`, extract `uf` without aliasing. -/
private def dsPrep2CopyFn (s : DSPrep1Out) : UF × DSP2D :=
  let piTotal := s.1.1; let x := s.2.1; let ellEdge := s.2.2.1; let xs := s.2.2.2
  let n := x.1.1.1; let m := x.1.1.2.1; let U := x.1.1.2.2.1
  let U0 := U / (n * piTotal)
  let U_rec := if U0 ≤ 3 then 3 else U0
  let uf : UF := ((n, m, U_rec, 1), (x.2.1, x.2.2.1))
  (uf, (U_rec, s.1, x, x, ellEdge, xs))

private noncomputable def dsPrep2CopyReg : VerifiedRegion dsPrep2CopyFn :=
  ((verified_moving_action (fun s : DSPrep1Out => (s.2.1, ((s.1, s.2.2.1, s.2.2.2) : DSP2A))))
    |>.thenDo (dsCopyRoundFlatReg.first DSP2A)
    |>.thenDo (verified_moving_action (fun z : (RoundCoreFlat × RoundCoreFlat) × DSP2A =>
      let x1 := z.1.1
      (x1.2.1,
       ((x1.1, x1.2.2.1,
         (x1.2.2.2.1, x1.2.2.2.2.1, x1.2.2.2.2.2.1, x1.2.2.2.2.2.2.1, x1.2.2.2.2.2.2.2),
         z.1.2, z.2.1, z.2.2.1, z.2.2.2) : DSP2B))))
    |>.thenDo (copyNatListRegion.first DSP2B)
    |>.thenDo (verified_moving_action (fun z : CopyL × DSP2B =>
      (z.2.2.1,
       ((z.1, z.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1,
         z.2.2.2.2.2.2.2) : DSP2C))))
    |>.thenDo (copyNatListRegion.first DSP2C)
    |>.thenDo (verified_moving_action (fun z : CopyL × DSP2C =>
      let tail1 := z.2.1.1; let tailUf := z.2.1.2
      let head1 := z.1.1; let headUf := z.1.2
      let x1hdr := z.2.2.1; let t5 := z.2.2.2.1
      let x2 := z.2.2.2.2.1; let sc := z.2.2.2.2.2.1
      let ellEdge := z.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2
      let n := x1hdr.1.1; let m := x1hdr.1.2.1; let U := x1hdr.1.2.2.1
      let U0 := U / (n * sc.1); let U_rec := if U0 ≤ 3 then 3 else U0
      let uf : UF := ((n, m, U_rec, 1), (tailUf, headUf))
      let x1' : RoundCoreFlat := (x1hdr, (tail1, head1, t5.1, t5.2.1, t5.2.2.1, t5.2.2.2.1, t5.2.2.2.2))
      (uf, ((U_rec, sc, x1', x2, ellEdge, xs) : DSP2D)))))
    |>.congr (fun _ => rfl)

/-- Stage 2a-2a: build `d1` and `d2` from `uf`. -/
private def dsPrep2CapsOnlyFn (p : UF × DSP2D) : List ℕ × DSP2F :=
  let uf := p.1; let d := p.2
  let r1 := unifiedBuildInvDegKeepFn uf
  let r2 := unifiedBuildDegTwoThirdsKeepFn r1.2
  (d.2.2.2.2.1, (d.1, d.2.1, d.2.2.1, d.2.2.2.1, r1.1, r2.1, r2.2, d.2.2.2.2.2))

private noncomputable def dsPrep2CapsOnlyReg : VerifiedRegion dsPrep2CapsOnlyFn :=
  ((unifiedBuildInvDegKeepReg.first DSP2D)
    |>.thenDo (verified_moving_action (fun z : (DirectedCutFlat × UF) × DSP2D =>
      (z.1.2, ((z.1.1, z.2) : DSP2E))))
    |>.thenDo (unifiedBuildDegTwoThirdsKeepReg.first DSP2E)
    |>.thenDo (verified_moving_action (fun z : (DirectedCutFlat × UF) × DSP2E =>
      let d2 := z.1.1; let uf := z.1.2; let d1 := z.2.1; let d := z.2.2
      (d.2.2.2.2.1, ((d.1, d.2.1, d.2.2.1, d.2.2.2.1, d1, d2, uf, d.2.2.2.2.2) : DSP2F)))))
    |>.congr (fun _ => rfl)

/-- Stage 2a-2b: duplicate `ellEdge` and assemble branch metadata. -/
private def dsPrep2MetaFn (q : List ℕ × DSP2F) : (ℕ × ℕ × ℕ × ℕ) × DSP2G :=
  let ellEdge := q.1; let f := q.2
  let U_rec := f.1; let sc := f.2.1; let x1 := f.2.2.1
  let x2 := f.2.2.2.1; let d1 := f.2.2.2.2.1; let d2 := f.2.2.2.2.2.1
  let uf := f.2.2.2.2.2.2.1; let xs := f.2.2.2.2.2.2.2
  let n := x1.1.1.1; let m := x1.1.1.2.1; let U := x1.1.1.2.2.1; let k := x1.1.1.2.2.2.1
  let embedDen := x1.1.1.2.2.2.2; let kapNum := x1.1.2.1; let kapDen := x1.1.2.2.1
  let deltaNum := x1.1.2.2.2.1; let deltaDen := x1.1.2.2.2.2
  let eMax := sc.2.1; let D_ell := sc.2.2.1; let ellMax := sc.2.2.2.1
  let R_unif := 128 + 2 * (2 + n + m + U) + 2 * k + embedDen + kapNum + kapDen + deltaNum + deltaDen + eMax
  let deltaNum_dc := deltaNum * R_unif; let deltaDen_dc := deltaDen * R_unif
  let dSubR := 2 * (2 + n + m + n * U_rec)
  let R_dc := 4 + dSubR + D_ell + ellMax + deltaNum_dc + deltaDen_dc
  let md : DSBranchMeta := (D_ell, ellMax, deltaNum_dc, deltaDen_dc, dSubR)
  ((n, m, k, R_dc), (md, x1, x2, d1, d2, ellEdge, ellEdge, uf, xs))

private noncomputable def dsPrep2MetaReg : VerifiedRegion dsPrep2MetaFn :=
  ((copyNatListRegion.first DSP2F)
    |>.thenDo (verified_moving_action (fun z : CopyL × DSP2F =>
      let ell1 := z.1.1; let ell2 := z.1.2
      let U_rec := z.2.1; let sc := z.2.2.1; let x1 := z.2.2.2.1
      let x2 := z.2.2.2.2.1; let d1 := z.2.2.2.2.2.1; let d2 := z.2.2.2.2.2.2.1
      let uf := z.2.2.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2.2.2
      let n := x1.1.1.1; let m := x1.1.1.2.1; let U := x1.1.1.2.2.1; let k := x1.1.1.2.2.2.1
      let embedDen := x1.1.1.2.2.2.2; let kapNum := x1.1.2.1; let kapDen := x1.1.2.2.1
      let deltaNum := x1.1.2.2.2.1; let deltaDen := x1.1.2.2.2.2
      let eMax := sc.2.1; let D_ell := sc.2.2.1; let ellMax := sc.2.2.2.1
      let R_unif := 128 + 2 * (2 + n + m + U) + 2 * k + embedDen + kapNum + kapDen + deltaNum + deltaDen + eMax
      let deltaNum_dc := deltaNum * R_unif; let deltaDen_dc := deltaDen * R_unif
      let dSubR := 2 * (2 + n + m + n * U_rec)
      let R_dc := 4 + dSubR + D_ell + ellMax + deltaNum_dc + deltaDen_dc
      let md : DSBranchMeta := (D_ell, ellMax, deltaNum_dc, deltaDen_dc, dSubR)
      ((n, m, k, R_dc), ((md, x1, x2, d1, d2, ell1, ell2, uf, xs) : DSP2G)))))
    |>.congr (fun _ => rfl)

private def dsPrep2BuildFn (s : DSPrep1Out) : (ℕ × ℕ × ℕ × ℕ) × DSP2G :=
  dsPrep2MetaFn (dsPrep2CapsOnlyFn (dsPrep2CopyFn s))

private noncomputable def dsPrep2BuildReg : VerifiedRegion dsPrep2BuildFn :=
  ((dsPrep2CopyReg.thenDo dsPrep2CapsOnlyReg).thenDo dsPrep2MetaReg).congr (fun _ => rfl)

/-- Stage 2b: compute tape lengths and slice `xs` into 4 fixed windows. -/
private def dsPrep2SliceFn (C_tc d_tc C_met d_met C_td : ℕ)
    (p : (ℕ × ℕ × ℕ × ℕ) × DSP2G) : DSPrepOut :=
  let lens := dsTapeLensFn C_tc d_tc C_met d_met C_td p.1
  let L_c := lens.1; let L_d := lens.2
  let g := p.2; let xs := g.2.2.2.2.2.2.2.2
  let md := g.1; let x1 := g.2.1; let x2 := g.2.2.1
  let d1 := g.2.2.2.1; let d2 := g.2.2.2.2.1
  let ell1 := g.2.2.2.2.2.1; let ell2 := g.2.2.2.2.2.2.1; let uf := g.2.2.2.2.2.2.2.1
  ((((md, (x1, d1, ell1)), (dcSliceBits 0 L_c xs, dcSliceBits (L_c + L_c) L_d xs)),
    ((md, (x2, d2, ell2)), (dcSliceBits L_c L_c xs, dcSliceBits (L_c + L_c + L_d) L_d xs))), uf)

private noncomputable def dsPrep2SliceReg (C_tc d_tc C_met d_met C_td : ℕ) :
    VerifiedRegion (dsPrep2SliceFn C_tc d_tc C_met d_met C_td) :=
  (((dsTapeLensReg C_tc d_tc C_met d_met C_td).first DSP2G)
    |>.thenDo (verified_moving_action (fun z : (ℕ × ℕ) × DSP2G =>
      let g := z.2
      ((z.1, g.2.2.2.2.2.2.2.2),
       ((g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.1,
         g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1) : DSP2H))))
    |>.thenDo (dsPrepSlice4Reg.first DSP2H)
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ × List ℕ × List ℕ) × DSP2H =>
        let xs1 := z.1.1; let xs2 := z.1.2.1; let xs3 := z.1.2.2.1; let xs4 := z.1.2.2.2
        let h := z.2
        let md := h.1; let x1 := h.2.1; let x2 := h.2.2.1
        let d1 := h.2.2.2.1; let d2 := h.2.2.2.2.1
        let ell1 := h.2.2.2.2.2.1; let ell2 := h.2.2.2.2.2.2.1; let uf := h.2.2.2.2.2.2.2
        ((((md, (x1, d1, ell1)), (xs1, xs3)), ((md, (x2, d2, ell2)), (xs2, xs4))), uf))))
    |>.congr (fun _ => rfl)

private noncomputable def dsPrepCoreReg (C_tc d_tc C_met d_met C_td : ℕ) :
    VerifiedRegion (fun p : RoundCoreFlat × List ℕ =>
      dsPrep2SliceFn C_tc d_tc C_met d_met C_td (dsPrep2BuildFn (dsPrepStage1Fn p))) :=
  ((dsPrepStage1Reg.thenDo dsPrep2BuildReg).thenDo (dsPrep2SliceReg C_tc d_tc C_met d_met C_td)).congr (fun _ => rfl)

/-- Run both branches and pick the better balanced 2-way cut (`flag = 1`). -/
private def dsRunBothPickFn
    (certRun : DualCertFlat × List ℕ → DualCertOut)
    (degRun : DegreeRoundFlat × List ℕ → Output) (s : DSPrepOut) : Output :=
  let y1 := dsOneBranchFn certRun degRun s.1.1
  let y2 := dsOneBranchFn certRun degRun s.1.2
  let uf := s.2
  let ev1 := unifiedEvalCutKeepFn (uf, y1)
  let ev2 := unifiedEvalCutKeepFn (ev1.2.1, y2)
  dsPickBetterCutFn (ev2.2.1.1.1, (ev1.1.2, ev1.2.2), (ev2.1.2, ev2.2.2))

private noncomputable def dsRunBothPickReg
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun)
    (degRun : DegreeRoundFlat × List ℕ → Output) (degReg : VerifiedRegion degRun) :
    VerifiedRegion (dsRunBothPickFn certRun degRun) :=
  ((verified_moving_action (fun s : DSPrepOut => (s.1.1, (s.1.2, s.2))))
    |>.thenDo ((dsOneBranchReg certRun certReg degRun degReg).first (DSBranchIn × UF))
    |>.thenDo (verified_moving_action (fun z : Output × (DSBranchIn × UF) => (z.2.1, (z.1, z.2.2))))
    |>.thenDo ((dsOneBranchReg certRun certReg degRun degReg).first (Output × UF))
    |>.thenDo (verified_moving_action (fun z : Output × (Output × UF) => ((z.2.2, z.2.1), z.1)))
    |>.thenDo (unifiedEvalCutKeepReg.first Output)
    |>.thenDo (verified_moving_action (fun z : ((ℕ × ℕ) × (UF × Output)) × Output =>
      ((z.1.2.1, z.2), (z.1.1.2, z.1.2.2))))
    |>.thenDo (unifiedEvalCutKeepReg.first (ℕ × Output))
    |>.thenDo (verified_moving_action (fun z : ((ℕ × ℕ) × (UF × Output)) × (ℕ × Output) =>
      (z.1.2.1.1.1, (z.2.1, z.2.2), (z.1.1.2, z.1.2.2))))
    |>.thenDo dsPickBetterCutReg)
    |>.congr (fun _ => rfl)

/-- Top-level compiled core function for `spectralDegreeSignCoreRegion`:
checks bidirected + uniform `π` via `dsCheckBidirUnifFn`; if true, runs both degree-power dual
branches (`p = 1` and `p = 2/3`) via `dualCertSolverRegion` + `degreeRoundCoreRegion` +
`dsSepToCutReg` and picks the smaller balanced cut; otherwise returns `dsFallbackCutFn n`. -/
def dsCoreRunFn (C_tc d_tc C_met d_met C_td : ℕ)
    (certRun : DualCertFlat × List ℕ → DualCertOut)
    (degRun : DegreeRoundFlat × List ℕ → Output) (p : RoundCoreFlat × List ℕ) : Output :=
  let x := p.1
  let bu := dsCheckBidirUnifFn ((x.1.1.1, x.1.1.2.1), (x.2.1, x.2.2.1, x.2.2.2.1))
  if bu.1 = 1 then
    dsRunBothPickFn certRun degRun
      (dsPrep2SliceFn C_tc d_tc C_met d_met C_td (dsPrep2BuildFn (dsPrepStage1Fn p)))
  else
    dsFallbackCutFn x.1.1.1

private def dsCoreCheckWrapFn (p : RoundCoreFlat × List ℕ) : ℕ × (RoundCoreFlat × List ℕ) :=
  let x := p.1
  let bu := dsCheckBidirUnifFn ((x.1.1.1, x.1.1.2.1), (x.2.1, x.2.2.1, x.2.2.2.1))
  (bu.1, p)

private abbrev DSCWR := RCHdr × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private noncomputable def dsCoreCheckWrapReg : VerifiedRegion dsCoreCheckWrapFn :=
  ((verified_moving_action (fun p : RoundCoreFlat × List ℕ =>
      let x := p.1
      ((((x.1.1.1, x.1.1.2.1), (x.2.1, x.2.2.1, x.2.2.2.1)) : DSBidirIn),
       ((x.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, p.2) : DSCWR))))
    |>.thenDo (dsCheckBidirUnifReg.first DSCWR)
    |>.thenDo (verified_moving_action (fun z : (ℕ × DSBidirIn) × DSCWR =>
      let flag := z.1.1; let tail := z.1.2.2.1; let head := z.1.2.2.2.1; let pi := z.1.2.2.2.2
      let xhdr := z.2.1; let cV := z.2.2.1; let cE := z.2.2.2.1
      let fP := z.2.2.2.2.1; let fN := z.2.2.2.2.2.1; let xs := z.2.2.2.2.2.2
      (flag, (((xhdr, (tail, head, pi, cV, cE, fP, fN)) : RoundCoreFlat), xs)))))
    |>.congr (fun _ => rfl)

private theorem dsCoreCheckWrapReg_cost (p : RoundCoreFlat × List ℕ) :
    let x := p.1
    let n := x.1.1.1; let m := x.1.1.2.1
    dsCoreCheckWrapReg.plan.cost p ≤
      2 * ((n * n).log2 + 1) * (11 * m + 20) + 4 * n + 18 * m + 70 := by
  dsimp only [dsCoreCheckWrapReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h := dsCheckBidirUnifReg_cost
    ((p.1.1.1.1, p.1.1.1.2.1), (p.1.2.1, p.1.2.2.1, p.1.2.2.2.1))
  dsimp only at h
  omega

private def dsCoreGuard (q : ℕ × (RoundCoreFlat × List ℕ)) : Prop := q.1 = 1
private instance : DecidablePred dsCoreGuard := fun q => inferInstanceAs (Decidable (q.1 = 1))
private noncomputable def dsCoreGuardProbe : CheckedProbe dsCoreGuard :=
  compile_checked_probe(dsCoreGuard)

private noncomputable def dsCoreTrueReg (C_tc d_tc C_met d_met C_td : ℕ)
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun)
    (degRun : DegreeRoundFlat × List ℕ → Output) (degReg : VerifiedRegion degRun) :
    VerifiedRegion (fun q : ℕ × (RoundCoreFlat × List ℕ) =>
      dsRunBothPickFn certRun degRun
        (dsPrep2SliceFn C_tc d_tc C_met d_met C_td (dsPrep2BuildFn (dsPrepStage1Fn q.2)))) :=
  ((verified_moving_action (fun q : ℕ × (RoundCoreFlat × List ℕ) => q.2))
    |>.thenDo (dsPrepCoreReg C_tc d_tc C_met d_met C_td)
    |>.thenDo (dsRunBothPickReg certRun certReg degRun degReg))
    |>.congr (fun _ => rfl)

private noncomputable def dsCoreFalseReg :
    VerifiedRegion (fun q : ℕ × (RoundCoreFlat × List ℕ) => dsFallbackCutFn q.2.1.1.1.1) :=
  ((verified_moving_action (fun q : ℕ × (RoundCoreFlat × List ℕ) => q.2.1.1.1.1))
    |>.thenDo dsFallbackCutReg)
    |>.congr (fun _ => rfl)

/-- Compiled Word-RAM `VerifiedRegion` implementing `dsCoreRunFn`. -/
noncomputable def dsCoreRegionImpl (C_tc d_tc C_met d_met C_td : ℕ)
    (certRun : DualCertFlat × List ℕ → DualCertOut) (certReg : VerifiedRegion certRun)
    (degRun : DegreeRoundFlat × List ℕ → Output) (degReg : VerifiedRegion degRun) :
    VerifiedRegion (dsCoreRunFn C_tc d_tc C_met d_met C_td certRun degRun) :=
  (dsCoreCheckWrapReg
    |>.thenDo (VerifiedRegion.branch dsCoreGuard dsCoreGuardProbe
      (dsCoreTrueReg C_tc d_tc C_met d_met C_td certRun certReg degRun degReg)
      dsCoreFalseReg))
    |>.congr (fun _ => rfl)

/-! ### Section 5.3: Acceptance Predicate, Cost/Risk Analysis & `spectralDegreeSignCoreRegion` -/

/-- Acceptance predicate for `spectralDegreeSignCoreRegion` on `(I, y)`:
ALWAYS outputs a balanced 2-way vertex cut `C = Output.cutSet y` with `y.1 = 1`, `length = I.d.n`,
`I.kapDen * I.d.n ≤ 65536 * I.kapNum * min C.card Cᶜ.card`; and whenever `(I.d.toDigraph, π)` is a
bidirected simple graph `Γ` with uniform measure, BOTH the inverse-degree (`p = 1`) and
two-thirds-degree (`p = 2/3`) dual vertex-length potentials `ℓ₁, ℓ₂ ≥ 0` exist with energy
`≤ 16 * embedCost + 9 * I.deltaReal` and `min |∂⁺ C| |∂⁺ Cᶜ| ≤ 3072 * degreeSepPotential Γ ℓ_j`. -/
def dsRoundAccepts (I : RoundCoreData) (hI : I.Valid) (y : Output) : Prop :=
  y.1 = 1 ∧ y.2.2.1.length = I.d.n ∧
  I.kapDen * I.d.n ≤
    65536 * I.kapNum * min (Output.cutSet (n := I.d.n) y).card (Output.cutSet (n := I.d.n) y)ᶜ.card ∧
  ∀ (Γ : SimpleGraph (Fin I.d.n)),
    IsBidirectedOf I.d.toDigraph Γ →
    (∀ v : Fin I.d.n, I.d.toMeasure hI.d_valid v = 1 / (I.d.n : ℝ)) →
    let u := uOfRoundCore I
    let hu := uOfRoundCore_valid hI
    let d1 := u.toInvDegCutData
    let d2 := u.toDegTwoThirdsCutData
    let fNorm := normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding
    let C : Finset (Fin I.d.n) := Output.cutSet y
    (∃ ℓ₁ : Fin I.d.n → ℝ,
      (∀ v, 0 ≤ ℓ₁ v) ∧
      (∑ v : Fin I.d.n, ((d1.cVNum v : ℝ) / (d1.U : ℝ)) * (ℓ₁ v) ^ 2 ≤
        16 * embedCost d1.toDigraph
          (d1.toCapacities (UnifiedVertexCutData.toInvDegCutData_valid hu)) fNorm +
          9 * I.deltaReal) ∧
      min ((I.d.toDigraph.outBoundary C).card : ℝ) ((I.d.toDigraph.outBoundary Cᶜ).card : ℝ) ≤
        3072 * degreeSepPotential Γ ℓ₁) ∧
    (∃ ℓ₂ : Fin I.d.n → ℝ,
      (∀ v, 0 ≤ ℓ₂ v) ∧
      (∑ v : Fin I.d.n, ((d2.cVNum v : ℝ) / (d2.U : ℝ)) * (ℓ₂ v) ^ 2 ≤
        16 * embedCost d2.toDigraph
          (d2.toCapacities (UnifiedVertexCutData.toDegTwoThirdsCutData_valid hu)) fNorm +
          9 * I.deltaReal) ∧
      min ((I.d.toDigraph.outBoundary C).card : ℝ) ((I.d.toDigraph.outBoundary Cᶜ).card : ℝ) ≤
        3072 * degreeSepPotential Γ ℓ₂)

/-- Construct the `DualCertData` instance passed to `dualCertSolverRegion` in a single branch. -/
private def dsMakeDualCertData (I_unif : RoundCoreData) (d_sub : DirectedCutData)
    (hm_eq : d_sub.m = I_unif.d.m) : DualCertData where
  d := d_sub
  D_ell :=
    let norm := roundComputeNorm I_unif.toFlat
    norm.1.2.2.2.2.1 * norm.1.2.2.2.2.1 * (I_unif.embedDen * I_unif.embedDen)
  ellNum := fun e =>
    let norm := roundComputeNorm I_unif.toFlat
    norm.1.2.2.2.1 * norm.1.2.2.2.1 * dsRawArcSq I_unif (Fin.cast hm_eq e)
  deltaNum := I_unif.deltaNum * I_unif.R
  deltaDen := I_unif.deltaDen * I_unif.R

private theorem dsMakeDualCertData_valid (I_unif : RoundCoreData) (hIu : I_unif.Valid)
    (d_sub : DirectedCutData) (hd_sub : d_sub.Valid) (hm_eq : d_sub.m = I_unif.d.m) :
    (dsMakeDualCertData I_unif d_sub hm_eq).Valid := by
  have hnorm := roundComputeNorm_spec I_unif hIu
  have hqDen33 : 33 ≤ (roundComputeNorm I_unif.toFlat).1.2.2.2.2.1 := hnorm.2.2.2.2.1
  have hR : 128 ≤ I_unif.R := hIu.R_ge_128
  exact
    { d_valid := hd_sub
      D_ell_pos := by
        dsimp only [dsMakeDualCertData]
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
          (Nat.mul_pos hIu.embedDen_pos hIu.embedDen_pos)
      deltaNum_pos := Nat.mul_pos hIu.deltaNum_pos (by omega)
      deltaDen_pos := Nat.mul_pos hIu.deltaDen_pos (by omega) }

private theorem dsMakeDualCertData_deltaReal (I_unif : RoundCoreData) (hIu : I_unif.Valid)
    (d_sub : DirectedCutData) (hm_eq : d_sub.m = I_unif.d.m) :
    (dsMakeDualCertData I_unif d_sub hm_eq).deltaReal = I_unif.deltaReal := by
  unfold DualCertData.deltaReal dsMakeDualCertData RoundCoreData.deltaReal
  dsimp only
  have hR_ne : (I_unif.R : ℝ) ≠ 0 := by
    have := hIu.R_ge_128; exact_mod_cast (by omega : I_unif.R ≠ 0)
  push_cast
  exact mul_div_mul_right _ _ hR_ne

private theorem dsDualCertOut_le_inputMetric (o : DualCertOut) :
    o.1.2 ≤ inputMetric o ∧
    (∀ v : ℕ, o.2.1.getD v 0 ≤ inputMetric o) ∧
    (∀ v : ℕ, o.2.2.getD v 0 ≤ inputMetric o) := by
  rcases o with ⟨⟨flag, Dphi⟩, ⟨phiP, phiN⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le (flag, Dphi) (phiP, phiN)
    have h2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le flag Dphi
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat] at h2
    exact (le_max_right 1 Dphi).trans (h2.trans h1)
  · intro v; dsimp only
    by_cases hv : v < phiP.length
    · rw [List.getD_eq_getElem _ _ hv]
      exact ((BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_le_inputMetric_nat
        (List.getElem_mem hv)).trans
        (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_fst_le phiP phiN)).trans
        (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le (flag, Dphi) (phiP, phiN))
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  · intro v; dsimp only
    by_cases hv : v < phiN.length
    · rw [List.getD_eq_getElem _ _ hv]
      exact ((BlockFlow.Word.Program.RefineRegion.ReplayHelpers.list_mem_le_inputMetric_nat
        (List.getElem_mem hv)).trans
        (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le phiP phiN)).trans
        (BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_snd_le (flag, Dphi) (phiP, phiN))
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

/-- Elementary upper bounds on `R_dc` and `c_dc` for `I_dc = dsMakeDualCertData I_unif d_sub rfl`
where `d_sub` is `u.toInvDegCutData` or `u.toDegTwoThirdsCutData` (`u = uOfUnifRoundCore I_unif`). -/
private theorem dsMakeDualCertData_R_bounds (I_unif : RoundCoreData) (hIu : I_unif.Valid)
    (d_sub : DirectedCutData) (hm_eq : d_sub.m = I_unif.d.m)
    (hdR : d_sub.R = 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.n * (uOfUnifRoundCore I_unif).K)) :
    let I_dc := dsMakeDualCertData I_unif d_sub hm_eq
    I_unif.R ≤ I_dc.R ∧
    I_dc.R + 2 ≤ 6000 * I_unif.R ^ 9 ∧
    Nat.clog 2 (I_dc.R + 2) + 1 ≤ 15 * (Nat.clog 2 I_unif.R + 1) := by
  intro I_dc
  have hpoly := roundComputeNorm_poly I_unif hIu
  have hR128 : 128 ≤ I_unif.R := hIu.R_ge_128
  have hlo : I_unif.R ≤ I_dc.R := by
    unfold I_dc DualCertData.R dsMakeDualCertData; dsimp only
    have hdd : 1 ≤ I_unif.deltaDen := hIu.deltaDen_pos
    have : I_unif.R ≤ I_unif.deltaDen * I_unif.R := Nat.le_mul_of_pos_left _ hdd
    omega
  have hnR : I_unif.d.n ≤ I_unif.R := by unfold RoundCoreData.R DirectedCutData.R; omega
  have hmR : I_unif.d.m ≤ I_unif.R := by unfold RoundCoreData.R DirectedCutData.R; omega
  have hUR : I_unif.d.U ≤ I_unif.R := by unfold RoundCoreData.R DirectedCutData.R; omega
  have hkR : I_unif.k ≤ I_unif.R := by unfold RoundCoreData.R; omega
  have hedR : I_unif.embedDen ≤ I_unif.R := by unfold RoundCoreData.R; omega
  have heMR : I_unif.embedMax ≤ I_unif.R := by unfold RoundCoreData.R; omega
  have hdNR : I_unif.deltaNum + I_unif.deltaDen ≤ I_unif.R := by unfold RoundCoreData.R; omega
  have hK_le : (uOfUnifRoundCore I_unif).K ≤ I_unif.R + 3 :=
    (uOfUnifRoundCore_K_le I_unif).trans (by omega)
  have hdsub_le : d_sub.R ≤ 20 * I_unif.R ^ 2 := by
    rw [hdR]
    have h1 : I_unif.d.n * (uOfUnifRoundCore I_unif).K ≤ I_unif.R * (I_unif.R + 3) :=
      Nat.mul_le_mul hnR hK_le
    nlinarith
  have hqNum_le : (roundComputeNorm I_unif.toFlat).1.2.2.2.1 ≤ 32 * I_unif.R ^ 3 :=
    hpoly.2.2.2.1
  have hqDen_le : (roundComputeNorm I_unif.toFlat).1.2.2.2.2.1 ≤ 33 * I_unif.R ^ 3 :=
    hpoly.2.2.2.2.1
  have hDell_le : I_dc.D_ell ≤ 1089 * I_unif.R ^ 8 := by
    unfold I_dc dsMakeDualCertData; dsimp only
    calc (roundComputeNorm I_unif.toFlat).1.2.2.2.2.1 * (roundComputeNorm I_unif.toFlat).1.2.2.2.2.1 *
            (I_unif.embedDen * I_unif.embedDen)
        ≤ (33 * I_unif.R ^ 3) * (33 * I_unif.R ^ 3) * (I_unif.R * I_unif.R) :=
          Nat.mul_le_mul (Nat.mul_le_mul hqDen_le hqDen_le) (Nat.mul_le_mul hedR hedR)
      _ = 1089 * I_unif.R ^ 8 := by ring
  have hellMax_le : I_dc.ellMax ≤ 4096 * I_unif.R ^ 9 := by
    unfold DualCertData.ellMax
    refine Finset.sup_le fun e _ => ?_
    unfold I_dc dsMakeDualCertData; dsimp only
    have hraw := dsRawArcSq_le I_unif (Fin.cast hm_eq e)
    have hraw_R : dsRawArcSq I_unif (Fin.cast hm_eq e) ≤ 4 * I_unif.R ^ 3 := by
      calc dsRawArcSq I_unif (Fin.cast hm_eq e)
          ≤ 4 * I_unif.k * I_unif.embedMax * I_unif.embedMax := hraw
        _ ≤ 4 * I_unif.R * I_unif.R * I_unif.R :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hkR) heMR) heMR
        _ = 4 * I_unif.R ^ 3 := by ring
    calc (roundComputeNorm I_unif.toFlat).1.2.2.2.1 * (roundComputeNorm I_unif.toFlat).1.2.2.2.1 *
            dsRawArcSq I_unif (Fin.cast hm_eq e)
        ≤ (32 * I_unif.R ^ 3) * (32 * I_unif.R ^ 3) * (4 * I_unif.R ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul hqNum_le hqNum_le) hraw_R
      _ = 4096 * I_unif.R ^ 9 := by ring
  have hdel_le : I_dc.deltaNum + I_dc.deltaDen ≤ I_unif.R ^ 2 := by
    unfold I_dc dsMakeDualCertData; dsimp only
    calc I_unif.deltaNum * I_unif.R + I_unif.deltaDen * I_unif.R
        = (I_unif.deltaNum + I_unif.deltaDen) * I_unif.R := by ring
      _ ≤ I_unif.R * I_unif.R := Nat.mul_le_mul_right _ hdNR
      _ = I_unif.R ^ 2 := by ring
  have hR2_le_R9 : I_unif.R ^ 2 ≤ I_unif.R ^ 9 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hR8_le_R9 : I_unif.R ^ 8 ≤ I_unif.R ^ 9 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h1_le_R9 : 1 ≤ I_unif.R ^ 9 := Nat.one_le_pow _ _ (by omega)
  have hhi : I_dc.R + 2 ≤ 6000 * I_unif.R ^ 9 := by
    unfold DualCertData.R
    have hd_eq : I_dc.d.R = d_sub.R := rfl
    rw [hd_eq]
    have : 4 + d_sub.R + I_dc.D_ell + I_dc.ellMax + I_dc.deltaNum + I_dc.deltaDen + 2 ≤
        6 * I_unif.R ^ 9 + 20 * I_unif.R ^ 9 + 1089 * I_unif.R ^ 9 + 4096 * I_unif.R ^ 9 +
        I_unif.R ^ 9 := by omega
    omega
  have hclog : Nat.clog 2 (I_dc.R + 2) + 1 ≤ 15 * (Nat.clog 2 I_unif.R + 1) := by
    have h1 := dsClog_le_poly (I_dc.R + 2) hhi
    have h2 : (6000 : ℕ).log2 = 12 := by decide
    rw [h2] at h1
    omega
  exact ⟨hlo, hhi, hclog⟩

/-- `cVNum` bounds on `u.toInvDegCutData` and `u.toDegTwoThirdsCutData`: both satisfy
`1 ≤ cVNum v` and `cVNum v / U ≤ 2`. -/
private theorem dsInvDeg_cV_bounds {u : UnifiedVertexCutData} (hu : u.Valid) (v : Fin u.n) :
    1 ≤ u.toInvDegCutData.cVNum v ∧
    (u.toInvDegCutData.cVNum v : ℝ) / (u.toInvDegCutData.U : ℝ) ≤ 2 := by
  have hn : 2 ≤ u.n := hu.n_ge_two
  have hK3 : 3 ≤ u.K := u.K_ge_three
  unfold UnifiedVertexCutData.toInvDegCutData; dsimp only
  have hq1 : 1 ≤ (u.n + u.degOut v) / (u.degOut v + 1) :=
    Nat.div_pos (by omega) (Nat.succ_pos _)
  have hq_le : (u.n + u.degOut v) / (u.degOut v + 1) ≤ u.n := by
    refine Nat.div_le_of_le_mul ?_
    have : (u.degOut v + 1) * u.n = u.n + u.degOut v * u.n := by ring
    have : u.degOut v ≤ u.degOut v * u.n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨Nat.mul_pos (by omega) hq1, ?_⟩
  have hU_pos : (0 : ℝ) < ((u.n * u.K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [div_le_iff₀ hU_pos]
  have hnat : u.K * ((u.n + u.degOut v) / (u.degOut v + 1)) ≤ 2 * (u.n * u.K) := by
    calc u.K * ((u.n + u.degOut v) / (u.degOut v + 1))
        ≤ u.K * u.n := Nat.mul_le_mul_left u.K hq_le
      _ ≤ 2 * (u.n * u.K) := by
          have : u.K * u.n = u.n * u.K := by ring
          omega
  have hreal : ((u.K * ((u.n + u.degOut v) / (u.degOut v + 1)) : ℕ) : ℝ) ≤ ((2 * (u.n * u.K) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal ⊢; linarith

private theorem dsDegTwoThirds_cV_bounds {u : UnifiedVertexCutData} (hu : u.Valid) (v : Fin u.n) :
    1 ≤ u.toDegTwoThirdsCutData.cVNum v ∧
    (u.toDegTwoThirdsCutData.cVNum v : ℝ) / (u.toDegTwoThirdsCutData.U : ℝ) ≤ 2 := by
  have hn : 2 ≤ u.n := hu.n_ge_two
  have hK3 : 3 ≤ u.K := u.K_ge_three
  obtain ⟨hq1, hqn⟩ := UnifiedVertexCutData.degTwoThirdsQ_bounds hn (u.degOut v)
  unfold UnifiedVertexCutData.toDegTwoThirdsCutData; dsimp only
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hq1, ?_⟩
  have hU_pos : (0 : ℝ) < ((u.n * u.K : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [div_le_iff₀ hU_pos]
  have hnat : 2 * u.K * UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v) ≤ 2 * (u.n * u.K) := by
    calc 2 * u.K * UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v)
        ≤ 2 * u.K * u.n := Nat.mul_le_mul_left _ hqn
      _ = 2 * (u.n * u.K) := by ring
  have hreal : ((2 * u.K * UnifiedVertexCutData.degTwoThirdsQ u.n (u.degOut v) : ℕ) : ℝ) ≤
      ((2 * (u.n * u.K) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal ⊢; linarith

private theorem dsMakeDualCertData_R_eq (I_unif : RoundCoreData)
    (d_a d_b : DirectedCutData) (hm_a : d_a.m = I_unif.d.m) (hm_b : d_b.m = I_unif.d.m)
    (hdR : d_a.R = d_b.R) :
    (dsMakeDualCertData I_unif d_a hm_a).R = (dsMakeDualCertData I_unif d_b hm_b).R := by
  have hell : (dsMakeDualCertData I_unif d_a hm_a).ellMax =
      (dsMakeDualCertData I_unif d_b hm_b).ellMax := by
    unfold DualCertData.ellMax dsMakeDualCertData; dsimp only
    apply le_antisymm
    · refine Finset.sup_le fun e _ => ?_
      have hcast : Fin.cast hm_b (Fin.cast (hm_a.trans hm_b.symm) e) = Fin.cast hm_a e := by
        ext; rfl
      rw [← hcast]
      exact Finset.le_sup (f := fun e' : Fin d_b.m =>
        (roundComputeNorm I_unif.toFlat).1.2.2.2.1 * (roundComputeNorm I_unif.toFlat).1.2.2.2.1 *
          dsRawArcSq I_unif (Fin.cast hm_b e'))
        (Finset.mem_univ (Fin.cast (hm_a.trans hm_b.symm) e))
    · refine Finset.sup_le fun e _ => ?_
      have hcast : Fin.cast hm_a (Fin.cast (hm_b.trans hm_a.symm) e) = Fin.cast hm_b e := by
        ext; rfl
      rw [← hcast]
      exact Finset.le_sup (f := fun e' : Fin d_a.m =>
        (roundComputeNorm I_unif.toFlat).1.2.2.2.1 * (roundComputeNorm I_unif.toFlat).1.2.2.2.1 *
          dsRawArcSq I_unif (Fin.cast hm_a e'))
        (Finset.mem_univ (Fin.cast (hm_b.trans hm_a.symm) e))
  change 4 + d_a.R + (dsMakeDualCertData I_unif d_a hm_a).D_ell +
      (dsMakeDualCertData I_unif d_a hm_a).ellMax +
      (dsMakeDualCertData I_unif d_a hm_a).deltaNum +
      (dsMakeDualCertData I_unif d_a hm_a).deltaDen =
    4 + d_b.R + (dsMakeDualCertData I_unif d_b hm_b).D_ell +
      (dsMakeDualCertData I_unif d_b hm_b).ellMax +
      (dsMakeDualCertData I_unif d_b hm_b).deltaNum +
      (dsMakeDualCertData I_unif d_b hm_b).deltaDen
  rw [hdR, hell]; rfl

/-- Standalone single-branch specification: whenever `flag_bu = 1` (giving `Γ, hB, hU`) and
`dsBranchGuard q` holds on a branch `d_sub` (`d1` or `d2`), the constructed `DegreeRoundData`
satisfies `built.1 = J.toFlat`, `J.Valid Γ`, polynomial `J.R` / `maxA` bounds, and the dual-energy
inequality `∑ cV(v) * J.ellReal(v)² ≤ 16 * embedCost + 9 * I_unif.deltaReal`. -/
private theorem dsBranchSpec_aux
    (certRun : DualCertFlat × List ℕ → DualCertOut) (C_met d_met : ℕ)
    (hCert_acc : ∀ (I : DualCertData) (hI : I.Valid) (xs : List ℕ),
      (certRun (I.toFlat, xs)).1.1 = 1 → I.Accepts hI (certRun (I.toFlat, xs)))
    (hCert_met : ∀ (I : DualCertData) (_ : I.Valid) (xs : List ℕ),
      inputMetric (certRun (I.toFlat, xs)) ≤ C_met * (I.R + 2) ^ d_met)
    (I_unif : RoundCoreData) (hIu : I_unif.Valid)
    (d1 : DirectedCutData) (hm1 : d1.m = I_unif.d.m)
    (hRdc_lo : I_unif.R ≤ (dsMakeDualCertData I_unif d1 hm1).R)
    (ellEdge : List ℕ)
    (hellEdge_len : ellEdge.length = I_unif.d.m)
    (hellEdge_get : ∀ e : Fin I_unif.d.m,
      ellEdge.getD e.val 0 =
        (roundComputeNorm I_unif.toFlat).1.2.2.2.1 * (roundComputeNorm I_unif.toFlat).1.2.2.2.1 *
          dsRawArcSq I_unif e)
    (d_sub : DirectedCutData) (hd_sub : d_sub.Valid)
    (hn_s : d_sub.n = I_unif.d.n) (hm_s : d_sub.m = I_unif.d.m)
    (ht_s : ∀ e : Fin d_sub.m, (d_sub.tail e).val = (I_unif.d.tail (Fin.cast hm_s e)).val)
    (hh_s : ∀ e : Fin d_sub.m, (d_sub.head e).val = (I_unif.d.head (Fin.cast hm_s e)).val)
    (hcE_s : ∀ e : Fin d_sub.m, d_sub.cENum e = 0)
    (hcV_pos : ∀ v : Fin d_sub.n, 1 ≤ d_sub.cVNum v)
    (hcV_le2 : ∀ v : Fin d_sub.n, (d_sub.cVNum v : ℝ) / (d_sub.U : ℝ) ≤ 2)
    (hdR_s : d_sub.R = d1.R)
    {Γ : SimpleGraph (Fin I_unif.d.n)}
    (hB : IsBidirectedOf I_unif.d.toDigraph Γ)
    (hU : ∀ v : Fin I_unif.d.n, I_unif.d.toMeasure hIu.d_valid v = 1 / (I_unif.d.n : ℝ))
    (xs_c xs_d : List ℕ) :
    let norm := roundComputeNorm I_unif.toFlat
    let qDen := norm.1.2.2.2.2.1
    let D_ell := qDen * qDen * (I_unif.embedDen * I_unif.embedDen)
    let I_dc1 := dsMakeDualCertData I_unif d1 hm1
    let md : DSBranchMeta :=
      (D_ell, I_dc1.ellMax, I_unif.deltaNum * I_unif.R, I_unif.deltaDen * I_unif.R, d1.R)
    let I_dc := dsMakeDualCertData I_unif d_sub hm_s
    let p : DSBranchIn := ((md, (I_unif.toFlat, DirectedCutData.toFlat d_sub, ellEdge)), (xs_c, xs_d))
    let q := dsBranchCertFn certRun p
    q.1 = certRun (I_dc.toFlat, xs_c) ∧
    (dsBranchGuard q →
      let built := dsBranchBuildEllFn q
      let yV := (dsBranchYVStageFn q).1.1
      let D_L := 6 * (I_unif.d.n + 1) * d1.R * I_unif.deltaDen
      let J : DegreeRoundData :=
        { core := I_unif
          ellNum := fun v => built.1.2.2.getD v.val 0
          ellDen := D_L }
      built.1 = J.toFlat ∧
      J.Valid Γ ∧
      I_unif.R ≤ J.R ∧
      Nat.clog 2 J.R + 1 ≤ (C_met.log2 + 16) + (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 1 ∧
      (4 * D_L * D_L * ((List.range I_unif.d.n).foldl (dsMaxStep (I_unif.d.n, yV)) 0) /
          (D_ell * q.1.1.2) + 1 + 2).log2 + 2 ≤
        2 * (C_met.log2 + 16) + 2 * (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 6 ∧
      ∑ v : Fin d_sub.n, ((d_sub.cVNum v : ℝ) / (d_sub.U : ℝ)) *
          (J.ellReal (Fin.cast hn_s v)) ^ 2 ≤
        16 * embedCost d_sub.toDigraph (d_sub.toCapacities hd_sub)
          (fun v => normalizeEmbed (I_unif.d.toMeasure hIu.d_valid)
            I_unif.toEmbedding (Fin.cast hn_s v)) + 9 * I_unif.deltaReal) := by
  intro norm qDen D_ell I_dc1 md I_dc p q
  have hR_Iu : 128 ≤ I_unif.R := hIu.R_ge_128
  let hIdc := dsMakeDualCertData_valid I_unif hIu d_sub hd_sub hm_s
  have hdcFlat_eq :
      ((((DirectedCutData.toFlat d_sub).1.1, (DirectedCutData.toFlat d_sub).1.2.1,
         (DirectedCutData.toFlat d_sub).1.2.2.1, md.1, md.2.2.1, md.2.2.2.1),
        ((DirectedCutData.toFlat d_sub).2.1, (DirectedCutData.toFlat d_sub).2.2.1,
         (DirectedCutData.toFlat d_sub).2.2.2.2.2, (DirectedCutData.toFlat d_sub).2.2.2.1, ellEdge)) :
        DualCertFlat) = I_dc.toFlat := by
    unfold DualCertData.toFlat DirectedCutData.toFlat I_dc dsMakeDualCertData
    dsimp only [md, D_ell, qDen, norm]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
    apply List.ext_getElem (by simp [hellEdge_len, hm_s])
    intro i hi1 _
    have hi : i < d_sub.m := by rw [hellEdge_len, ← hm_s] at hi1; exact hi1
    rw [List.getElem_ofFn]
    have hget := hellEdge_get ⟨i, by omega⟩
    rwa [List.getD_eq_getElem _ _ (by rw [hellEdge_len]; omega)] at hget
  have hq1_eq : q.1 = certRun (I_dc.toFlat, xs_c) := by
    unfold q dsBranchCertFn; dsimp only; rw [hdcFlat_eq]
  refine ⟨hq1_eq, fun hg => ?_⟩
  intro built yV D_L J
  have hAcc : I_dc.Accepts hIdc q.1 := by
    rw [hq1_eq]
    exact hCert_acc I_dc hIdc xs_c (by rw [← hq1_eq]; exact hg.1)
  have hMet : inputMetric q.1 ≤ C_met * (I_dc.R + 2) ^ d_met := by
    rw [hq1_eq]; exact hCert_met I_dc hIdc xs_c
  have hIdc_R_eq : I_dc.R = I_dc1.R := by
    have hell : I_dc.ellMax = I_dc1.ellMax := by
      unfold DualCertData.ellMax I_dc I_dc1 dsMakeDualCertData; dsimp only
      apply le_antisymm
      · refine Finset.sup_le fun e _ =>
          Finset.le_sup (f := fun e' : Fin d1.m =>
            norm.1.2.2.2.1 * norm.1.2.2.2.1 * dsRawArcSq I_unif (Fin.cast hm1 e'))
            (Finset.mem_univ (Fin.cast (hm_s.trans hm1.symm) e))
      · refine Finset.sup_le fun e _ => by
          simpa using Finset.le_sup (f := fun e' : Fin d_sub.m =>
            norm.1.2.2.2.1 * norm.1.2.2.2.1 * dsRawArcSq I_unif (Fin.cast hm_s e'))
            (Finset.mem_univ (Fin.cast (hm1.trans hm_s.symm) e))
    change 4 + d_sub.R + I_dc.D_ell + I_dc.ellMax + I_dc.deltaNum + I_dc.deltaDen =
      4 + d1.R + I_dc1.D_ell + I_dc1.ellMax + I_dc1.deltaNum + I_dc1.deltaDen
    rw [hdR_s, hell]; rfl
  -- Verify `dsYVLoop_spec` and `dsEllVLoop_spec` on `yV` and `built.1.2.2`.
  set maxPhiP := (List.range I_unif.d.n).foldl (dsMaxStep (I_unif.d.n, q.1.2.1)) 0
  set maxPhiN := (List.range I_unif.d.n).foldl (dsMaxStep (I_unif.d.n, q.1.2.2)) 0
  set capY := (I_dc1.ellMax + 1) * q.1.1.2 + 2 * D_ell * (maxPhiP + maxPhiN + 1) + 1
  have hcapY : ∀ e : Fin I_unif.d.m,
      ellEdge.getD e.val 0 * q.1.1.2 +
        D_ell * (q.1.2.1.getD (I_unif.d.head e).val 0 + q.1.2.2.getD (I_unif.d.tail e).val 0) ≤ capY := by
    intro e
    have h1 : ellEdge.getD e.val 0 ≤ I_dc1.ellMax := by
      rw [hellEdge_get e]
      exact I_dc1.ellNum_le_ellMax (Fin.cast hm1.symm e)
    have h2 := dsMaxList_ge I_unif.d.n q.1.2.1 (I_unif.d.head e).val (I_unif.d.head e).isLt
    have h3 := dsMaxList_ge I_unif.d.n q.1.2.2 (I_unif.d.tail e).val (I_unif.d.tail e).isLt
    have hm1' : ellEdge.getD e.val 0 * q.1.1.2 ≤ (I_dc1.ellMax + 1) * q.1.1.2 :=
      Nat.mul_le_mul_right _ (by omega)
    have hm2 : D_ell * (q.1.2.1.getD (I_unif.d.head e).val 0 + q.1.2.2.getD (I_unif.d.tail e).val 0) ≤
        2 * D_ell * (maxPhiP + maxPhiN + 1) := by
      calc D_ell * (q.1.2.1.getD (I_unif.d.head e).val 0 + q.1.2.2.getD (I_unif.d.tail e).val 0)
          ≤ D_ell * (maxPhiP + maxPhiN + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 * D_ell * (maxPhiP + maxPhiN + 1) := by
            have : 2 * D_ell * (maxPhiP + maxPhiN + 1) = 2 * (D_ell * (maxPhiP + maxPhiN + 1)) := by ring
            omega
    dsimp only [capY]; omega
  have htail_list : (DirectedCutData.toFlat d_sub).2.1 = List.ofFn fun e : Fin I_unif.d.m => (I_unif.d.tail e).val := by
    apply List.ext_getElem (by simp [DirectedCutData.toFlat, hm_s])
    intro i hi1 _; have hi : i < d_sub.m := by simpa [DirectedCutData.toFlat] using hi1
    simp only [DirectedCutData.toFlat, List.getElem_ofFn]
    exact ht_s ⟨i, hi⟩
  have hhead_list : (DirectedCutData.toFlat d_sub).2.2.1 = List.ofFn fun e : Fin I_unif.d.m => (I_unif.d.head e).val := by
    apply List.ext_getElem (by simp [DirectedCutData.toFlat, hm_s])
    intro i hi1 _; have hi : i < d_sub.m := by simpa [DirectedCutData.toFlat] using hi1
    simp only [DirectedCutData.toFlat, List.getElem_ofFn]
    exact hh_s ⟨i, hi⟩
  have hyV_eq : yV = (Countdown.run dsYVFlag dsYVStep I_unif.d.m
      ((I_unif.d.m, 0, D_ell, q.1.1.2, capY),
       (List.ofFn fun e => (I_unif.d.tail e).val, List.ofFn fun e => (I_unif.d.head e).val,
        ellEdge, q.1.2.1, q.1.2.2, List.replicate I_unif.d.n 0))).2.2.2.2.2.2 := by
    unfold yV dsBranchYVStageFn
    dsimp only [capY, maxPhiP, maxPhiN, q, dsBranchCertFn, p, md, RoundCoreData.toFlat]
    rw [htail_list, hhead_list]
    rfl
  have hyV_spec := dsYVLoop_spec I_unif.d.tail I_unif.d.head ellEdge q.1.2.1 q.1.2.2
    D_ell q.1.1.2 capY hcapY
  dsimp only at hyV_spec
  rw [← hyV_eq] at hyV_spec
  set maxY := (List.range I_unif.d.n).foldl (dsMaxStep (I_unif.d.n, yV)) 0
  set Dy := D_ell * q.1.1.2
  set maxA := 4 * D_L * D_L * maxY / Dy + 1
  have hmaxA : ∀ v < I_unif.d.n, 4 * D_L * D_L * yV.getD v 0 / Dy + 1 ≤ maxA := by
    intro v hv
    have h1 := dsMaxList_ge I_unif.d.n yV v hv
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)) 1
  have hellV_spec := dsEllVLoop_spec I_unif.d.n (4 * D_L * D_L) Dy maxA (maxA + 1) yV hmaxA le_rfl
  have hbuilt_ell : built.1.2.2 = (Countdown.run dsEllVFlag dsEllVStep
      (I_unif.d.n * ((maxA + 2).log2 + 2))
      ((I_unif.d.n * ((maxA + 2).log2 + 2), 0, 0, 0, maxA + 1, (maxA + 2).log2 + 2, maxA + 1,
        4 * D_L * D_L, Dy, maxA + 1), (yV, List.replicate I_unif.d.n 0))).2.2 := by
    unfold built dsBranchBuildEllFn
    dsimp only [maxA, maxY, Dy, D_L, yV, q, dsBranchCertFn, p, md, RoundCoreData.toFlat]
    rfl
  dsimp only at hellV_spec
  rw [← hbuilt_ell] at hellV_spec
  have hbuilt_toFlat : built.1 = J.toFlat := by
    unfold DegreeRoundData.toFlat J
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply List.ext_getElem (by simp [hellV_spec.1])
    intro i hi1 _
    have hi : i < I_unif.d.n := by rw [hellV_spec.1] at hi1; exact hi1
    rw [List.getElem_ofFn]; dsimp only
    rw [List.getD_eq_getElem _ _ (by rw [hellV_spec.1]; exact hi)]
  -- Apply `dsDualToEll_lip_and_energy`!
  have hDual := dsDualToEll_lip_and_energy I_unif hIu hB hU d_sub hd_sub hn_s hm_s ht_s hh_s
    hcE_s hcV_pos hcV_le2 I_dc hIdc rfl rfl (fun _ => rfl)
    (dsMakeDualCertData_deltaReal I_unif hIu d_sub hm_s) q.1 hAcc yV
    (fun e => by
      have h1 := hyV_spec.2.1 e
      rwa [hellEdge_get e] at h1)
    (fun v B hBv => hyV_spec.2.2 v B fun e hhe => by
      rw [hellEdge_get e]; exact hBv e hhe)
  have hJ_eq : J = { core := I_unif
                     ellNum := fun v => Nat.sqrt (4 * (6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen) *
                       (6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen) * yV.getD v.val 0 /
                       (I_dc.D_ell * q.1.1.2) + 1) + 1
                     ellDen := 6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen } := by
    unfold J; dsimp only [D_L]
    rw [hdR_s]
    congr 1
    funext v
    exact hellV_spec.2 v.val v.isLt
  -- Bound `J.R` and `maxA` via `inputMetric q.1 ≤ C_met * (I_dc1.R + 2)^d_met`.
  have hMet1 : inputMetric q.1 ≤ C_met * (I_dc1.R + 2) ^ d_met := hIdc_R_eq ▸ hMet
  obtain ⟨hDphi_m, hphiP_m, hphiN_m⟩ := dsDualCertOut_le_inputMetric q.1
  set B_dc := I_dc1.R + 2
  have hRdc_lo' : I_unif.R ≤ I_dc1.R := hRdc_lo
  have hBdc_ge : 128 ≤ B_dc := by omega
  have hDL_le : D_L ≤ 12 * B_dc ^ 3 := by
    have hnB : I_unif.d.n + 1 ≤ 2 * B_dc := by
      have : I_unif.d.n ≤ I_unif.R := by unfold RoundCoreData.R DirectedCutData.R; omega
      omega
    have hd1B : d1.R ≤ B_dc := by
      unfold B_dc I_dc1 DualCertData.R dsMakeDualCertData; dsimp only; omega
    have hddB : I_unif.deltaDen ≤ B_dc := by
      have : I_unif.deltaDen ≤ I_unif.R := by unfold RoundCoreData.R; omega
      omega
    calc D_L = 6 * (I_unif.d.n + 1) * d1.R * I_unif.deltaDen := rfl
      _ ≤ 6 * (2 * B_dc) * B_dc * B_dc :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hnB) hd1B) hddB
      _ = 12 * B_dc ^ 3 := by ring
  have hmaxY_le : maxY ≤ 2 * B_dc * (C_met * B_dc ^ d_met) := by
    refine dsMaxList_le I_unif.d.n _ yV fun i hi => ?_
    refine hyV_spec.2.2 ⟨i, hi⟩ _ fun e _ => ?_
    refine (Nat.sub_le _ _).trans ?_
    have he1 : ellEdge.getD e.val 0 ≤ I_dc1.ellMax := by
      rw [hellEdge_get e]; exact I_dc1.ellNum_le_ellMax (Fin.cast hm1.symm e)
    have heB : I_dc1.ellMax + 2 * D_ell ≤ 2 * B_dc := by
      have : I_dc1.ellMax + I_dc1.D_ell ≤ I_dc1.R := by
        unfold DualCertData.R; omega
      have hDeq : I_dc1.D_ell = D_ell := rfl
      dsimp only [B_dc]; omega
    have hm1' : ellEdge.getD e.val 0 * q.1.1.2 ≤ I_dc1.ellMax * (C_met * B_dc ^ d_met) :=
      Nat.mul_le_mul he1 (hDphi_m.trans hMet1)
    have hm2 : D_ell * (q.1.2.1.getD i 0 + q.1.2.2.getD (I_unif.d.tail e).val 0) ≤
        2 * D_ell * (C_met * B_dc ^ d_met) := by
      have hp := Nat.add_le_add ((hphiP_m i).trans hMet1) ((hphiN_m (I_unif.d.tail e).val).trans hMet1)
      calc D_ell * (q.1.2.1.getD i 0 + q.1.2.2.getD (I_unif.d.tail e).val 0)
          ≤ D_ell * (C_met * B_dc ^ d_met + C_met * B_dc ^ d_met) := Nat.mul_le_mul_left _ hp
        _ = 2 * D_ell * (C_met * B_dc ^ d_met) := by ring
    calc ellEdge.getD e.val 0 * q.1.1.2 +
            D_ell * (q.1.2.1.getD i 0 + q.1.2.2.getD (I_unif.d.tail e).val 0)
        ≤ I_dc1.ellMax * (C_met * B_dc ^ d_met) + 2 * D_ell * (C_met * B_dc ^ d_met) :=
          Nat.add_le_add hm1' hm2
      _ = (I_dc1.ellMax + 2 * D_ell) * (C_met * B_dc ^ d_met) := by ring
      _ ≤ 2 * B_dc * (C_met * B_dc ^ d_met) := Nat.mul_le_mul_right _ heB
  have hmaxA_le : maxA + 2 ≤ 1200 * (C_met + 1) * B_dc ^ (d_met + 7) := by
    have hdiv : 4 * D_L * D_L * maxY / Dy ≤ 4 * D_L * D_L * maxY := Nat.div_le_self _ _
    have hprod : 4 * D_L * D_L * maxY ≤ 1152 * C_met * B_dc ^ (d_met + 7) := by
      calc 4 * D_L * D_L * maxY
          ≤ 4 * (12 * B_dc ^ 3) * (12 * B_dc ^ 3) * (2 * B_dc * (C_met * B_dc ^ d_met)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hDL_le) hDL_le) hmaxY_le
        _ = 1152 * C_met * B_dc ^ (d_met + 7) := by ring
    have h1_le : 1 ≤ B_dc ^ (d_met + 7) := Nat.one_le_pow _ _ (by omega)
    have hdist : 1200 * (C_met + 1) * B_dc ^ (d_met + 7) =
        1200 * C_met * B_dc ^ (d_met + 7) + 1200 * B_dc ^ (d_met + 7) := by ring
    have h1152 : 1152 * C_met * B_dc ^ (d_met + 7) ≤ 1200 * C_met * B_dc ^ (d_met + 7) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    dsimp only [maxA]; omega
  have hJR_le : J.R ≤ 2000 * (C_met + 1) * B_dc ^ (d_met + 7) := by
    have hellMax_J : J.ellMax ≤ maxA + 1 := by
      have hfold : ∀ k ≤ I_unif.d.n,
          (List.range k).foldl
            (fun acc v => max acc (if h : v < I_unif.d.n then J.ellNum ⟨v, h⟩ else 0)) 0 ≤ maxA + 1 := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 := ih (by omega)
          rw [dif_pos (by omega : k < I_unif.d.n)]
          have h2 : J.ellNum ⟨k, show k < J.core.d.n by dsimp only [J]; omega⟩ ≤ maxA + 1 := by
            change built.1.2.2.getD k 0 ≤ maxA + 1
            rw [hellV_spec.2 k (by omega)]
            have hs := Nat.sqrt_le_self (4 * D_L * D_L * yV.getD k 0 / Dy + 1)
            have hm := hmaxA k (by omega)
            omega
          exact max_le h1 h2
      change (List.range I_unif.d.n).foldl
        (fun acc v => max acc (if h : v < I_unif.d.n then J.ellNum ⟨v, h⟩ else 0)) 0 ≤ maxA + 1
      exact hfold I_unif.d.n le_rfl
    have h1_le : 1 ≤ B_dc ^ (d_met + 7) := Nat.one_le_pow _ _ (by omega)
    have hB1 : B_dc ≤ B_dc ^ (d_met + 7) := by
      calc B_dc = B_dc ^ 1 := (pow_one _).symm
        _ ≤ B_dc ^ (d_met + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    have hB3 : B_dc ^ 3 ≤ B_dc ^ (d_met + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    have hIU_B : I_unif.R ≤ B_dc := by dsimp only [B_dc]; omega
    have hdist : 2000 * (C_met + 1) * B_dc ^ (d_met + 7) =
        1200 * (C_met + 1) * B_dc ^ (d_met + 7) + 800 * (C_met + 1) * B_dc ^ (d_met + 7) := by ring
    have h800 : 14 * B_dc ^ (d_met + 7) ≤ 800 * (C_met + 1) * B_dc ^ (d_met + 7) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold DegreeRoundData.R
    change I_unif.R + J.ellMax + D_L ≤ _
    omega
  have hclog_JR : Nat.clog 2 J.R + 1 ≤ (C_met.log2 + 16) + (d_met + 7) * Nat.clog 2 B_dc + 1 := by
    have h1 := dsClog_le_poly J.R hJR_le
    have h2000 : (2000 * (C_met + 1)).log2 + 1 ≤ C_met.log2 + 14 := by
      have hC : C_met + 1 ≤ 2 ^ (C_met.log2 + 2) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C_met
        rw [← Nat.log2_eq_log_two] at this
        have hpow : 2 ^ (C_met.log2 + 2) = 2 * 2 ^ (C_met.log2 + 1) := by ring
        omega
      have h2k : 2000 ≤ 2 ^ 11 := by decide
      have hprod : 2000 * (C_met + 1) ≤ 2 ^ (C_met.log2 + 13) := by
        calc 2000 * (C_met + 1) ≤ 2 ^ 11 * 2 ^ (C_met.log2 + 2) := Nat.mul_le_mul h2k hC
          _ = 2 ^ (C_met.log2 + 13) := by rw [← pow_add]; congr 1; omega
      rw [Nat.log2_eq_log_two]
      have hl := (Nat.log_mono_right hprod).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
      omega
    omega
  have hlog_maxA : (maxA + 2).log2 + 2 ≤
      2 * (C_met.log2 + 16) + 2 * (d_met + 7) * Nat.clog 2 B_dc + 6 := by
    have h1 := dsLog2_le_poly (maxA + 2) hmaxA_le
    have h1200 : (1200 * (C_met + 1)).log2 + 1 ≤ C_met.log2 + 14 := by
      have hC : C_met + 1 ≤ 2 ^ (C_met.log2 + 2) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C_met
        rw [← Nat.log2_eq_log_two] at this
        have hpow : 2 ^ (C_met.log2 + 2) = 2 * 2 ^ (C_met.log2 + 1) := by ring
        omega
      have hprod : 1200 * (C_met + 1) ≤ 2 ^ (C_met.log2 + 13) := by
        calc 1200 * (C_met + 1) ≤ 2 ^ 11 * 2 ^ (C_met.log2 + 2) := Nat.mul_le_mul (by decide) hC
          _ = 2 ^ (C_met.log2 + 13) := by rw [← pow_add]; congr 1; omega
      rw [Nat.log2_eq_log_two]
      have hl := (Nat.log_mono_right hprod).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
      omega
    have hmul2 : 2 * (d_met + 7) * Nat.clog 2 B_dc = 2 * ((d_met + 7) * Nat.clog 2 B_dc) := by ring
    omega
  have hJR_lo : I_unif.R ≤ J.R := by unfold DegreeRoundData.R; dsimp only [J]; omega
  set J_dual : DegreeRoundData :=
    { core := I_unif
      ellNum := fun v => Nat.sqrt (4 * (6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen) *
        (6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen) * yV.getD v.val 0 /
        (I_dc.D_ell * q.1.1.2) + 1) + 1
      ellDen := 6 * (I_unif.d.n + 1) * d_sub.R * I_unif.deltaDen }
  have hJ_e : ∀ v : Fin I_unif.d.n, J.ellReal v = J_dual.ellReal v := fun v => by
    unfold DegreeRoundData.ellReal J J_dual; dsimp only [D_L]
    rw [hellV_spec.2 v.val v.isLt, hdR_s]; rfl
  have hJ_val : J.Valid Γ :=
    { core_valid := hDual.1.core_valid
      bidirected := hDual.1.bidirected
      pi_unif := hDual.1.pi_unif
      ellDen_pos := by dsimp only [J, D_L]; rw [← hdR_s]; exact hDual.1.ellDen_pos
      ell_lip := fun u v huv => by
        have hlip := hDual.1.ell_lip u v huv
        rw [hJ_e u, hJ_e v]
        exact hlip }
  refine ⟨hbuilt_toFlat, hJ_val, hJR_lo, hclog_JR, hlog_maxA, ?_⟩
  simp_rw [hJ_e]
  exact hDual.2

set_option maxHeartbeats 600000 in
/-- **Reusable Compiled Genuine `Õ((n + m) · k)` Degree-Sensitive Dual-Length Rounding Core
(`spectralDegreeSignCoreRegion`)**:
for any error exponent `b : ℕ`, produces a single compiled `VerifiedRegion` on
`RoundCoreFlat × List ℕ → Output` running in
`O((n + m + 1) · (k + 1) · (Nat.clog 2 I.R + 1)^d)` Word-RAM steps with failure probability
`≤ 1 / I.R ^ b`, ready for direct composition into `tUnifiedVertexCut_of_dualRound` or any
master multi-branch spectral separator! -/
theorem spectralDegreeSignCoreRegion (b : ℕ) :
    ∃ (baseRun : RoundCoreFlat × List ℕ → Output)
      (baseReg : VerifiedRegion baseRun)
      (C_tr d_tr C_cr d_cr : ℕ),
      ∀ (I : RoundCoreData) (hI : I.Valid),
        let tapeNeed := C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr
        (∀ xs : List ℕ, (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 0 ∨
          (baseRun (I.withUniformVertexCaps.toFlat, xs)).1 = 1) ∧
        (∀ xs : List ℕ,
          baseReg.plan.cost (I.withUniformVertexCaps.toFlat, xs) ≤
            C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr) ∧
        (∀ N : ℕ, tapeNeed ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ b ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := baseRun (I.withUniformVertexCaps.toFlat, bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ dsRoundAccepts I hI y) := by
  obtain ⟨certRun, certReg, C_tc, d_tc, C_cc, d_cc, C_met, d_met, hCert⟩ :=
    dualCertSolverRegion (b + 1)
  obtain ⟨degRun, degReg, C_td, C_cd, hDeg⟩ :=
    degreeRoundCoreRegion (b + 1)
  -- Constants for tape length and cost.
  let c_deg_fac := C_met.log2 + 16 + (d_met + 7) * 15 + 1
  let d_tr := max d_tc 1
  let C_tr := 2 * C_tc * 75 ^ d_tc + 2 * C_td * (5 * c_deg_fac) + 10
  let d_cr := max (max (d_cc + d_tr) 2) d_tr
  let C_cr :=
    20000 + 2 * d_tc + 500 * C_tr +
    2 * C_cc * (C_tr + 2) * 75 ^ d_cc +
    2 * C_cd * (5 * c_deg_fac) ^ 2 +
    2000 * (C_met.log2 + d_met + 20)
  refine ⟨dsCoreRunFn C_tc d_tc C_met d_met C_td certRun degRun,
    dsCoreRegionImpl C_tc d_tc C_met d_met C_td certRun certReg degRun degReg,
    C_tr, d_tr, C_cr, d_cr, ?_⟩
  intro I hI
  set I_unif := I.withUniformVertexCaps
  have hIu : I_unif.Valid := I.withUniformVertexCaps_valid hI
  have hR_I : 128 ≤ I.R := hI.R_ge_128
  have hR_Iu : 128 ≤ I_unif.R := hIu.R_ge_128
  have hR_le : I.R ≤ I_unif.R := (RoundCoreData.withUniformVertexCaps_R_bounds hI).1
  have hclog_Iu : Nat.clog 2 I_unif.R + 1 ≤ 5 * (Nat.clog 2 I.R + 1) :=
    RoundCoreData.withUniformVertexCaps_clog_le hI
  have hlogI_pos : 1 ≤ Nat.clog 2 I.R + 1 := by omega
  have hlogIu_pos : 1 ≤ Nat.clog 2 I_unif.R + 1 := by omega
  set u := uOfUnifRoundCore I_unif
  have hu : u.Valid := uOfUnifRoundCore_valid hIu
  have hu_eq : u = uOfRoundCore I := uOfUnifRoundCore_withUniformVertexCaps hI
  set d1 := u.toInvDegCutData
  set d2 := u.toDegTwoThirdsCutData
  have hd1 : d1.Valid := UnifiedVertexCutData.toInvDegCutData_valid hu
  have hd2 : d2.Valid := UnifiedVertexCutData.toDegTwoThirdsCutData_valid hu
  set I_dc1 := dsMakeDualCertData I_unif d1 rfl
  set I_dc2 := dsMakeDualCertData I_unif d2 rfl
  have hIdc1 : I_dc1.Valid := dsMakeDualCertData_valid I_unif hIu d1 hd1 rfl
  have hIdc2 : I_dc2.Valid := dsMakeDualCertData_valid I_unif hIu d2 hd2 rfl
  have hR_dc_eq : I_dc1.R = I_dc2.R := by
    have hdR_eq : d1.R = d2.R := by
      dsimp only [d1, d2]
      rw [UnifiedVertexCutData.toInvDegCutData_R_eq, UnifiedVertexCutData.toDegTwoThirdsCutData_R_eq]
    have hell_eq : I_dc1.ellMax = I_dc2.ellMax := rfl
    change 4 + d1.R + I_dc1.D_ell + I_dc1.ellMax + I_dc1.deltaNum + I_dc1.deltaDen =
      4 + d2.R + I_dc2.D_ell + I_dc2.ellMax + I_dc2.deltaNum + I_dc2.deltaDen
    rw [hdR_eq, hell_eq]; rfl
  have hd1_R : d1.R = 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.n * u.K) := rfl
  have hd2_R : d2.R = 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.n * u.K) := rfl
  have hRdc_bds := dsMakeDualCertData_R_bounds I_unif hIu d1 rfl hd1_R
  have hRdc_lo : I_unif.R ≤ I_dc1.R := hRdc_bds.1
  have hRdc_hi : I_dc1.R + 2 ≤ 6000 * I_unif.R ^ 9 := hRdc_bds.2.1
  have hclog_dc_Iu : Nat.clog 2 (I_dc1.R + 2) + 1 ≤ 15 * (Nat.clog 2 I_unif.R + 1) := hRdc_bds.2.2
  have hclog_dc : Nat.clog 2 (I_dc1.R + 2) + 1 ≤ 75 * (Nat.clog 2 I.R + 1) := by
    calc Nat.clog 2 (I_dc1.R + 2) + 1 ≤ 15 * (Nat.clog 2 I_unif.R + 1) := hclog_dc_Iu
      _ ≤ 15 * (5 * (Nat.clog 2 I.R + 1)) := Nat.mul_le_mul_left 15 hclog_Iu
      _ = 75 * (Nat.clog 2 I.R + 1) := by ring
  -- Exact evaluation of `dsPrepStage1Fn`, `dsPrep2BuildFn`, `dsPrep2SliceFn` on `(I_unif.toFlat, xs)`.
  set norm := roundComputeNorm I_unif.toFlat
  have hnorm_spec := roundComputeNorm_spec I_unif hIu
  have heMax_eq : norm.1.2.2.2.2.2.2.2 = I_unif.embedMax := roundComputeNorm_eMax_eq I_unif hIu
  have hpiT_eq : norm.1.1 = I_unif.d.piTotal := hnorm_spec.1
  set qNum := norm.1.2.2.2.1
  set qDen := norm.1.2.2.2.2.1
  set D_ell := qDen * qDen * (I_unif.embedDen * I_unif.embedDen)
  set capSq := (qNum * qNum + 1) * (4 * I_unif.k * I_unif.embedMax * I_unif.embedMax + 1) + 1
  have hEdgeEq := dsEdgeSqLoop_eq I_unif hIu qNum capSq (by omega)
  set ellEdge := (Countdown.run dsEdgeSqFlag dsEdgeSqStep (I_unif.d.m * I_unif.k)
    ((I_unif.d.m * I_unif.k, 0, 0, 0, I_unif.k, qNum * qNum, capSq),
     (List.ofFn fun e => (I_unif.d.tail e).val, List.ofFn fun e => (I_unif.d.head e).val,
      I_unif.embedPosFlat, I_unif.embedNegFlat, List.replicate I_unif.d.m 0))).2.2.2.2.2
  have hellEdge_eq : ellEdge = List.ofFn I_dc1.ellNum := by
    apply List.ext_getElem (by rw [List.length_ofFn]; exact hEdgeEq.2.2.2.2.1)
    intro i hi1 _
    have hi : i < I_unif.d.m := by rw [hEdgeEq.2.2.2.2.1] at hi1; exact hi1
    rw [List.getElem_ofFn]
    have hget := hEdgeEq.2.2.2.2.2 ⟨i, hi⟩
    rwa [List.getD_eq_getElem _ _ (by rw [hEdgeEq.2.2.2.2.1]; exact hi)] at hget
  have hellMax_eq : (List.range I_unif.d.m).foldl (dsMaxStep (I_unif.d.m, ellEdge)) 0 = I_dc1.ellMax := by
    apply le_antisymm
    · refine dsMaxList_le I_unif.d.m I_dc1.ellMax ellEdge fun i hi => ?_
      rw [hEdgeEq.2.2.2.2.2 ⟨i, hi⟩]
      exact I_dc1.ellNum_le_ellMax ⟨i, hi⟩
    · unfold DualCertData.ellMax
      refine Finset.sup_le fun e _ => ?_
      have h1 := dsMaxList_ge I_unif.d.m ellEdge e.val e.isLt
      rw [hEdgeEq.2.2.2.2.2 e] at h1
      exact h1
  have hPrep1_eq : ∀ xs : List ℕ,
      dsPrepStage1Fn (I_unif.toFlat, xs) =
        ((I_unif.d.piTotal, I_unif.embedMax, D_ell, I_dc1.ellMax, 0),
         (I_unif.toFlat, ellEdge, xs)) := by
    intro xs
    unfold dsPrepStage1Fn; dsimp only
    change ((norm.1.1, norm.1.2.2.2.2.2.2.2, D_ell, _, 0), _) = _
    rw [hpiT_eq, heMax_eq]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext hellMax_eq rfl))))
      (Prod.ext ?_ (Prod.ext rfl rfl))
    unfold RoundCoreData.toFlat
    refine Prod.ext rfl (Prod.ext hEdgeEq.1 (Prod.ext hEdgeEq.2.1 (Prod.ext rfl (Prod.ext rfl
      (Prod.ext rfl (Prod.ext hEdgeEq.2.2.1 hEdgeEq.2.2.2.1))))))
  have hUrec_eq : (if I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal) ≤ 3 then 3
      else I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal)) = u.K := by
    unfold u uOfUnifRoundCore UnifiedVertexCutData.K; dsimp only; split_ifs <;> omega
  have huf_eq : ((I_unif.d.n, I_unif.d.m,
      if I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal) ≤ 3 then 3
      else I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal), 1),
      (List.ofFn fun e => (I_unif.d.tail e).val, List.ofFn fun e => (I_unif.d.head e).val)) = u.toFlat := by
    unfold UnifiedVertexCutData.toFlat u uOfUnifRoundCore; dsimp only
    congr 1; congr 1; congr 1; congr 1; split_ifs <;> omega
  set md : DSBranchMeta := (D_ell, I_dc1.ellMax, I_unif.deltaNum * I_unif.R, I_unif.deltaDen * I_unif.R, d1.R)
  set lens := dsTapeLensFn C_tc d_tc C_met d_met C_td (I_unif.d.n, I_unif.d.m, I_unif.k, I_dc1.R)
  set L_c := lens.1
  set L_d := lens.2
  have hPrep_eq : ∀ xs : List ℕ,
      dsPrep2SliceFn C_tc d_tc C_met d_met C_td (dsPrep2BuildFn (dsPrepStage1Fn (I_unif.toFlat, xs))) =
        ((((md, (I_unif.toFlat, DirectedCutData.toFlat d1, ellEdge)),
           (dcSliceBits 0 L_c xs, dcSliceBits (L_c + L_c) L_d xs)),
          ((md, (I_unif.toFlat, DirectedCutData.toFlat d2, ellEdge)),
           (dcSliceBits L_c L_c xs, dcSliceBits (L_c + L_c + L_d) L_d xs))), u.toFlat) := by
    intro xs
    rw [hPrep1_eq xs]
    unfold dsPrep2SliceFn dsPrep2BuildFn dsPrep2MetaFn dsPrep2CapsOnlyFn dsPrep2CopyFn
    dsimp only [RoundCoreData.toFlat]
    have huf' : ((I_unif.d.n, I_unif.d.m,
        if I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal) ≤ 3 then 3
        else I_unif.d.U / (I_unif.d.n * I_unif.d.piTotal), 1),
        (List.ofFn fun e => (I_unif.d.tail e).val, List.ofFn fun e => (I_unif.d.head e).val)) = u.toFlat := huf_eq
    rw [huf', unifiedBuildInvDegKeepFn_eq u, unifiedBuildDegTwoThirdsKeepFn_eq u]
    dsimp only
    rw [hUrec_eq]
    have hR_unif_eq : 128 + 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.U) + 2 * I_unif.k +
        I_unif.embedDen + I_unif.kapNum + I_unif.kapDen + I_unif.deltaNum + I_unif.deltaDen +
        I_unif.embedMax = I_unif.R := rfl
    have hR_dc_eq' : 4 + 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.n * u.K) + D_ell +
        I_dc1.ellMax + I_unif.deltaNum * I_unif.R + I_unif.deltaDen * I_unif.R = I_dc1.R := rfl
    rw [hR_unif_eq, hR_dc_eq']
    rfl
  -- Bound `L_c`, `L_d`, and `2 * L_c + 2 * L_d ≤ tapeNeed`.
  have hLc_need : C_tc * (I_dc1.d.n + I_dc1.d.m + 1) * (Nat.clog 2 I_dc1.R + 1) ^ d_tc ≤ L_c := by
    unfold L_c lens dsTapeLensFn; dsimp only
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) d_tc)
  have hLc_le : L_c ≤ C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by
    unfold L_c lens dsTapeLensFn; dsimp only
    have h1 : (Nat.clog 2 (I_dc1.R + 2) + 1) ^ d_tc ≤
        (75 * (Nat.clog 2 I.R + 1)) ^ d_tc := Nat.pow_le_pow_left hclog_dc d_tc
    have h2 : (Nat.clog 2 I.R + 1) ^ d_tc ≤ (Nat.clog 2 I.R + 1) ^ d_tr :=
      Nat.pow_le_pow_right hlogI_pos (le_max_left _ _)
    calc C_tc * (I_unif.d.n + I_unif.d.m + 1) * (Nat.clog 2 (I_dc1.R + 2) + 1) ^ d_tc
        ≤ C_tc * (I.d.n + I.d.m + 1) * (75 ^ d_tc * (Nat.clog 2 I.R + 1) ^ d_tc) := by
          rw [← Nat.mul_pow]; exact Nat.mul_le_mul_left _ h1
      _ ≤ C_tc * (I.d.n + I.d.m + 1) * (75 ^ d_tc * (Nat.clog 2 I.R + 1) ^ d_tr) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by ring
  have hLd_le : L_d ≤ C_td * (5 * c_deg_fac) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by
    unfold L_d lens dsTapeLensFn; dsimp only
    have hcdeg : (C_met.log2 + 16) + (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 1 ≤
        5 * c_deg_fac * (Nat.clog 2 I.R + 1) := by
      have h1 : Nat.clog 2 (I_dc1.R + 2) ≤ 15 * (Nat.clog 2 I_unif.R + 1) := by omega
      have h2 : (C_met.log2 + 16) + (d_met + 7) * (15 * (Nat.clog 2 I_unif.R + 1)) + 1 ≤
          c_deg_fac * (Nat.clog 2 I_unif.R + 1) := by
        dsimp only [c_deg_fac]
        have hmul : (C_met.log2 + 16 + (d_met + 7) * 15 + 1) * (Nat.clog 2 I_unif.R + 1) =
            (C_met.log2 + 16 + 1) * (Nat.clog 2 I_unif.R + 1) +
            (d_met + 7) * (15 * (Nat.clog 2 I_unif.R + 1)) := by ring
        have hge : C_met.log2 + 16 + 1 ≤ (C_met.log2 + 16 + 1) * (Nat.clog 2 I_unif.R + 1) :=
          Nat.le_mul_of_pos_right _ hlogIu_pos
        omega
      calc (C_met.log2 + 16) + (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 1
          ≤ (C_met.log2 + 16) + (d_met + 7) * (15 * (Nat.clog 2 I_unif.R + 1)) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _) 1
        _ ≤ c_deg_fac * (Nat.clog 2 I_unif.R + 1) := h2
        _ ≤ c_deg_fac * (5 * (Nat.clog 2 I.R + 1)) := Nat.mul_le_mul_left _ hclog_Iu
        _ = 5 * c_deg_fac * (Nat.clog 2 I.R + 1) := by ring
    have hpow1 : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ d_tr := by
      calc Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.clog 2 I.R + 1) ^ d_tr := Nat.pow_le_pow_right hlogI_pos (le_max_right _ _)
    calc C_td * (I_unif.k + 1) * ((C_met.log2 + 16) + (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 1)
        ≤ C_td * (I.k + 1) * (5 * c_deg_fac * (Nat.clog 2 I.R + 1)) :=
          Nat.mul_le_mul_left _ hcdeg
      _ ≤ C_td * (I.k + 1) * (5 * c_deg_fac * (Nat.clog 2 I.R + 1) ^ d_tr) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow1)
      _ = C_td * (5 * c_deg_fac) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by ring
  have h2L_le_need : 2 * L_c + 2 * L_d ≤
      C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by
    have hk1 : 1 ≤ I.k + 1 := by omega
    have hnm1 : 1 ≤ I.d.n + I.d.m + 1 := by omega
    have h1 : 2 * L_c ≤ 2 * C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ d_tr := by
      calc 2 * L_c ≤ 2 * (C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_tr) :=
            Nat.mul_le_mul_left 2 hLc_le
        _ ≤ 2 * (C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (Nat.clog 2 I.R + 1) ^ d_tr) * (I.k + 1) :=
            Nat.le_mul_of_pos_right _ hk1
        _ = 2 * C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by ring
    have h2 : 2 * L_d ≤ 2 * C_td * (5 * c_deg_fac) * (I.d.n + I.d.m + 1) * (I.k + 1) *
        (Nat.clog 2 I.R + 1) ^ d_tr := by
      calc 2 * L_d ≤ 2 * (C_td * (5 * c_deg_fac) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr) :=
            Nat.mul_le_mul_left 2 hLd_le
        _ ≤ 2 * (C_td * (5 * c_deg_fac) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr) * (I.d.n + I.d.m + 1) :=
            Nat.le_mul_of_pos_right _ hnm1
        _ = 2 * C_td * (5 * c_deg_fac) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by ring
    have hdist : C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr =
        2 * C_tc * 75 ^ d_tc * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr +
        2 * C_td * (5 * c_deg_fac) * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr +
        10 * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr := by
      dsimp only [C_tr]; ring
    omega
  -- Invoke standalone single-branch specification `dsBranchSpec_aux`.
  have hBranchSpec :=
    dsBranchSpec_aux certRun C_met d_met
      (fun I hI xs => (hCert I hI).1 xs)
      (fun I hI xs => (hCert I hI).2.2.2.1 xs)
      I_unif hIu d1 rfl hRdc_lo ellEdge hEdgeEq.2.2.2.2.1 hEdgeEq.2.2.2.2.2
  -- Now prove all 3 conjuncts of `spectralDegreeSignCoreRegion`:
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Binary flag (always `= 1`!).
    intro xs
    right
    unfold dsCoreRunFn; dsimp only
    split_ifs with hbu
    · unfold dsRunBothPickFn dsPickBetterCutFn; rfl
    · unfold dsFallbackCutFn; rfl
  · -- (2) Exact `O((n + m + 1) · (k + 1) · (Nat.clog 2 I.R + 1)^d_cr)` Word-RAM cost bound.
    intro xs
    have hlogI_dcr : 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cr := Nat.one_le_pow _ _ hlogI_pos
    have hlogI_dtr : (Nat.clog 2 I.R + 1) ^ d_tr ≤ (Nat.clog 2 I.R + 1) ^ d_cr :=
      Nat.pow_le_pow_right hlogI_pos (le_max_right _ _)
    have hlogI_sq : (Nat.clog 2 I.R + 1) ^ 2 ≤ (Nat.clog 2 I.R + 1) ^ d_cr :=
      Nat.pow_le_pow_right hlogI_pos ((le_max_right _ _).trans (le_max_left _ _))
    have hlogI_1 : Nat.clog 2 I.R + 1 ≤ (Nat.clog 2 I.R + 1) ^ d_cr :=
      (by simp : Nat.clog 2 I.R + 1 = (Nat.clog 2 I.R + 1) ^ 1).le.trans
        (Nat.pow_le_pow_right hlogI_pos ((le_max_right d_tc 1).trans (le_max_right _ _)))
    set NMK := (I.d.n + I.d.m + 1) * (I.k + 1)
    have hNMK_pos : 1 ≤ NMK := Nat.mul_pos (by omega) (by omega)
    have hNMK_ge6 : 6 ≤ NMK := by
      have hn2 : 2 ≤ I.d.n := hI.d_valid.n_ge_two
      have hk1 : 1 ≤ I.k := hI.k_pos
      exact Nat.mul_le_mul (by omega : 3 ≤ I.d.n + I.d.m + 1) (by omega : 2 ≤ I.k + 1)
    have hn_le : I.d.n ≤ NMK := (by omega : I.d.n ≤ I.d.n + I.d.m + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hm_le : I.d.m ≤ NMK := (by omega : I.d.m ≤ I.d.n + I.d.m + 1).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hnk_le : I.d.n * I.k ≤ NMK := Nat.mul_le_mul (by omega) (by omega)
    have hmk_le : I.d.m * I.k ≤ NMK := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [dsCoreRegionImpl]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost]
    -- Bound `dsCoreCheckWrapReg.plan.cost (I_unif.toFlat, xs)`.
    have hchk_cost : dsCoreCheckWrapReg.plan.cost (I_unif.toFlat, xs) ≤
        200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
      have hbu_c := dsCoreCheckWrapReg_cost (I_unif.toFlat, xs)
      dsimp only [RoundCoreData.toFlat] at hbu_c
      have hn2_log : (I.d.n * I.d.n).log2 + 1 ≤ 4 * (Nat.clog 2 I.R + 1) := by
        have hnR : I.d.n ≤ I.R := by unfold RoundCoreData.R DirectedCutData.R; omega
        have h1 : I.d.n * I.d.n ≤ 1 * I.R ^ 2 := by
          calc I.d.n * I.d.n ≤ I.R * I.R := Nat.mul_le_mul hnR hnR
            _ = 1 * I.R ^ 2 := by ring
        have h2 := dsLog2_le_poly (I.d.n * I.d.n) h1
        have h0 : (1 : ℕ).log2 = 0 := rfl
        rw [h0] at h2; omega
      have hterm1 : 2 * ((I.d.n * I.d.n).log2 + 1) * (11 * I.d.m + 20) ≤
          160 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        have h11 : 11 * I.d.m + 20 ≤ 20 * NMK := by
          omega
        calc 2 * ((I.d.n * I.d.n).log2 + 1) * (11 * I.d.m + 20)
            ≤ 2 * (4 * (Nat.clog 2 I.R + 1)) * (20 * NMK) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn2_log) h11
          _ = 160 * NMK * (Nat.clog 2 I.R + 1) := by ring
          _ ≤ 160 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := Nat.mul_le_mul_left _ hlogI_1
      have hterm2 : 4 * I.d.n + 18 * I.d.m + 70 ≤ 40 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        have h0 : 4 * I.d.n + 18 * I.d.m + 70 ≤ 40 * NMK := by
          omega
        exact h0.trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
      have hdist : 200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
          160 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 40 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
      change dsCoreCheckWrapReg.plan.cost (I_unif.toFlat, xs) ≤
        2 * ((I.d.n * I.d.n).log2 + 1) * (11 * I.d.m + 20) + 4 * I.d.n + 18 * I.d.m + 70 at hbu_c
      omega
    split_ifs with hguard
    · -- True branch (`flag_bu = 1`): we have `Γ, hB, hU` from `dsCheckBidirUnif_iff`!
      have hbu_eq : (dsCheckBidirUnifFn ((I_unif.d.n, I_unif.d.m),
          (List.ofFn fun e => (I_unif.d.tail e).val,
           List.ofFn fun e => (I_unif.d.head e).val,
           List.ofFn I_unif.d.piNum))).1 = 1 := by
        unfold dsCoreGuard dsCoreCheckWrapFn at hguard
        dsimp only [RoundCoreData.toFlat] at hguard
        exact hguard
      obtain ⟨⟨Γ, hB⟩, hU⟩ := (dsCheckBidirUnif_iff I_unif.d hIu.d_valid).mp hbu_eq
      dsimp only [dsCoreTrueReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
      -- Bound `dsPrepCoreReg` cost (split into its 3 stages for zero heartbeat pressure!).
      have hprep_cost : (dsPrepCoreReg C_tc d_tc C_met d_met C_td).plan.cost (I_unif.toFlat, xs) ≤
          (3000 + 2 * d_tc + 20 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        have hsplit : (dsPrepCoreReg C_tc d_tc C_met d_met C_td).plan.cost (I_unif.toFlat, xs) =
            dsPrepStage1Reg.plan.cost (I_unif.toFlat, xs) +
            dsPrep2BuildReg.plan.cost (dsPrepStage1Fn (I_unif.toFlat, xs)) +
            (dsPrep2SliceReg C_tc d_tc C_met d_met C_td).plan.cost
              (dsPrep2BuildFn (dsPrepStage1Fn (I_unif.toFlat, xs))) := by
          dsimp only [dsPrepCoreReg]
          simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
        have hst1_cost : dsPrepStage1Reg.plan.cost (I_unif.toFlat, xs) ≤
            1150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
          dsimp only [dsPrepStage1Reg]
          simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
            VerifiedRegion.action_cost, zerosRegion_cost]
          have hnorm_c := roundComputeNormKeepRegion_cost I_unif.toFlat
          dsimp only [RoundCoreData.toFlat] at hnorm_c
          have hpoly := roundComputeNorm_poly I_unif hIu
          have hlog_nD : (1024 * (roundComputeNorm I_unif.toFlat).1.2.2.1 + 1).log2 ≤
              20 * (Nat.clog 2 I_unif.R + 1) := by
            have h1 : 1024 * (roundComputeNorm I_unif.toFlat).1.2.2.1 + 1 ≤ 1025 * I_unif.R ^ 5 := by
              have := hpoly.2.1; have : 1 ≤ I_unif.R ^ 5 := Nat.one_le_pow _ _ (by omega); omega
            have h2 := dsLog2_le_poly (1024 * (roundComputeNorm I_unif.toFlat).1.2.2.1 + 1) h1
            have h3 : (1025 : ℕ).log2 = 10 := by decide
            rw [h3] at h2; omega
          have hlog_nN : (1024 * (roundComputeNorm I_unif.toFlat).1.2.1 + 1).log2 ≤
              20 * (Nat.clog 2 I_unif.R + 1) := by
            have h1 : 1024 * (roundComputeNorm I_unif.toFlat).1.2.1 + 1 ≤ 1025 * I_unif.R ^ 6 := by
              have := hpoly.2.2.1; have : 1 ≤ I_unif.R ^ 6 := Nat.one_le_pow _ _ (by omega); omega
            have h2 := dsLog2_le_poly (1024 * (roundComputeNorm I_unif.toFlat).1.2.1 + 1) h1
            have h3 : (1025 : ℕ).log2 = 10 := by decide
            rw [h3] at h2; omega
          have hnorm_bd : roundComputeNormKeepRegion.plan.cost I_unif.toFlat ≤
              1100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have h0 : 20 * I.d.n + 10 * (I.d.n * I.k) + 90 ≤ 100 * NMK := by omega
            have hlog_sum : 5 * (1024 * (roundComputeNorm I_unif.toFlat).1.2.2.1 + 1).log2 +
                5 * (1024 * (roundComputeNorm I_unif.toFlat).1.2.1 + 1).log2 ≤
                1000 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
              calc 5 * (1024 * (roundComputeNorm I_unif.toFlat).1.2.2.1 + 1).log2 +
                      5 * (1024 * (roundComputeNorm I_unif.toFlat).1.2.1 + 1).log2
                  ≤ 5 * (20 * (Nat.clog 2 I_unif.R + 1)) + 5 * (20 * (Nat.clog 2 I_unif.R + 1)) := by omega
                _ = 200 * (Nat.clog 2 I_unif.R + 1) := by ring
                _ ≤ 200 * (5 * (Nat.clog 2 I.R + 1)) := by omega
                _ = 1000 * (Nat.clog 2 I.R + 1) := by ring
                _ ≤ 1000 * (NMK * (Nat.clog 2 I.R + 1) ^ d_cr) :=
                    Nat.mul_le_mul_left 1000 (hlogI_1.trans (Nat.le_mul_of_pos_left _ hNMK_pos))
                _ = 1000 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
            have h0' : 100 * NMK ≤ 100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
              Nat.le_mul_of_pos_right _ hlogI_dcr
            have hdist : 1100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
                100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 1000 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
            change roundComputeNormKeepRegion.plan.cost I_unif.toFlat ≤
              20 * I.d.n + 10 * (I.d.n * I.k) +
                5 * (1024 * (roundComputeNorm I_unif.toFlat).1.2.2.1 + 1).log2 +
                5 * (1024 * (roundComputeNorm I_unif.toFlat).1.2.1 + 1).log2 + 90 at hnorm_c
            omega
          have hedge_c := dsEdgeSqLoopReg_cost
            ((I_unif.d.m * I_unif.k, 0, 0, 0, I_unif.k, qNum * qNum, capSq),
             (I_unif.toFlat.2.1, I_unif.toFlat.2.2.1, I_unif.toFlat.2.2.2.2.2.2.1,
              I_unif.toFlat.2.2.2.2.2.2.2, List.replicate I_unif.d.m 0))
          have hmax_c : dsMaxListReg.plan.cost ((I_unif.d.m, ellEdge), 0) = 4 * I.d.m + 3 := rfl
          have hpi_eMax : (roundComputeNorm I_unif.toFlat).1.2.2.2.2.2.2.2 = I_unif.embedMax := heMax_eq
          have hst1_eq : (Countdown.output dsEdgeSqRem dsEdgeSqFlag dsEdgeSqStep
              ((I_unif.d.m * I_unif.k, 0, 0, 0, I_unif.k, qNum * qNum, capSq),
               (I_unif.toFlat.2.1, I_unif.toFlat.2.2.1, I_unif.toFlat.2.2.2.2.2.2.1,
                I_unif.toFlat.2.2.2.2.2.2.2, List.replicate I_unif.d.m 0))).2.2.2.2.2 = ellEdge := rfl
          have hrem : (6 * I.d.m + 5) + (3 * (I.d.m * I.k) + 5) + (4 * I.d.m + 3) + 10 ≤
              50 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
            (by omega : _ ≤ 50 * NMK).trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
          have hdist : 1150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
              1100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 50 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
          rw [hpi_eMax]
          change roundComputeNormKeepRegion.plan.cost I_unif.toFlat + 1 + (6 * I.d.m + 5) + 1 +
            dsEdgeSqLoopReg.plan.cost
              ((I_unif.d.m * I_unif.k, 0, 0, 0, I_unif.k, qNum * qNum, capSq),
               (I_unif.toFlat.2.1, I_unif.toFlat.2.2.1, I_unif.toFlat.2.2.2.2.2.2.1,
                I_unif.toFlat.2.2.2.2.2.2.2, List.replicate I_unif.d.m 0)) + 1 +
            dsMaxListReg.plan.cost ((I_unif.d.m, ellEdge), 0) + 1 ≤ _
          rw [hmax_c]
          change dsEdgeSqLoopReg.plan.cost
              ((I_unif.d.m * I_unif.k, 0, 0, 0, I_unif.k, qNum * qNum, capSq),
               (I_unif.toFlat.2.1, I_unif.toFlat.2.2.1, I_unif.toFlat.2.2.2.2.2.2.1,
                I_unif.toFlat.2.2.2.2.2.2.2, List.replicate I_unif.d.m 0)) ≤
            3 * (I.d.m * I.k) + 5 at hedge_c
          omega
        have hst2b_cost : dsPrep2BuildReg.plan.cost (dsPrepStage1Fn (I_unif.toFlat, xs)) ≤
            400 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
          rw [hPrep1_eq xs]
          dsimp only [dsPrep2BuildReg, dsPrep2CopyReg, dsPrep2CapsOnlyReg, dsPrep2MetaReg]
          simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
            VerifiedRegion.action_cost, copyNatListRegion_cost]
          dsimp only [dsPrep2CopyFn, dsPrep2CapsOnlyFn, RoundCoreData.toFlat]
          rw [huf_eq, unifiedBuildInvDegKeepFn_eq u]
          dsimp only
          have hcp_rf := dsCopyRoundFlatReg_cost I_unif.toFlat
          have hrf_lens : I_unif.toFlat.2.1.length = I.d.m ∧ I_unif.toFlat.2.2.1.length = I.d.m ∧
              I_unif.toFlat.2.2.2.1.length = I.d.n ∧ I_unif.toFlat.2.2.2.2.1.length = I.d.n ∧
              I_unif.toFlat.2.2.2.2.2.1.length = I.d.m ∧
              I_unif.toFlat.2.2.2.2.2.2.1.length = I.d.n * I.k ∧
              I_unif.toFlat.2.2.2.2.2.2.2.length = I.d.n * I.k := by
            refine ⟨by simp [RoundCoreData.toFlat]; rfl, by simp [RoundCoreData.toFlat]; rfl,
              by simp [RoundCoreData.toFlat]; rfl, by simp [RoundCoreData.toFlat]; rfl,
              by simp [RoundCoreData.toFlat]; rfl,
              by simp [RoundCoreData.toFlat, RoundCoreData.embedPosFlat]; rfl,
              by simp [RoundCoreData.toFlat, RoundCoreData.embedNegFlat]; rfl⟩
          have hcp_bd : dsCopyRoundFlatReg.plan.cost I_unif.toFlat ≤ 100 * NMK := by
            rw [hrf_lens.1, hrf_lens.2.1, hrf_lens.2.2.1, hrf_lens.2.2.2.1, hrf_lens.2.2.2.2.1,
              hrf_lens.2.2.2.2.2.1, hrf_lens.2.2.2.2.2.2] at hcp_rf
            omega
          have hb1_c := unifiedBuildInvDegKeepReg_cost u.toFlat
          have hb2_c := unifiedBuildDegTwoThirdsKeepReg_cost u.toFlat
          have hclog_n : Nat.clog 2 (I.d.n + 1) + 1 ≤ 2 * (Nat.clog 2 I.R + 1) := by
            have hnR : I.d.n + 1 ≤ I.R := by unfold RoundCoreData.R DirectedCutData.R; omega
            have := Nat.clog_mono_right 2 hnR; omega
          have hlog_n : (I.d.n + 1).log2 ≤ 2 * (Nat.clog 2 I.R + 1) := by
            have h1 : I.d.n + 1 ≤ 1 * I.R ^ 1 := by unfold RoundCoreData.R DirectedCutData.R; simp; omega
            have h2 := dsLog2_le_poly (I.d.n + 1) h1
            have h0 : (1 : ℕ).log2 = 0 := rfl; rw [h0] at h2; omega
          have hb2_bd : unifiedBuildDegTwoThirdsKeepReg.plan.cost u.toFlat ≤
              100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have hnc : 3 * (I.d.n * (Nat.clog 2 (I.d.n + 1) + 1)) ≤ 6 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
              calc 3 * (I.d.n * (Nat.clog 2 (I.d.n + 1) + 1))
                  ≤ 3 * (NMK * (2 * (Nat.clog 2 I.R + 1))) :=
                    Nat.mul_le_mul_left 3 (Nat.mul_le_mul hn_le hclog_n)
                _ = 6 * NMK * (Nat.clog 2 I.R + 1) := by ring
                _ ≤ 6 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := Nat.mul_le_mul_left _ hlogI_1
            have hrest : 9 * I.d.n + 12 * I.d.m + 2 * (I.d.n + 1).log2 + 55 ≤
                94 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
              have h0 : 9 * I.d.n + 12 * I.d.m + 55 ≤ 90 * NMK := by omega
              have h1 : 90 * NMK ≤ 90 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
                Nat.le_mul_of_pos_right _ hlogI_dcr
              have h2 : 2 * (I.d.n + 1).log2 ≤ 4 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
                calc 2 * (I.d.n + 1).log2 ≤ 2 * (2 * (Nat.clog 2 I.R + 1)) := Nat.mul_le_mul_left 2 hlog_n
                  _ = 4 * (Nat.clog 2 I.R + 1) := by ring
                  _ ≤ 4 * (NMK * (Nat.clog 2 I.R + 1) ^ d_cr) :=
                      Nat.mul_le_mul_left 4 (hlogI_1.trans (Nat.le_mul_of_pos_left _ hNMK_pos))
                  _ = 4 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
              have hd94 : 94 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
                  90 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 4 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
              omega
            have hd100 : 100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
                6 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 94 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
            change unifiedBuildDegTwoThirdsKeepReg.plan.cost u.toFlat ≤
              3 * (I.d.n * (Nat.clog 2 (I.d.n + 1) + 1)) + 9 * I.d.n + 12 * I.d.m +
                2 * (I.d.n + 1).log2 + 55 at hb2_c
            omega
          have hrem_lin : dsCopyRoundFlatReg.plan.cost I_unif.toFlat +
              (7 * I.d.m + 4) + (7 * I.d.m + 4) +
              unifiedBuildInvDegKeepReg.plan.cost u.toFlat + (7 * ellEdge.length + 4) + 20 ≤
              300 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have hell_len : ellEdge.length = I.d.m := hEdgeEq.2.2.2.2.1
            change unifiedBuildInvDegKeepReg.plan.cost u.toFlat ≤ 9 * I.d.n + 12 * I.d.m + 40 at hb1_c
            exact (by omega : _ ≤ 300 * NMK).trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
          have hd400 : 400 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
              300 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 100 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
          have htm_len : (List.ofFn fun e : Fin I_unif.d.m => (I_unif.d.tail e).val).length = I.d.m := by
            simp; rfl
          have hhm_len : (List.ofFn fun e : Fin I_unif.d.m => (I_unif.d.head e).val).length = I.d.m := by
            simp; rfl
          rw [htm_len, hhm_len]
          change 1 + dsCopyRoundFlatReg.plan.cost I_unif.toFlat + 1 + (7 * I.d.m + 4) + 1 +
            (7 * I.d.m + 4) + 1 +
            (unifiedBuildInvDegKeepReg.plan.cost u.toFlat + 1 +
             unifiedBuildDegTwoThirdsKeepReg.plan.cost u.toFlat + 1) +
            (7 * ellEdge.length + 4 + 1) ≤ _
          omega
        have hst2s_cost : (dsPrep2SliceReg C_tc d_tc C_met d_met C_td).plan.cost
            (dsPrep2BuildFn (dsPrepStage1Fn (I_unif.toFlat, xs))) ≤
            (250 + 2 * d_tc + 6 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
          rw [hPrep1_eq xs]
          dsimp only [dsPrep2BuildFn, dsPrep2CopyFn, dsPrep2CapsOnlyFn, dsPrep2MetaFn,
            RoundCoreData.toFlat]
          rw [huf_eq, unifiedBuildInvDegKeepFn_eq u]
          dsimp only
          rw [unifiedBuildDegTwoThirdsKeepFn_eq u]
          dsimp only
          rw [hUrec_eq]
          have hR_unif_eq : 128 + 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.U) + 2 * I_unif.k +
              I_unif.embedDen + I_unif.kapNum + I_unif.kapDen + I_unif.deltaNum + I_unif.deltaDen +
              I_unif.embedMax = I_unif.R := rfl
          have hR_dc_eq' : 4 + 2 * (2 + I_unif.d.n + I_unif.d.m + I_unif.d.n * u.K) + D_ell +
              I_dc1.ellMax + I_unif.deltaNum * I_unif.R + I_unif.deltaDen * I_unif.R = I_dc1.R := rfl
          rw [hR_unif_eq, hR_dc_eq']
          dsimp only [dsPrep2SliceReg]
          simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
            VerifiedRegion.action_cost]
          have htl_c := dsTapeLensReg_cost C_tc d_tc C_met d_met C_td (I.d.n, I.d.m, I.k, I_dc1.R)
          dsimp only at htl_c
          have hlog_dc : (I_dc1.R + 2).log2 ≤ 75 * (Nat.clog 2 I.R + 1) := by
            have h1 : (I_dc1.R + 2).log2 ≤ Nat.clog 2 (I_dc1.R + 2) := by
              rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 _
            omega
          have hsl_c := dsPrepSlice4Reg_cost ((L_c, L_d), xs)
          dsimp only at hsl_c
          have hsl_bd : dsPrepSlice4Reg.plan.cost ((L_c, L_d), xs) ≤
              (6 * C_tr + 30) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have h1 : 6 * L_c + 6 * L_d ≤ 6 * (2 * L_c + 2 * L_d) := by omega
            have h2L' : 2 * L_c + 2 * L_d ≤ C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_tr := by
              simpa [NMK, mul_assoc] using h2L_le_need
            have h2 : 6 * (2 * L_c + 2 * L_d) ≤ 6 * C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
              calc 6 * (2 * L_c + 2 * L_d)
                  ≤ 6 * (C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_tr) := Nat.mul_le_mul_left 6 h2L'
                _ ≤ 6 * (C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr) :=
                    Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _ hlogI_dtr)
                _ = 6 * C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
            have h30 : 30 ≤ 30 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
              (Nat.le_mul_of_pos_right 30 hNMK_pos).trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
            have hdist : (6 * C_tr + 30) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
                6 * C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 30 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
              ring
            omega
          have htl_bd : (dsTapeLensReg C_tc d_tc C_met d_met C_td).plan.cost (I.d.n, I.d.m, I.k, I_dc1.R) ≤
              (200 + 2 * d_tc) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have h1 : 2 * (I_dc1.R + 2).log2 + 2 * d_tc + 30 ≤
                (200 + 2 * d_tc) * (Nat.clog 2 I.R + 1) ^ d_cr := by
              have ha : 2 * (I_dc1.R + 2).log2 ≤ 150 * (Nat.clog 2 I.R + 1) ^ d_cr := by
                calc 2 * (I_dc1.R + 2).log2 ≤ 2 * (75 * (Nat.clog 2 I.R + 1)) := Nat.mul_le_mul_left 2 hlog_dc
                  _ = 150 * (Nat.clog 2 I.R + 1) := by ring
                  _ ≤ 150 * (Nat.clog 2 I.R + 1) ^ d_cr := Nat.mul_le_mul_left 150 hlogI_1
              have hb : 2 * d_tc + 30 ≤ (50 + 2 * d_tc) * (Nat.clog 2 I.R + 1) ^ d_cr :=
                (by omega : 2 * d_tc + 30 ≤ 50 + 2 * d_tc).trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
              have hdist : (200 + 2 * d_tc) * (Nat.clog 2 I.R + 1) ^ d_cr =
                  150 * (Nat.clog 2 I.R + 1) ^ d_cr + (50 + 2 * d_tc) * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
              omega
            exact (htl_c.trans h1).trans (by
              calc (200 + 2 * d_tc) * (Nat.clog 2 I.R + 1) ^ d_cr
                  ≤ (200 + 2 * d_tc) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
                    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hNMK_pos))
          have h20 : 20 ≤ 20 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
            (Nat.le_mul_of_pos_right 20 hNMK_pos).trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
          have hdist : (250 + 2 * d_tc + 6 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
              (200 + 2 * d_tc) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              (6 * C_tr + 30) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              20 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
          change (dsTapeLensReg C_tc d_tc C_met d_met C_td).plan.cost (I.d.n, I.d.m, I.k, I_dc1.R) +
            1 + dsPrepSlice4Reg.plan.cost ((L_c, L_d), xs) + 1 ≤ _
          omega
        have hdist : (3000 + 2 * d_tc + 20 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
            1150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
            400 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
            (250 + 2 * d_tc + 6 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
            (1200 + 14 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
        omega
      -- Helper bounding the cost of a single branch (`d1` or `d2`).
      have hOneBranchCost :
          ∀ (d_sub : DirectedCutData) (hd_sub : d_sub.Valid)
            (hn_s : d_sub.n = I_unif.d.n) (hm_s : d_sub.m = I_unif.d.m)
            (ht_s : ∀ e : Fin d_sub.m, (d_sub.tail e).val = (I_unif.d.tail (Fin.cast hm_s e)).val)
            (hh_s : ∀ e : Fin d_sub.m, (d_sub.head e).val = (I_unif.d.head (Fin.cast hm_s e)).val)
            (hcE_s : ∀ e : Fin d_sub.m, d_sub.cENum e = 0)
            (hcV_pos : ∀ v : Fin d_sub.n, 1 ≤ d_sub.cVNum v)
            (hcV_le2 : ∀ v : Fin d_sub.n, (d_sub.cVNum v : ℝ) / (d_sub.U : ℝ) ≤ 2)
            (hdR_s : d_sub.R = d1.R) (xs_c xs_d : List ℕ),
            xs_c.length = L_c →
            (dsOneBranchReg certRun certReg degRun degReg).plan.cost
              ((md, (I_unif.toFlat, (DirectedCutData.toFlat d_sub), ellEdge)), (xs_c, xs_d)) ≤
            (C_cc * (C_tr + 2) * 75 ^ d_cc + C_cd * (5 * c_deg_fac) ^ 2 +
              1000 * (C_met.log2 + d_met + 20) + 200) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        intro d_sub hd_sub hn_s hm_s ht_s hh_s hcE_s hcV_pos hcV_le2 hdR_s xs_c xs_d hxsc_len
        let I_dc := dsMakeDualCertData I_unif d_sub hm_s
        let hIdc := dsMakeDualCertData_valid I_unif hIu d_sub hd_sub hm_s
        have hIdc_R : I_dc.R = I_dc1.R :=
          dsMakeDualCertData_R_eq I_unif d_sub d1 hm_s rfl hdR_s
        have hdcFlat_eq :
            ((((DirectedCutData.toFlat d_sub).1.1, (DirectedCutData.toFlat d_sub).1.2.1, (DirectedCutData.toFlat d_sub).1.2.2.1, md.1, md.2.2.1, md.2.2.2.1),
              ((DirectedCutData.toFlat d_sub).2.1, (DirectedCutData.toFlat d_sub).2.2.1, (DirectedCutData.toFlat d_sub).2.2.2.2.2, (DirectedCutData.toFlat d_sub).2.2.2.1, ellEdge)) :
              DualCertFlat) = I_dc.toFlat := by
          unfold DualCertData.toFlat DirectedCutData.toFlat I_dc dsMakeDualCertData
          dsimp only [md, D_ell, qDen, norm]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))))
          apply List.ext_getElem (by rw [List.length_ofFn]; exact hEdgeEq.2.2.2.2.1.trans hm_s.symm)
          intro i hi1 _; have hi : i < d_sub.m := by rw [hEdgeEq.2.2.2.2.1, ← hm_s] at hi1; exact hi1
          rw [List.getElem_ofFn]
          have hget := hEdgeEq.2.2.2.2.2 ⟨i, by omega⟩
          rwa [List.getD_eq_getElem _ _ (by rw [hEdgeEq.2.2.2.2.1]; omega)] at hget
        have hcb := dsOneBranchReg_cost certRun certReg degRun degReg
          ((md, (I_unif.toFlat, (DirectedCutData.toFlat d_sub), ellEdge)), (xs_c, xs_d))
        dsimp only at hcb
        rw [hdcFlat_eq] at hcb
        have hcert_c := (hCert I_dc hIdc).2.2.1 xs_c
        have hcert_bd : certReg.plan.cost (I_dc.toFlat, xs_c) ≤
            C_cc * (C_tr + 2) * 75 ^ d_cc * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
          have hclog_c : Nat.clog 2 I_dc.R + 1 ≤ 75 * (Nat.clog 2 I.R + 1) := by
            rw [hIdc_R]
            exact (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans hclog_dc
          have harg : I_dc.d.n + I_dc.d.m + xs_c.length + 1 ≤
              (C_tr + 2) * NMK * (Nat.clog 2 I.R + 1) ^ d_tr := by
            have hnm : I_dc.d.n + I_dc.d.m + 1 ≤ NMK := by
              change d_sub.n + d_sub.m + 1 ≤ NMK; rw [hn_s, hm_s]
              exact Nat.le_mul_of_pos_right _ (by omega)
            have hnm' : I_dc.d.n + I_dc.d.m + 1 ≤ NMK * (Nat.clog 2 I.R + 1) ^ d_tr :=
              hnm.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hlogI_pos))
            have h2L' : 2 * L_c + 2 * L_d ≤ C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_tr := by
              simpa [NMK, mul_assoc] using h2L_le_need
            have hlc' : xs_c.length ≤ C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_tr := by
              rw [hxsc_len]; exact (by omega : L_c ≤ 2 * L_c + 2 * L_d).trans h2L'
            have hdist : (C_tr + 2) * NMK * (Nat.clog 2 I.R + 1) ^ d_tr =
                C_tr * NMK * (Nat.clog 2 I.R + 1) ^ d_tr + 2 * (NMK * (Nat.clog 2 I.R + 1) ^ d_tr) := by ring
            omega
          have hpow_le : (Nat.clog 2 I.R + 1) ^ d_tr * (Nat.clog 2 I.R + 1) ^ d_cc ≤
              (Nat.clog 2 I.R + 1) ^ d_cr := by
            rw [← pow_add]
            refine Nat.pow_le_pow_right hlogI_pos ?_
            have : d_tr + d_cc ≤ d_cr := by
              dsimp only [d_cr, d_tr]
              omega
            exact this
          have hpow_c : (Nat.clog 2 I_dc.R + 1) ^ d_cc ≤ 75 ^ d_cc * (Nat.clog 2 I.R + 1) ^ d_cc := by
            rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclog_c d_cc
          calc certReg.plan.cost (I_dc.toFlat, xs_c)
              ≤ C_cc * (I_dc.d.n + I_dc.d.m + xs_c.length + 1) * (Nat.clog 2 I_dc.R + 1) ^ d_cc := hcert_c
            _ ≤ C_cc * ((C_tr + 2) * NMK * (Nat.clog 2 I.R + 1) ^ d_tr) *
                  (75 ^ d_cc * (Nat.clog 2 I.R + 1) ^ d_cc) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ harg) hpow_c
            _ = C_cc * (C_tr + 2) * 75 ^ d_cc * NMK *
                  ((Nat.clog 2 I.R + 1) ^ d_tr * (Nat.clog 2 I.R + 1) ^ d_cc) := by ring
            _ ≤ C_cc * (C_tr + 2) * 75 ^ d_cc * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
                Nat.mul_le_mul_left _ hpow_le
        have hlen_c : 7 * ((DirectedCutData.toFlat d_sub).2.1.length + (DirectedCutData.toFlat d_sub).2.2.1.length + ellEdge.length) + 30 ≤
            50 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
          have hl1 : (DirectedCutData.toFlat d_sub).2.1.length = I.d.m := by
            simp [DirectedCutData.toFlat, hm_s]; rfl
          have hl2 : (DirectedCutData.toFlat d_sub).2.2.1.length = I.d.m := by
            simp [DirectedCutData.toFlat, hm_s]; rfl
          have hl3 : ellEdge.length = I.d.m := hEdgeEq.2.2.2.2.1
          rw [hl1, hl2, hl3]
          have h0 : 7 * (I.d.m + I.d.m + I.d.m) + 30 ≤ 50 * NMK := by
            omega
          exact h0.trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
        split_ifs at hcb with hbg
        · set q_b := dsBranchCertFn certRun
            ((md, (I_unif.toFlat, (DirectedCutData.toFlat d_sub), ellEdge)), (xs_c, xs_d))
          set D_L_b := 6 * (I_unif.d.n + 1) * d1.R * I_unif.deltaDen
          set J_b : DegreeRoundData :=
            { core := I_unif
              ellNum := fun v => (dsBranchBuildEllFn q_b).1.2.2.getD v.val 0
              ellDen := D_L_b }
          have hSp := (hBranchSpec d_sub hd_sub hn_s hm_s ht_s hh_s hcE_s hcV_pos hcV_le2 hdR_s
            hB hU xs_c xs_d).2 hbg
          obtain ⟨hJ_flat, hJ_val, _, hJ_clog, hA_log, _⟩ := hSp
          have hdeg_c : degReg.plan.cost ((dsBranchBuildEllFn q_b).1, xs_d) ≤
              C_cd * NMK * (Nat.clog 2 J_b.R + 1) ^ 2 := by
            have h0 := (hDeg J_b hJ_val).2.1 xs_d
            rw [← hJ_flat] at h0
            change degReg.plan.cost ((dsBranchBuildEllFn q_b).1, xs_d) ≤
              C_cd * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 J_b.R + 1) ^ 2 at h0
            simpa [NMK, mul_assoc] using h0
          have hclog_J_bd : Nat.clog 2 J_b.R + 1 ≤ 5 * c_deg_fac * (Nat.clog 2 I.R + 1) := by
            have h1 : Nat.clog 2 (I_dc1.R + 2) ≤ 15 * (Nat.clog 2 I_unif.R + 1) := by omega
            have h2 : (C_met.log2 + 16) + (d_met + 7) * (15 * (Nat.clog 2 I_unif.R + 1)) + 1 ≤
                c_deg_fac * (Nat.clog 2 I_unif.R + 1) := by
              dsimp only [c_deg_fac]
              have hmul : (C_met.log2 + 16 + (d_met + 7) * 15 + 1) * (Nat.clog 2 I_unif.R + 1) =
                  (C_met.log2 + 16 + 1) * (Nat.clog 2 I_unif.R + 1) +
                  (d_met + 7) * (15 * (Nat.clog 2 I_unif.R + 1)) := by ring
              have hge : C_met.log2 + 16 + 1 ≤ (C_met.log2 + 16 + 1) * (Nat.clog 2 I_unif.R + 1) :=
                Nat.le_mul_of_pos_right _ hlogIu_pos
              omega
            exact hJ_clog.trans (by
              calc (C_met.log2 + 16) + (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 1
                  ≤ (C_met.log2 + 16) + (d_met + 7) * (15 * (Nat.clog 2 I_unif.R + 1)) + 1 :=
                    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _) 1
                _ ≤ c_deg_fac * (Nat.clog 2 I_unif.R + 1) := h2
                _ ≤ c_deg_fac * (5 * (Nat.clog 2 I.R + 1)) := Nat.mul_le_mul_left _ hclog_Iu
                _ = 5 * c_deg_fac * (Nat.clog 2 I.R + 1) := by ring)
          have hdeg_bd : degReg.plan.cost ((dsBranchBuildEllFn q_b).1, xs_d) ≤
              C_cd * (5 * c_deg_fac) ^ 2 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            calc degReg.plan.cost ((dsBranchBuildEllFn q_b).1, xs_d)
                ≤ C_cd * NMK * (Nat.clog 2 J_b.R + 1) ^ 2 := hdeg_c
              _ ≤ C_cd * NMK * (5 * c_deg_fac * (Nat.clog 2 I.R + 1)) ^ 2 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hclog_J_bd 2)
              _ = C_cd * (5 * c_deg_fac) ^ 2 * NMK * (Nat.clog 2 I.R + 1) ^ 2 := by ring
              _ ≤ C_cd * (5 * c_deg_fac) ^ 2 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
                  Nat.mul_le_mul_left _ hlogI_sq
          set yV_b := (dsBranchYVStageFn q_b).1.1
          set maxA_b := 4 * D_L_b * D_L_b * ((List.range I_unif.d.n).foldl (dsMaxStep (I_unif.d.n, yV_b)) 0) /
              (D_ell * q_b.1.1.2) + 1
          set steps_b := (maxA_b + 2).log2 + 2
          have hA_I : steps_b ≤ 160 * (C_met.log2 + d_met + 20) * (Nat.clog 2 I.R + 1) := by
            have h1 : 2 * (C_met.log2 + 16) + 2 * (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 6 ≤
                2 * (C_met.log2 + 19) + 2 * (d_met + 7) * (75 * (Nat.clog 2 I.R + 1)) := by
              have hc75 : Nat.clog 2 (I_dc1.R + 2) ≤ 75 * (Nat.clog 2 I.R + 1) := by omega
              have hmul := Nat.mul_le_mul_left (2 * (d_met + 7)) hc75
              omega
            have h2 : 2 * (C_met.log2 + 19) ≤ 2 * (C_met.log2 + 19) * (Nat.clog 2 I.R + 1) :=
              Nat.le_mul_of_pos_right _ hlogI_pos
            have h3 : 2 * (C_met.log2 + 19) * (Nat.clog 2 I.R + 1) +
                2 * (d_met + 7) * (75 * (Nat.clog 2 I.R + 1)) =
                (2 * (C_met.log2 + 19) + 150 * (d_met + 7)) * (Nat.clog 2 I.R + 1) := by ring
            have h4 : (2 * (C_met.log2 + 19) + 150 * (d_met + 7)) * (Nat.clog 2 I.R + 1) ≤
                160 * (C_met.log2 + d_met + 20) * (Nat.clog 2 I.R + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have hA_log' : steps_b ≤ 2 * (C_met.log2 + 16) + 2 * (d_met + 7) * Nat.clog 2 (I_dc1.R + 2) + 6 :=
              hA_log
            omega
          have hsteps_bd : 3 * (I.d.n * steps_b) + 2 * (maxA_b + 2).log2 ≤
              1000 * (C_met.log2 + d_met + 20) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have hst1 : 3 * (I.d.n * steps_b) + 2 * (maxA_b + 2).log2 ≤ 5 * NMK * steps_b := by
              have h1 : I.d.n * steps_b ≤ NMK * steps_b := Nat.mul_le_mul_right _ hn_le
              have h2 : (maxA_b + 2).log2 ≤ steps_b := by dsimp only [steps_b]; omega
              have h3 : steps_b ≤ NMK * steps_b := Nat.le_mul_of_pos_left _ hNMK_pos
              have h5 : 5 * NMK * steps_b = 3 * (NMK * steps_b) + 2 * (NMK * steps_b) := by ring
              omega
            calc 3 * (I.d.n * steps_b) + 2 * (maxA_b + 2).log2
                ≤ 5 * NMK * steps_b := hst1
              _ ≤ 5 * NMK * (160 * (C_met.log2 + d_met + 20) * (Nat.clog 2 I.R + 1)) :=
                  Nat.mul_le_mul_left _ hA_I
              _ = 800 * (C_met.log2 + d_met + 20) * NMK * (Nat.clog 2 I.R + 1) := by ring
              _ ≤ 1000 * (C_met.log2 + d_met + 20) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
                  have h800 : 800 * (C_met.log2 + d_met + 20) * NMK ≤
                      1000 * (C_met.log2 + d_met + 20) * NMK :=
                    Nat.mul_le_mul_right _ (by omega)
                  exact Nat.mul_le_mul h800 hlogI_1
          have hlin_bd : 38 * I.d.n + 3 * I.d.m + 100 ≤ 150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have h0 : 38 * I.d.n + 3 * I.d.m + 100 ≤ 150 * NMK := by
              omega
            exact h0.trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
          have hdist : (C_cc * (C_tr + 2) * 75 ^ d_cc + C_cd * (5 * c_deg_fac) ^ 2 +
              1000 * (C_met.log2 + d_met + 20) + 200) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
              C_cc * (C_tr + 2) * 75 ^ d_cc * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              50 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              C_cd * (5 * c_deg_fac) ^ 2 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              1000 * (C_met.log2 + d_met + 20) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
          change (dsOneBranchReg certRun certReg degRun degReg).plan.cost _ ≤
            certReg.plan.cost (I_dc.toFlat, xs_c) +
              7 * ((DirectedCutData.toFlat d_sub).2.1.length + (DirectedCutData.toFlat d_sub).2.2.1.length + ellEdge.length) + 30 +
            (degReg.plan.cost ((dsBranchBuildEllFn q_b).1, xs_d) +
              3 * (I.d.n * steps_b) + 38 * I.d.n + 3 * I.d.m + 2 * (maxA_b + 2).log2 + 100) at hcb
          omega
        · have hfb_bd : 3 * I.d.n + 20 ≤ 150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
            have h0 : 3 * I.d.n + 20 ≤ 150 * NMK := by
              omega
            exact h0.trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
          have hdist : (C_cc * (C_tr + 2) * 75 ^ d_cc + C_cd * (5 * c_deg_fac) ^ 2 +
              1000 * (C_met.log2 + d_met + 20) + 200) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
              C_cc * (C_tr + 2) * 75 ^ d_cc * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              (C_cd * (5 * c_deg_fac) ^ 2 + 1000 * (C_met.log2 + d_met + 20)) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              50 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
              150 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
          change (dsOneBranchReg certRun certReg degRun degReg).plan.cost _ ≤
            certReg.plan.cost (I_dc.toFlat, xs_c) +
              7 * ((DirectedCutData.toFlat d_sub).2.1.length + (DirectedCutData.toFlat d_sub).2.2.1.length +
                ellEdge.length) + 30 + (3 * I.d.n + 20) at hcb
          omega
      -- Assemble `dsRunBothPickReg` cost (2 branches + 2 evals + 1 picker)!
      dsimp only [dsCoreCheckWrapFn]
      rw [hPrep_eq xs]
      dsimp only [dsRunBothPickReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
        VerifiedRegion.action_cost]
      have hb1 := hOneBranchCost d1 hd1 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun v => (dsInvDeg_cV_bounds hu v).1) (fun v => (dsInvDeg_cV_bounds hu v).2) rfl
        (dcSliceBits 0 L_c xs) (dcSliceBits (L_c + L_c) L_d xs) (dsSliceBits_length _ _ _)
      have hb2 := hOneBranchCost d2 hd2 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun v => (dsDegTwoThirds_cV_bounds hu v).1) (fun v => (dsDegTwoThirds_cV_bounds hu v).2)
        (by rw [hd1_R, hd2_R]) (dcSliceBits L_c L_c xs) (dcSliceBits (L_c + L_c + L_d) L_d xs)
        (dsSliceBits_length _ _ _)
      set y1_c := dsOneBranchFn certRun degRun
        ((md, (I_unif.toFlat, DirectedCutData.toFlat d1, ellEdge)), (dcSliceBits 0 L_c xs, dcSliceBits (L_c + L_c) L_d xs))
      set y2_c := dsOneBranchFn certRun degRun
        ((md, (I_unif.toFlat, DirectedCutData.toFlat d2, ellEdge)), (dcSliceBits L_c L_c xs, dcSliceBits (L_c + L_c + L_d) L_d xs))
      have hev1_s := unifiedEvalCutKeepFn_eq u y1_c
      have hev2_s := unifiedEvalCutKeepFn_eq u y2_c
      have hev1_u : (unifiedEvalCutKeepFn (u.toFlat, y1_c)).2.1 = u.toFlat := congrArg Prod.fst hev1_s.1
      have hev1_y : (unifiedEvalCutKeepFn (u.toFlat, y1_c)).2.2 = y1_c := congrArg Prod.snd hev1_s.1
      have hev2_u : (unifiedEvalCutKeepFn (u.toFlat, y2_c)).2.1 = u.toFlat := congrArg Prod.fst hev2_s.1
      have hev2_y : (unifiedEvalCutKeepFn (u.toFlat, y2_c)).2.2 = y2_c := congrArg Prod.snd hev2_s.1
      have hev1_c := unifiedEvalCutKeepReg_cost (u.toFlat, y1_c)
      have hev2_c := unifiedEvalCutKeepReg_cost (u.toFlat, y2_c)
      have hpk_c := dsPickBetterCutReg_cost (u.n,
        ((unifiedEvalCutKeepFn (u.toFlat, y1_c)).1.2, y1_c),
        ((unifiedEvalCutKeepFn (u.toFlat, y2_c)).1.2, y2_c))
      rw [hev1_u, hev1_y, hev2_u, hev2_y]
      have heval_bd : unifiedEvalCutKeepReg.plan.cost (u.toFlat, y1_c) +
          unifiedEvalCutKeepReg.plan.cost (u.toFlat, y2_c) +
          dsPickBetterCutReg.plan.cost (u.n,
            ((unifiedEvalCutKeepFn (u.toFlat, y1_c)).1.2, y1_c),
            ((unifiedEvalCutKeepFn (u.toFlat, y2_c)).1.2, y2_c)) + 50 ≤
          200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        have h0 : (21 * I.d.n + 6 * I.d.m + 45) + (21 * I.d.n + 6 * I.d.m + 45) +
            (3 * I.d.n + 15) + 50 ≤ 200 * NMK := by
          omega
        change unifiedEvalCutKeepReg.plan.cost (u.toFlat, y1_c) ≤ 21 * I.d.n + 6 * I.d.m + 45 at hev1_c
        change unifiedEvalCutKeepReg.plan.cost (u.toFlat, y2_c) ≤ 21 * I.d.n + 6 * I.d.m + 45 at hev2_c
        change dsPickBetterCutReg.plan.cost _ ≤ 3 * I.d.n + 15 at hpk_c
        exact (by omega : _ ≤ 200 * NMK).trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
      have hdist_all : C_cr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
          200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
          (3000 + 2 * d_tc + 20 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
          2 * ((C_cc * (C_tr + 2) * 75 ^ d_cc + C_cd * (5 * c_deg_fac) ^ 2 +
            1000 * (C_met.log2 + d_met + 20) + 200) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr) +
          200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr +
          (16200 + 480 * C_tr) * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        dsimp only [C_cr]; ring
      have hC_assoc : C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr =
          C_cr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by dsimp only [NMK]; ring
      rw [hC_assoc]
      change dsCoreCheckWrapReg.plan.cost (I_unif.toFlat, xs) +
        (1 + (1 + (dsPrepCoreReg C_tc d_tc C_met d_met C_td).plan.cost (I_unif.toFlat, xs) +
          (1 + (dsOneBranchReg certRun certReg degRun degReg).plan.cost _ + 1 +
            (dsOneBranchReg certRun certReg degRun degReg).plan.cost _ + 1 +
            unifiedEvalCutKeepReg.plan.cost (u.toFlat, y1_c) + 1 +
            unifiedEvalCutKeepReg.plan.cost (u.toFlat, y2_c) + 1 +
            dsPickBetterCutReg.plan.cost (u.n,
              ((unifiedEvalCutKeepFn (u.toFlat, y1_c)).1.2, y1_c),
              ((unifiedEvalCutKeepFn (u.toFlat, y2_c)).1.2, y2_c))))) ≤ _
      omega
    · -- False branch (`flag_bu = 0`): just `dsFallbackCutReg` (`≤ 3 * n + 15`)!
      dsimp only [dsCoreFalseReg]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost]
      have hfb := dsFallbackCutReg_cost I_unif.d.n
      have h1 : 200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + (1 + (3 * I.d.n + 15)) + 1 ≤
          C_cr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
        have h0 : 3 * I.d.n + 17 ≤ 20 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by
          have : 3 * I.d.n + 17 ≤ 20 * NMK := by omega
          exact this.trans (Nat.le_mul_of_pos_right _ hlogI_dcr)
        have hC : 220 ≤ C_cr := by dsimp only [C_cr]; omega
        have hmul : 220 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr ≤
            C_cr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
        have hd220 : 220 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr =
            200 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr + 20 * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by ring
        omega
      have hC_assoc : C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr =
          C_cr * NMK * (Nat.clog 2 I.R + 1) ^ d_cr := by dsimp only [NMK]; ring
      rw [hC_assoc]
      change dsCoreCheckWrapReg.plan.cost (I_unif.toFlat, xs) +
        (1 + (1 + dsFallbackCutReg.plan.cost I_unif.d.n)) ≤ _
      change dsFallbackCutReg.plan.cost I_unif.d.n ≤ 3 * I.d.n + 15 at hfb
      omega
  · -- (3) Failure probability `≤ 1 / I.R ^ b` and `dsRoundAccepts I hI y` on every good tape!
    intro N hN
    -- Check if `(I_unif.d.toDigraph, π)` is bidirected + uniform!
    by_cases hbu : (dsCheckBidirUnifFn ((I_unif.d.n, I_unif.d.m),
        (List.ofFn fun e => (I_unif.d.tail e).val,
         List.ofFn fun e => (I_unif.d.head e).val,
         List.ofFn I_unif.d.piNum))).1 = 1
    · -- Bidirected + uniform case: union bound over the 4 fixed disjoint slices!
      obtain ⟨⟨Γ, hB⟩, hU⟩ := (dsCheckBidirUnif_iff I_unif.d hIu.d_valid).mp hbu
      have h2L_le_N : 2 * L_c + 2 * L_d ≤ N := h2L_le_need.trans hN
      have hLc_need2 : C_tc * (I_dc2.d.n + I_dc2.d.m + 1) * (Nat.clog 2 I_dc2.R + 1) ^ d_tc ≤ L_c := by
        rw [← hR_dc_eq]; exact hLc_need
      obtain ⟨badC1, hfracC1, hokC1⟩ := (hCert I_dc1 hIdc1).2.2.2.2 L_c hLc_need
      obtain ⟨badC2, hfracC2, hokC2⟩ := (hCert I_dc2 hIdc2).2.2.2.2 L_c hLc_need2
      -- Define conditional bad events for `degRun` on Branch 1 and Branch 2.
      let mkBits (bs : List Bool) : List ℕ := bs.map fun b => if b then 1 else 0
      -- Branch 1: given length-`L_c` prefix `pre1`, if `¬ badC1 pre1`, we get `J1` with `J1.Valid Γ`!
      have hDeg1_cond : ∀ (pre : List Bool), pre.length = L_c + L_c →
          ∃ badD : List Bool → Prop,
            (tapeFraction L_d badD : ℝ) ≤ 1 / (I.R : ℝ) ^ (b + 1) ∧
            (¬ badC1 (pre.take L_c) →
              let p1 : DSBranchIn := ((md, (I_unif.toFlat, DirectedCutData.toFlat d1, ellEdge)),
                (mkBits (pre.take L_c), []))
              let q1 := dsBranchCertFn certRun p1
              let built1 := dsBranchBuildEllFn q1
              let D_L := 6 * (I_unif.d.n + 1) * d1.R * I_unif.deltaDen
              let J1 : DegreeRoundData :=
                { core := I_unif, ellNum := fun v => built1.1.2.2.getD v.val 0, ellDen := D_L }
              ∀ s3 : List Bool, s3.length = L_d → ¬ badD s3 →
                let yDeg := degRun (J1.toFlat, mkBits s3)
                yDeg.1 = 1 ∧ J1.AcceptsDegreeSep Γ yDeg.2.2.1) := by
        intro pre hpre
        by_cases hc1 : badC1 (pre.take L_c)
        · refine ⟨fun _ => False, ?_, fun h => absurd hc1 h⟩
          have h0 : (tapeFraction L_d (fun _ => False) : ℝ) = 0 := by simp [tapeFraction]
          rw [h0]; positivity
        · have hpre1_len : (pre.take L_c).length = L_c := by simp [hpre]
          have hflag1 : (certRun (I_dc1.toFlat, mkBits (pre.take L_c))).1.1 = 1 :=
            hokC1 (pre.take L_c) hpre1_len hc1
          have hAcc1 : I_dc1.Accepts hIdc1 (certRun (I_dc1.toFlat, mkBits (pre.take L_c))) :=
            (hCert I_dc1 hIdc1).1 _ hflag1
          have hSp1 := hBranchSpec d1 hd1 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun v => (dsInvDeg_cV_bounds hu v).1) (fun v => (dsInvDeg_cV_bounds hu v).2) rfl
            hB hU (mkBits (pre.take L_c)) []
          have hg1 : dsBranchGuard (dsBranchCertFn certRun
              ((md, (I_unif.toFlat, DirectedCutData.toFlat d1, ellEdge)), (mkBits (pre.take L_c), []))) := by
            unfold dsBranchGuard; rw [hSp1.1]
            exact ⟨hflag1, hAcc1.1, hAcc1.2.1, hAcc1.2.2.1⟩
          obtain ⟨_, hJ1_val, hJ1_Rlo, hJ1_clog, _, _⟩ := hSp1.2 hg1
          have hLd_need1 : C_td * (I_unif.k + 1) * (Nat.clog 2 _ + 1) ≤ L_d :=
            Nat.mul_le_mul_left _ hJ1_clog
          obtain ⟨badD, hfracD, hokD⟩ := (hDeg _ hJ1_val).2.2 L_d hLd_need1
          refine ⟨badD, hfracD.trans ?_, fun _ s3 hs3 hnb => hokD s3 hs3 hnb⟩
          have hR_pos : (0 : ℝ) < (I.R : ℝ) := by exact_mod_cast (by omega : 0 < I.R)
          exact one_div_le_one_div_of_le (pow_pos hR_pos _)
            (pow_le_pow_left₀ (le_of_lt hR_pos) (Nat.cast_le.mpr (hR_le.trans hJ1_Rlo)) _)
      have hDeg2_cond : ∀ (pre : List Bool), pre.length = L_c + L_c + L_d →
          ∃ badD : List Bool → Prop,
            (tapeFraction L_d badD : ℝ) ≤ 1 / (I.R : ℝ) ^ (b + 1) ∧
            (¬ badC2 ((pre.drop L_c).take L_c) →
              let p2 : DSBranchIn := ((md, (I_unif.toFlat, DirectedCutData.toFlat d2, ellEdge)),
                (mkBits ((pre.drop L_c).take L_c), []))
              let q2 := dsBranchCertFn certRun p2
              let built2 := dsBranchBuildEllFn q2
              let D_L := 6 * (I_unif.d.n + 1) * d1.R * I_unif.deltaDen
              let J2 : DegreeRoundData :=
                { core := I_unif, ellNum := fun v => built2.1.2.2.getD v.val 0, ellDen := D_L }
              ∀ s4 : List Bool, s4.length = L_d → ¬ badD s4 →
                let yDeg := degRun (J2.toFlat, mkBits s4)
                yDeg.1 = 1 ∧ J2.AcceptsDegreeSep Γ yDeg.2.2.1) := by
        intro pre hpre
        by_cases hc2 : badC2 ((pre.drop L_c).take L_c)
        · refine ⟨fun _ => False, ?_, fun h => absurd hc2 h⟩
          have h0 : (tapeFraction L_d (fun _ => False) : ℝ) = 0 := by simp [tapeFraction]
          rw [h0]; positivity
        · have hpre2_len : ((pre.drop L_c).take L_c).length = L_c := by simp [hpre]; omega
          have hflag2 : (certRun (I_dc2.toFlat, mkBits ((pre.drop L_c).take L_c))).1.1 = 1 :=
            hokC2 ((pre.drop L_c).take L_c) hpre2_len hc2
          have hAcc2 : I_dc2.Accepts hIdc2 (certRun (I_dc2.toFlat, mkBits ((pre.drop L_c).take L_c))) :=
            (hCert I_dc2 hIdc2).1 _ hflag2
          have hSp2 := hBranchSpec d2 hd2 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            (fun v => (dsDegTwoThirds_cV_bounds hu v).1) (fun v => (dsDegTwoThirds_cV_bounds hu v).2)
            (by rw [hd1_R, hd2_R]) hB hU (mkBits ((pre.drop L_c).take L_c)) []
          have hg2 : dsBranchGuard (dsBranchCertFn certRun
              ((md, (I_unif.toFlat, DirectedCutData.toFlat d2, ellEdge)), (mkBits ((pre.drop L_c).take L_c), []))) := by
            unfold dsBranchGuard; rw [hSp2.1]
            exact ⟨hflag2, hAcc2.1, hAcc2.2.1, hAcc2.2.2.1⟩
          obtain ⟨_, hJ2_val, hJ2_Rlo, hJ2_clog, _, _⟩ := hSp2.2 hg2
          have hLd_need2 : C_td * (I_unif.k + 1) * (Nat.clog 2 _ + 1) ≤ L_d :=
            Nat.mul_le_mul_left _ hJ2_clog
          obtain ⟨badD, hfracD, hokD⟩ := (hDeg _ hJ2_val).2.2 L_d hLd_need2
          refine ⟨badD, hfracD.trans ?_, fun _ s4 hs4 hnb => hokD s4 hs4 hnb⟩
          have hR_pos : (0 : ℝ) < (I.R : ℝ) := by exact_mod_cast (by omega : 0 < I.R)
          exact one_div_le_one_div_of_le (pow_pos hR_pos _)
            (pow_le_pow_left₀ (le_of_lt hR_pos) (Nat.cast_le.mpr (hR_le.trans hJ2_Rlo)) _)
      classical
      let P1 : List Bool → Prop := fun bs => badC1 ((bs.drop 0).take L_c)
      let P2 : List Bool → Prop := fun bs => badC2 ((bs.drop L_c).take L_c)
      let bad3_fn : List Bool → List Bool → Prop := fun pre s =>
        if h : pre.length = L_c + L_c then (Classical.choose (hDeg1_cond pre h)) s else False
      let bad4_fn : List Bool → List Bool → Prop := fun pre s =>
        if h : pre.length = L_c + L_c + L_d then (Classical.choose (hDeg2_cond pre h)) s else False
      let P3 : List Bool → Prop := fun bs => bad3_fn (bs.take (L_c + L_c)) ((bs.drop (L_c + L_c)).take L_d)
      let P4 : List Bool → Prop := fun bs =>
        bad4_fn (bs.take (L_c + L_c + L_d)) ((bs.drop (L_c + L_c + L_d)).take L_d)
      refine ⟨fun bs => P1 bs ∨ P2 bs ∨ P3 bs ∨ P4 bs, ?_, ?_⟩
      · have hR_pos : (0 : ℝ) < (I.R : ℝ) := by exact_mod_cast (by omega : 0 < I.R)
        have hRdc_ge_I : (I.R : ℝ) ≤ (I_dc1.R : ℝ) := by exact_mod_cast hR_le.trans hRdc_lo
        have hf1 : (tapeFraction N P1 : ℝ) ≤ 1 / (I.R : ℝ) ^ (b + 1) := by
          have h := tapeFraction_cond_slice_le 0 L_c N (by omega) (fun _ s => badC1 s)
            (1 / (I.R : ℝ) ^ (b + 1)) (fun _ _ => hfracC1.trans
              (one_div_le_one_div_of_le (pow_pos hR_pos _) (pow_le_pow_left₀ (le_of_lt hR_pos) hRdc_ge_I _)))
          exact h
        have hf2 : (tapeFraction N P2 : ℝ) ≤ 1 / (I.R : ℝ) ^ (b + 1) := by
          have hRdc2_ge_I : (I.R : ℝ) ≤ (I_dc2.R : ℝ) := by rw [← hR_dc_eq]; exact hRdc_ge_I
          have h := tapeFraction_cond_slice_le L_c L_c N (by omega) (fun _ s => badC2 s)
            (1 / (I.R : ℝ) ^ (b + 1)) (fun _ _ => hfracC2.trans
              (one_div_le_one_div_of_le (pow_pos hR_pos _) (pow_le_pow_left₀ (le_of_lt hR_pos) hRdc2_ge_I _)))
          exact h
        have hf3 : (tapeFraction N P3 : ℝ) ≤ 1 / (I.R : ℝ) ^ (b + 1) :=
          tapeFraction_cond_slice_le (L_c + L_c) L_d N (by omega) bad3_fn
            (1 / (I.R : ℝ) ^ (b + 1)) fun pre hpre => by
              have : bad3_fn pre = Classical.choose (hDeg1_cond pre hpre) := by
                funext s; simp [bad3_fn, hpre]
              rw [this]; exact (Classical.choose_spec (hDeg1_cond pre hpre)).1
        have hf4 : (tapeFraction N P4 : ℝ) ≤ 1 / (I.R : ℝ) ^ (b + 1) :=
          tapeFraction_cond_slice_le (L_c + L_c + L_d) L_d N (by omega) bad4_fn
            (1 / (I.R : ℝ) ^ (b + 1)) fun pre hpre => by
              have : bad4_fn pre = Classical.choose (hDeg2_cond pre hpre) := by
                funext s; simp [bad4_fn, hpre]
              rw [this]; exact (Classical.choose_spec (hDeg2_cond pre hpre)).1
        have hsum4 : 1 / (I.R : ℝ) ^ (b + 1) + 1 / (I.R : ℝ) ^ (b + 1) +
            1 / (I.R : ℝ) ^ (b + 1) + 1 / (I.R : ℝ) ^ (b + 1) = 4 / (I.R : ℝ) ^ (b + 1) := by ring
        have hun : (tapeFraction N (fun bs => P1 bs ∨ P2 bs ∨ P3 bs ∨ P4 bs) : ℝ) ≤
            4 / (I.R : ℝ) ^ (b + 1) :=
          (dsTapeFraction_union4 P1 P2 P3 P4).trans (by linarith only [hf1, hf2, hf3, hf4, hsum4])
        have h4 : (4 : ℝ) / (I.R : ℝ) ^ (b + 1) ≤ 1 / (I.R : ℝ) ^ b := by
          rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
          have hR4 : (4 : ℝ) ≤ (I.R : ℝ) := by exact_mod_cast (by omega : 4 ≤ I.R)
          have hpow_pos : (0 : ℝ) < (I.R : ℝ) ^ b := pow_pos hR_pos b
          nlinarith only [hR4, hpow_pos]
        linarith only [hun, h4]
      · intro bs hbs hgood
        have hnb1 : ¬ badC1 (bs.take L_c) := by simpa [P1] using fun h => hgood (Or.inl h)
        have hnb2 : ¬ badC2 ((bs.drop L_c).take L_c) := fun h => hgood (Or.inr (Or.inl h))
        have hnb3 : ¬ P3 bs := fun h => hgood (Or.inr (Or.inr (Or.inl h)))
        have hnb4 : ¬ P4 bs := fun h => hgood (Or.inr (Or.inr (Or.inr h)))
        set xs := mkBits bs
        have hs1 : dcSliceBits 0 L_c xs = mkBits (bs.take L_c) := by
          have h := dsSliceBits_of_bools 0 L_c bs (by omega)
          rw [List.drop_zero] at h
          exact h
        have hs2 : dcSliceBits L_c L_c xs = mkBits ((bs.drop L_c).take L_c) :=
          dsSliceBits_of_bools L_c L_c bs (by omega)
        have hs3 : dcSliceBits (L_c + L_c) L_d xs = mkBits ((bs.drop (L_c + L_c)).take L_d) :=
          dsSliceBits_of_bools (L_c + L_c) L_d bs (by omega)
        have hs4 : dcSliceBits (L_c + L_c + L_d) L_d xs = mkBits ((bs.drop (L_c + L_c + L_d)).take L_d) :=
          dsSliceBits_of_bools (L_c + L_c + L_d) L_d bs (by omega)
        -- Unfold `dsCoreRunFn` on the `flag_bu = 1` branch.
        set y := dsCoreRunFn C_tc d_tc C_met d_met C_td certRun degRun (I_unif.toFlat, xs)
        have hy_eq : y = dsRunBothPickFn certRun degRun
            ((((md, (I_unif.toFlat, DirectedCutData.toFlat d1, ellEdge)),
               (mkBits (bs.take L_c), mkBits ((bs.drop (L_c + L_c)).take L_d))),
              ((md, (I_unif.toFlat, DirectedCutData.toFlat d2, ellEdge)),
               (mkBits ((bs.drop L_c).take L_c), mkBits ((bs.drop (L_c + L_c + L_d)).take L_d)))), u.toFlat) := by
          unfold y dsCoreRunFn
          dsimp only
          change (if (dsCheckBidirUnifFn ((I_unif.d.n, I_unif.d.m),
              (List.ofFn fun e => (I_unif.d.tail e).val, List.ofFn fun e => (I_unif.d.head e).val,
               List.ofFn I_unif.d.piNum))).1 = 1 then _ else _) = _
          rw [if_pos hbu, hPrep_eq xs, hs1, hs2, hs3, hs4]
        -- Extract branch 1 and branch 2 outputs and their `dsSepToCut_sound` + `dsSepToCut_boundary_le` guarantees!
        set p1 : DSBranchIn := ((md, (I_unif.toFlat, DirectedCutData.toFlat d1, ellEdge)),
          (mkBits (bs.take L_c), mkBits ((bs.drop (L_c + L_c)).take L_d)))
        set p2 : DSBranchIn := ((md, (I_unif.toFlat, DirectedCutData.toFlat d2, ellEdge)),
          (mkBits ((bs.drop L_c).take L_c), mkBits ((bs.drop (L_c + L_c + L_d)).take L_d)))
        set y1 := dsOneBranchFn certRun degRun p1
        set y2 := dsOneBranchFn certRun degRun p2
        have hSp1 := hBranchSpec d1 hd1 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun v => (dsInvDeg_cV_bounds hu v).1) (fun v => (dsInvDeg_cV_bounds hu v).2) rfl
          hB hU (mkBits (bs.take L_c)) (mkBits ((bs.drop (L_c + L_c)).take L_d))
        have hSp2 := hBranchSpec d2 hd2 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun v => (dsDegTwoThirds_cV_bounds hu v).1) (fun v => (dsDegTwoThirds_cV_bounds hu v).2)
          (by rw [hd1_R, hd2_R]) hB hU (mkBits ((bs.drop L_c).take L_c))
          (mkBits ((bs.drop (L_c + L_c + L_d)).take L_d))
        have hflag1 : (certRun (I_dc1.toFlat, mkBits (bs.take L_c))).1.1 = 1 :=
          hokC1 (bs.take L_c) (by simp [hbs]; omega) hnb1
        have hAcc1 : I_dc1.Accepts hIdc1 (certRun (I_dc1.toFlat, mkBits (bs.take L_c))) :=
          (hCert I_dc1 hIdc1).1 _ hflag1
        have hg1 : dsBranchGuard (dsBranchCertFn certRun p1) := by
          unfold dsBranchGuard; rw [hSp1.1]; exact ⟨hflag1, hAcc1.1, hAcc1.2.1, hAcc1.2.2.1⟩
        have hflag2 : (certRun (I_dc2.toFlat, mkBits ((bs.drop L_c).take L_c))).1.1 = 1 :=
          hokC2 ((bs.drop L_c).take L_c) (by simp [hbs]; omega) hnb2
        have hAcc2 : I_dc2.Accepts hIdc2 (certRun (I_dc2.toFlat, mkBits ((bs.drop L_c).take L_c))) :=
          (hCert I_dc2 hIdc2).1 _ hflag2
        have hg2 : dsBranchGuard (dsBranchCertFn certRun p2) := by
          unfold dsBranchGuard; rw [hSp2.1]; exact ⟨hflag2, hAcc2.1, hAcc2.2.1, hAcc2.2.2.1⟩
        obtain ⟨hflat1, hJ1_val, _, _, _, hE1⟩ := hSp1.2 hg1
        obtain ⟨hflat2, hJ2_val, _, _, _, hE2⟩ := hSp2.2 hg2
        -- Invoke the conditional degree-rounding acceptance on Branch 1 and Branch 2!
        have hpre3_len : (bs.take (L_c + L_c)).length = L_c + L_c := by simp [hbs]; omega
        have hpre3_take : (bs.take (L_c + L_c)).take L_c = bs.take L_c := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hok3_raw := (Classical.choose_spec (hDeg1_cond (bs.take (L_c + L_c)) hpre3_len)).2
          (by rw [hpre3_take]; exact hnb1) ((bs.drop (L_c + L_c)).take L_d) (by simp [hbs]; omega)
          (by simpa [P3, bad3_fn, hpre3_len, hbs, show L_c + L_c ≤ N by omega] using hnb3)
        have hpre4_len : (bs.take (L_c + L_c + L_d)).length = L_c + L_c + L_d := by simp [hbs]; omega
        have hpre4_slice : ((bs.take (L_c + L_c + L_d)).drop L_c).take L_c = (bs.drop L_c).take L_c := by
          apply List.ext_getElem (by simp [hbs]; omega)
          intro i hi1 _; simp only [List.getElem_take, List.getElem_drop]
        have hok4_raw := (Classical.choose_spec (hDeg2_cond (bs.take (L_c + L_c + L_d)) hpre4_len)).2
          (by rw [hpre4_slice]; exact hnb2) ((bs.drop (L_c + L_c + L_d)).take L_d) (by simp [hbs]; omega)
          (by simpa [P4, bad4_fn, hpre4_len, hbs, show L_c + L_c + L_d ≤ N by omega] using hnb4)
        -- Notice `J1` and `J2` built inside `hDeg1_cond`/`hDeg2_cond` match `p1`/`p2` identically!
        have hy1_eq : y1 = dsSepToCutFn ((I.d.n, I.kapNum, I.kapDen),
            degRun ((dsBranchBuildEllFn (dsBranchCertFn certRun p1)).1,
              mkBits ((bs.drop (L_c + L_c)).take L_d))) := by
          unfold y1 dsOneBranchFn; rw [if_pos hg1]; rfl
        have hy2_eq : y2 = dsSepToCutFn ((I.d.n, I.kapNum, I.kapDen),
            degRun ((dsBranchBuildEllFn (dsBranchCertFn certRun p2)).1,
              mkBits ((bs.drop (L_c + L_c + L_d)).take L_d))) := by
          unfold y2 dsOneBranchFn; rw [if_pos hg2]; rfl
        have hkap_nat : I.kapDen ≤ I.kapNum := by
          have h1 := hI.kappaReal_ge_one; unfold RoundCoreData.kappaReal at h1
          have hp : (0 : ℝ) < (I.kapDen : ℝ) := by exact_mod_cast hI.kapDen_pos
          exact_mod_cast (one_le_div hp).mp h1
        have hsound1 := dsSepToCut_sound (m := I.d.m) hI.d_valid.n_ge_two hkap_nat hI.kapDen_pos
          (degRun ((dsBranchBuildEllFn (dsBranchCertFn certRun p1)).1,
            mkBits ((bs.drop (L_c + L_c)).take L_d)))
        have hsound2 := dsSepToCut_sound (m := I.d.m) hI.d_valid.n_ge_two hkap_nat hI.kapDen_pos
          (degRun ((dsBranchBuildEllFn (dsBranchCertFn certRun p2)).1,
            mkBits ((bs.drop (L_c + L_c + L_d)).take L_d)))
        rw [← hy1_eq] at hsound1
        rw [← hy2_eq] at hsound2
        set D_L_fin := 6 * (I_unif.d.n + 1) * d1.R * I_unif.deltaDen
        set J1 : DegreeRoundData :=
          { core := I_unif
            ellNum := fun v => (dsBranchBuildEllFn (dsBranchCertFn certRun p1)).1.2.2.getD v.val 0
            ellDen := D_L_fin }
        set J2 : DegreeRoundData :=
          { core := I_unif
            ellNum := fun v => (dsBranchBuildEllFn (dsBranchCertFn certRun p2)).1.2.2.getD v.val 0
            ellDen := D_L_fin }
        rw [hpre3_take] at hok3_raw
        rw [hpre4_slice] at hok4_raw
        have hok3' : let yDeg := degRun (J1.toFlat, mkBits ((bs.drop (L_c + L_c)).take L_d))
            yDeg.1 = 1 ∧ J1.AcceptsDegreeSep Γ yDeg.2.2.1 := hok3_raw
        have hok4' : let yDeg := degRun (J2.toFlat, mkBits ((bs.drop (L_c + L_c + L_d)).take L_d))
            yDeg.1 = 1 ∧ J2.AcceptsDegreeSep Γ yDeg.2.2.1 := hok4_raw
        have hbd1 : min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)).card : ℝ)
            ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)ᶜ).card : ℝ) ≤
            3072 * degreeSepPotential Γ J1.ellReal := by
          rw [hy1_eq, hflat1]
          exact dsSepToCut_boundary_le J1 hJ1_val hok3'.1 hok3'.2
        have hbd2 : min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)).card : ℝ)
            ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)ᶜ).card : ℝ) ≤
            3072 * degreeSepPotential Γ J2.ellReal := by
          rw [hy2_eq, hflat2]
          exact dsSepToCut_boundary_le J2 hJ2_val hok4'.1 hok4'.2
        -- Combine via `unifiedEvalCutKeepFn_eq` + `dsPickBetterCut_sound`!
        have hev1 := unifiedEvalCutKeepFn_eq u y1
        have hev2 := unifiedEvalCutKeepFn_eq u y2
        have hev1_u : (unifiedEvalCutKeepFn (u.toFlat, y1)).2.1 = u.toFlat := congrArg Prod.fst hev1.1
        have hev1_y : (unifiedEvalCutKeepFn (u.toFlat, y1)).2.2 = y1 := congrArg Prod.snd hev1.1
        have hev2_u : (unifiedEvalCutKeepFn (u.toFlat, y2)).2.1 = u.toFlat := congrArg Prod.fst hev2.1
        have hev2_y : (unifiedEvalCutKeepFn (u.toFlat, y2)).2.2 = y2 := congrArg Prod.snd hev2.1
        have hy_pick : y = dsPickBetterCutFn (u.n,
            ((unifiedEvalCutKeepFn (u.toFlat, y1)).1.2, y1),
            ((unifiedEvalCutKeepFn (u.toFlat, y2)).1.2, y2)) := by
          rw [hy_eq]; unfold dsRunBothPickFn; dsimp only
          rw [hev1_u, hev1_y, hev2_u, hev2_y]; rfl
        have hpick := dsPickBetterCut_sound u.n
          (unifiedEvalCutKeepFn (u.toFlat, y1)).1.2
          (unifiedEvalCutKeepFn (u.toFlat, y2)).1.2 y1 y2
        rw [← hy_pick] at hpick
        have hC_bal : I.kapDen * I.d.n ≤
            65536 * I.kapNum * min (Output.cutSet (n := I.d.n) y).card (Output.cutSet (n := I.d.n) y)ᶜ.card := by
          rcases hpick.2.2 with ⟨hC, _⟩ | ⟨hC, _⟩
          · change Output.cutSet (n := I.d.n) y = Output.cutSet (n := I.d.n) y1 at hC
            rw [hC]; exact hsound1.2.2
          · change Output.cutSet (n := I.d.n) y = Output.cutSet (n := I.d.n) y2 at hC
            rw [hC]; exact hsound2.2.2
        have hC_le1 : min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y)).card : ℝ)
            ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y)ᶜ).card : ℝ) ≤
            min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)).card : ℝ)
              ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)ᶜ).card : ℝ) := by
          rcases hpick.2.2 with ⟨hC, _⟩ | ⟨hC, hlt⟩
          · change Output.cutSet (n := I.d.n) y = Output.cutSet (n := I.d.n) y1 at hC
            rw [hC]
          · change Output.cutSet (n := I.d.n) y = Output.cutSet (n := I.d.n) y2 at hC
            rw [hC]
            have hnat : min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y2)).card
                (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y2)ᶜ).card ≤
                min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y1)).card
                  (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y1)ᶜ).card := by
              rw [← hev1.2.2, ← hev2.2.2]; omega
            have hreal : min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)).card : ℝ)
                ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)ᶜ).card : ℝ) ≤
                min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)).card : ℝ)
                  ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)ᶜ).card : ℝ) := by
              rw [← Nat.cast_min, ← Nat.cast_min]
              exact_mod_cast hnat
            exact hreal
        have hC_le2 : min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y)).card : ℝ)
            ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y)ᶜ).card : ℝ) ≤
            min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)).card : ℝ)
              ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)ᶜ).card : ℝ) := by
          rcases hpick.2.2 with ⟨hC, hle⟩ | ⟨hC, _⟩
          · change Output.cutSet (n := I.d.n) y = Output.cutSet (n := I.d.n) y1 at hC
            rw [hC]
            have hnat : min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y1)).card
                (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y1)ᶜ).card ≤
                min (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y2)).card
                  (u.toDigraph.outBoundary (Output.cutSet (n := u.n) y2)ᶜ).card := by
              rw [← hev1.2.2, ← hev2.2.2]; omega
            have hreal : min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)).card : ℝ)
                ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y1)ᶜ).card : ℝ) ≤
                min ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)).card : ℝ)
                  ((I.d.toDigraph.outBoundary (Output.cutSet (n := I.d.n) y2)ᶜ).card : ℝ) := by
              rw [← Nat.cast_min, ← Nat.cast_min]
              exact_mod_cast hnat
            exact hreal
          · change Output.cutSet (n := I.d.n) y = Output.cutSet (n := I.d.n) y2 at hC
            rw [hC]
        refine ⟨hpick.1, hpick.1, hpick.2.1, hC_bal, fun Γ' hB' hU' => ?_⟩
        -- Since `I.d.toDigraph` is bidirected for BOTH `Γ` and `Γ'`, `Γ' = Γ`!
        have hΓ_eq : Γ' = Γ := by
          ext v w
          constructor
          · intro hvw
            obtain ⟨e, ht, hh⟩ := hB'.exists_arc v w hvw
            have h1 := hB.adj_of_arc e
            change Γ.Adj (I.d.toDigraph.tail e) (I.d.toDigraph.head e) at h1
            rwa [ht, hh] at h1
          · intro hvw
            obtain ⟨e, ht, hh⟩ := hB.exists_arc v w hvw
            have h1 := hB'.adj_of_arc e
            change Γ'.Adj (I_unif.d.toDigraph.tail e) (I_unif.d.toDigraph.head e) at h1
            rwa [ht, hh] at h1
        subst hΓ_eq
        refine ⟨⟨J1.ellReal, fun v => J1.ellReal_nonneg v, ?_, hC_le1.trans hbd1⟩,
                ⟨J2.ellReal, fun v => J2.ellReal_nonneg v, ?_, hC_le2.trans hbd2⟩⟩
        · have htrans1 : ∀ (d' : DirectedCutData) (hd' : d'.Valid) (hdeq : d1 = d')
              (hn' : d'.n = I.d.n),
              ∑ v : Fin d'.n, ((d'.cVNum v : ℝ) / (d'.U : ℝ)) * (J1.ellReal (Fin.cast hn' v)) ^ 2 ≤
                16 * embedCost d'.toDigraph (d'.toCapacities hd')
                  (fun v => normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding (Fin.cast hn' v)) +
                9 * I.deltaReal := by
            intro d' hd' hdeq hn'; subst hdeq; exact hE1
          exact htrans1 (uOfRoundCore I).toInvDegCutData
            (UnifiedVertexCutData.toInvDegCutData_valid (uOfRoundCore_valid hI))
            (congrArg UnifiedVertexCutData.toInvDegCutData hu_eq) rfl
        · have htrans2 : ∀ (d' : DirectedCutData) (hd' : d'.Valid) (hdeq : d2 = d')
              (hn' : d'.n = I.d.n),
              ∑ v : Fin d'.n, ((d'.cVNum v : ℝ) / (d'.U : ℝ)) * (J2.ellReal (Fin.cast hn' v)) ^ 2 ≤
                16 * embedCost d'.toDigraph (d'.toCapacities hd')
                  (fun v => normalizeEmbed (I.d.toMeasure hI.d_valid) I.toEmbedding (Fin.cast hn' v)) +
                9 * I.deltaReal := by
            intro d' hd' hdeq hn'; subst hdeq; exact hE2
          exact htrans2 (uOfRoundCore I).toDegTwoThirdsCutData
            (UnifiedVertexCutData.toDegTwoThirdsCutData_valid (uOfRoundCore_valid hI))
            (congrArg UnifiedVertexCutData.toDegTwoThirdsCutData hu_eq) rfl
    · -- Non-bidirected or non-uniform case: deterministic fallback cut (`bad := False`, 0 failure prob)!
      refine ⟨fun _ => False, by simp [tapeFraction], fun bs _ _ => ?_⟩
      set y := dsCoreRunFn C_tc d_tc C_met d_met C_td certRun degRun
        (I_unif.toFlat, bs.map fun b => if b then 1 else 0)
      have hy_fb : y = dsFallbackCutFn I.d.n := by
        unfold y dsCoreRunFn; dsimp only
        change (if (dsCheckBidirUnifFn ((I_unif.d.n, I_unif.d.m),
            (List.ofFn fun e => (I_unif.d.tail e).val, List.ofFn fun e => (I_unif.d.head e).val,
             List.ofFn I_unif.d.piNum))).1 = 1 then _ else _) = _
        rw [if_neg hbu]; rfl
      have hkap_nat : I.kapDen ≤ I.kapNum := by
        have h1 := hI.kappaReal_ge_one; unfold RoundCoreData.kappaReal at h1
        have hp : (0 : ℝ) < (I.kapDen : ℝ) := by exact_mod_cast hI.kapDen_pos
        exact_mod_cast (one_le_div hp).mp h1
      have hsd := dsSepToCut_sound (m := I.d.m) hI.d_valid.n_ge_two hkap_nat hI.kapDen_pos (0, 0, [], [])
      rw [← dsFallbackCut_eq_sepToCut, ← hy_fb] at hsd
      refine ⟨hsd.1, hsd.1, hsd.2.1, hsd.2.2, fun Γ hB hU => ?_⟩
      exact absurd ((dsCheckBidirUnif_iff I_unif.d hIu.d_valid).mpr ⟨⟨Γ, hB⟩, hU⟩) hbu

/-! ## Section 6: Parameter-Free `tSpectralDegreeSignCut` & Zero-`√(log m)` Corollaries -/

/-- Canonical `UnifiedVertexCutData` reconstructed from a `DirectedCutData` (identical to
`uOfRoundCore (dvBuildRoundCore d ySolve)` by `rfl`). -/
def uOfCutData (d : DirectedCutData) : UnifiedVertexCutData where
  n := d.n
  m := d.m
  U := max 3 (d.U / d.n)
  delta := 1
  tail := d.tail
  head := d.head

private theorem uOfCutData_valid {d : DirectedCutData} (hd : d.Valid) :
    (uOfCutData d).Valid where
  n_ge_two := hd.n_ge_two
  U_pos := by dsimp only [uOfCutData]; omega
  delta_pos := by dsimp only [uOfCutData]; omega
  delta_le := by dsimp only [uOfCutData]; omega

/-- Acceptance predicate for `spectralDegreeSignCoreRegion` composed with `spectralSolveCoreRegion`:
guarantees a valid constant-fraction balanced cut (`kapDen * n ≤ 65536 * kapNum * min |C| |Cᶜ|`)
whose out-boundary is `≤ 3072 * degreeSepPotential Γ ℓ` for degree-sensitive dual vertex lengths
`ℓ ≥ 0` achieving `∑ (cV(v) / U) ℓ(v)² ≤ 24 * targetGamma + 17 * δ` whenever `x`'s capacities match
the canonical inverse-degree (`p = 1`) or two-thirds-degree (`p = 2/3`) vertex-cost profiles. -/
def DirectedCutInput.acceptsDegreeSignDual (x : DirectedCutInput) (y : Output) : Prop :=
  let C : Finset (Fin x.1.n) := Output.cutSet y
  let kapNum := if x.1.kappaNum = 0 then 512 * x.1.piTotal else 512 * x.1.kappaNum
  let kapDen := if x.1.kappaNum = 0 then 1 else x.1.kappaDen
  let u := uOfCutData x.1
  let hu := uOfCutData_valid x.2
  let d1 := u.toInvDegCutData
  let hd1 := UnifiedVertexCutData.toInvDegCutData_valid hu
  let d2 := u.toDegTwoThirdsCutData
  let hd2 := UnifiedVertexCutData.toDegTwoThirdsCutData_valid hu
  y.1 = 1 ∧ y.2.2.1.length = x.1.n ∧
  kapDen * x.1.n ≤ 65536 * kapNum * min C.card Cᶜ.card ∧
  ∀ (Γ : SimpleGraph (Fin x.1.n)),
    IsBidirectedOf x.1.toDigraph Γ →
    (∀ v : Fin x.1.n, x.1.toMeasure x.2 v = 1 / (x.1.n : ℝ)) →
    ((x.1.toCapacities x.2 = d1.toCapacities hd1 →
      ∃ ℓ₁ : Fin x.1.n → ℝ, (∀ v, 0 ≤ ℓ₁ v) ∧
        ∑ v : Fin x.1.n, ((d1.cVNum v : ℝ) / (d1.U : ℝ)) * (ℓ₁ v) ^ 2 ≤
          24 * x.1.targetGamma x.2 + 17 * x.1.δ ∧
        min ((x.1.toDigraph.outBoundary C).card : ℝ)
            ((x.1.toDigraph.outBoundary Cᶜ).card : ℝ) ≤
          3072 * degreeSepPotential Γ ℓ₁) ∧
     (x.1.toCapacities x.2 = d2.toCapacities hd2 →
      ∃ ℓ₂ : Fin x.1.n → ℝ, (∀ v, 0 ≤ ℓ₂ v) ∧
        ∑ v : Fin x.1.n, ((d2.cVNum v : ℝ) / (d2.U : ℝ)) * (ℓ₂ v) ^ 2 ≤
          24 * x.1.targetGamma x.2 + 17 * x.1.δ ∧
        min ((x.1.toDigraph.outBoundary C).card : ℝ)
            ((x.1.toDigraph.outBoundary Cᶜ).card : ℝ) ≤
          3072 * degreeSepPotential Γ ℓ₂))

private theorem dsRoundAccepts_bridge (x : DirectedCutInput) (ySolve yCut : Output)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
    (hI : (dvBuildRoundCore x.1 ySolve).Valid)
    (hr : dsRoundAccepts (dvBuildRoundCore x.1 ySolve) hI yCut) :
    DirectedCutInput.acceptsDegreeSignDual x yCut := by
  set d := x.1; have h := x.2
  obtain ⟨hy1, hlen, hbal, hbr⟩ := hr
  refine ⟨hy1, hlen, hbal, fun Γ hB hU => ?_⟩
  obtain ⟨⟨ℓ₁, hℓ₁_nn, hℓ₁_E, hℓ₁_bd⟩, ⟨ℓ₂, hℓ₂_nn, hℓ₂_E, hℓ₂_bd⟩⟩ := hbr Γ hB hU
  rw [dvBuildRoundCore_deltaReal, dvBuildRoundCore_toEmbedding] at hℓ₁_E hℓ₂_E
  have hemb_le : embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) ≤
      (3 / 2 : ℝ) * d.targetGamma h + d.δ / 2 := by
    have h1 := hacc1.2.2.2.2.2.2.2.1
    have h2 := hacc1.2.2.2.2.2.2.2.2
    have hle := h1.trans h2
    rw [cutToSpectral_measure_eq h, cutToSpectral_capacities_eq h, cutToSpectral_eps_eq h,
      cutToSpectral_targetGamma_eq h] at hle
    have hdel : (cutToSpectral d).δ ≤ d.δ / 2 := by
      unfold DirectedSpectralData.δ DirectedCutData.δ cutToSpectral
      dsimp only
      have hs2 : (2 : ℝ) ≤ (cutToSpectralScale d : ℝ) := by
        exact_mod_cast cutToSpectralScale_ge_two h
      have hUpos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast h.U_pos
      have hd1 : (1 : ℝ) ≤ (d.delta : ℝ) := by exact_mod_cast h.delta_pos
      have hmul : (1 : ℝ) * 2 ≤ (d.delta : ℝ) * (cutToSpectralScale d : ℝ) :=
        mul_le_mul hd1 hs2 (by norm_num) (by positivity)
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hmul, hUpos]
    change embedCost d.toDigraph (d.toCapacities h)
      (normalizeEmbed (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) ≤ _ at hle
    linarith only [hle, hdel]
  constructor
  · intro hcap1
    refine ⟨ℓ₁, hℓ₁_nn, ?_, hℓ₁_bd⟩
    change ∑ v : Fin d.n, (((uOfCutData d).toInvDegCutData.cVNum v : ℝ) /
        ((uOfCutData d).toInvDegCutData.U : ℝ)) * (ℓ₁ v) ^ 2 ≤
      16 * embedCost d.toDigraph ((uOfCutData d).toInvDegCutData.toCapacities _)
        (normalizeEmbed (d.toMeasure h)
          (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) + 9 * d.δ at hℓ₁_E
    rw [← hcap1] at hℓ₁_E
    linarith only [hℓ₁_E, hemb_le]
  · intro hcap2
    refine ⟨ℓ₂, hℓ₂_nn, ?_, hℓ₂_bd⟩
    change ∑ v : Fin d.n, (((uOfCutData d).toDegTwoThirdsCutData.cVNum v : ℝ) /
        ((uOfCutData d).toDegTwoThirdsCutData.U : ℝ)) * (ℓ₂ v) ^ 2 ≤
      16 * embedCost d.toDigraph ((uOfCutData d).toDegTwoThirdsCutData.toCapacities _)
        (normalizeEmbed (d.toMeasure h)
          (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve)) + 9 * d.δ at hℓ₂_E
    rw [← hcap2] at hℓ₂_E
    linarith only [hℓ₂_E, hemb_le]

/-- Reusable compiled genuine `Õ(n + m)` core region for `tSpectralDegreeSignCut`. -/
theorem degreeSignUnifiedCoreRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output) (reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      (∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
        reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
      (∀ (x : UnifiedVertexCutInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧
                UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y) :=
  unifiedVertexCutCoreRegion_of_dualRound a (spectralDegreeSignCoreRegion (a + 2))
    dsRoundAccepts_bridge
    (fun x y hacc => by
      refine ⟨hacc.2.1, ?_⟩
      have hbal := hacc.2.2.1
      change (if (5 : ℕ) = 0 then 1 else 3) * x.1.n ≤
        65536 * (if (5 : ℕ) = 0 then 512 * x.toInvDegCutInput.1.piTotal else 512 * 5) *
          min (Output.cutSet (n := x.1.n) y).card (Output.cutSet (n := x.1.n) y)ᶜ.card at hbal
      simpa using hbal)
    (fun x y hacc => by
      refine ⟨hacc.2.1, ?_⟩
      have hbal := hacc.2.2.1
      change (if (5 : ℕ) = 0 then 1 else 3) * x.1.n ≤
        65536 * (if (5 : ℕ) = 0 then 512 * x.toDegTwoThirdsCutInput.1.piTotal else 512 * 5) *
          min (Output.cutSet (n := x.1.n) y).card (Output.cutSet (n := x.1.n) y)ᶜ.card at hbal
      simpa using hbal)

/-- Base parameter-free compiled `Õ(n + m)` Word-RAM algorithm composing
`spectralDegreeSignCoreRegion` into `tUnifiedVertexCut_of_dualRound`. -/
theorem tUnifiedDegreeSignBase (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual) a :=
  tUnifiedVertexCut_of_dualRound a (spectralDegreeSignCoreRegion (a + 2)) dsRoundAccepts_bridge
    (fun x y hacc => by
      refine ⟨hacc.2.1, ?_⟩
      have hbal := hacc.2.2.1
      change (if (5 : ℕ) = 0 then 1 else 3) * x.1.n ≤
        65536 * (if (5 : ℕ) = 0 then 512 * x.toInvDegCutInput.1.piTotal else 512 * 5) *
          min (Output.cutSet (n := x.1.n) y).card (Output.cutSet (n := x.1.n) y)ᶜ.card at hbal
      simpa using hbal)
    (fun x y hacc => by
      refine ⟨hacc.2.1, ?_⟩
      have hbal := hacc.2.2.1
      change (if (5 : ℕ) = 0 then 1 else 3) * x.1.n ≤
        65536 * (if (5 : ℕ) = 0 then 512 * x.toDegTwoThirdsCutInput.1.piTotal else 512 * 5) *
          min (Output.cutSet (n := x.1.n) y).card (Output.cutSet (n := x.1.n) y)ᶜ.card at hbal
      simpa using hbal)

/-! ### Helper Lemmas for the 3 Zero-`√(log m)` Corollaries -/

private theorem dsCapacities_eq_of_fields {n m : ℕ}
    {G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m}
    {c1 c2 : Capacities G} (hV : c1.cV = c2.cV) (hE : c1.cE = c2.cE) : c1 = c2 := by
  cases c1; cases c2; simp only at hV hE; subst hV; subst hE; rfl

private theorem dsToCapacities_eq_vertexCost (d : DirectedCutData) (h : d.Valid)
    (hcV_pos : ∀ v : Fin d.n, 0 < d.cVNum v) (hcE_zero : ∀ e : Fin d.m, d.cENum e = 0) :
    let cV : Fin d.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
    have hcV : ∀ v : Fin d.n, 0 < cV v := fun v =>
      div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast h.U_pos)
    d.toCapacities h = vertexCostCapacities d.toDigraph cV hcV := by
  intro cV hcV
  refine dsCapacities_eq_of_fields (funext fun v => ?_) (funext fun e => ?_)
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData vertexCostCapacities
    dsimp only [cV]
    rw [if_neg (Nat.ne_of_gt (hcV_pos v))]
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData vertexCostCapacities
    dsimp only
    rw [if_pos (hcE_zero e)]

private theorem dsGammaKappa_vertexCost_le_mul {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m)
    (π : ProbMeasure n) {cV₁ cV₂ : Fin n → ℝ}
    (hcV₁ : ∀ v, 0 < cV₁ v) (hcV₂ : ∀ v, 0 < cV₂ v)
    {α κ : ℝ} (hα : 0 < α) (hle : ∀ v : Fin n, cV₁ v ≤ α * cV₂ v)
    (hne : ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π κ f₀) :
    gammaKappa G π (vertexCostCapacities G cV₁ hcV₁) κ ≤
      α * gammaKappa G π (vertexCostCapacities G cV₂ hcV₂) κ := by
  let c₁ := vertexCostCapacities G cV₁ hcV₁
  let c₂ := vertexCostCapacities G cV₂ hcV₂
  obtain ⟨f₀, hf₀⟩ := hne
  have hS₂_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c₂ f }.Nonempty :=
    ⟨embedCost G c₂ f₀, f₀, hf₀, rfl⟩
  have hdiv_le : gammaKappa G π c₁ κ / α ≤ gammaKappa G π c₂ κ := by
    refine le_csInf hS₂_ne ?_
    rintro r ⟨f, hf, rfl⟩
    rw [div_le_iff₀ hα]
    have h1 := gammaKappa_le_of_balanced G π c₁ hf
    have h2 : embedCost G c₁ f ≤ α * embedCost G c₂ f := by
      apply embedCost_le
      intro z hz
      let z' : Fin m → ℝ := fun e => (1 / α) * z e
      have hz' : z' ∈ Circulations G c₂ :=
        { nonneg := fun e => mul_nonneg (by positivity) (hz.nonneg e)
          capE := fun _ => trivial
          balanced := fun v => by
            have hin : G.inFlow z' v = (1 / α) * G.inFlow z v := by
              unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow z'
              rw [← Finset.mul_sum]
            have hout : G.outFlow z' v = (1 / α) * G.outFlow z v := by
              unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow z'
              rw [← Finset.mul_sum]
            rw [hin, hout, hz.balanced v]
          capV := fun v => by
            change G.inFlow z' v ≤ cV₂ v
            have hin : G.inFlow z' v = (1 / α) * G.inFlow z v := by
              unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow z'
              rw [← Finset.mul_sum]
            rw [hin]
            have h1' : (1 / α) * G.inFlow z v ≤ (1 / α) * (α * cV₂ v) :=
              mul_le_mul_of_nonneg_left ((hz.capV v).trans (hle v)) (by positivity)
            have h2' : (1 / α) * (α * cV₂ v) = cV₂ v := by field_simp [ne_of_gt hα]
            linarith }
      have hsum : ∑ e : Fin m, z e * sqDist f (G.tail e) (G.head e) =
          α * ∑ e : Fin m, z' e * sqDist f (G.tail e) (G.head e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; dsimp only [z']
        field_simp [ne_of_gt hα]
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (le_embedCost G c₂ f hz') (le_of_lt hα)
    linarith
  exact ((div_le_iff₀ hα).mp hdiv_le).trans_eq (mul_comm _ _)

private theorem dsExists_balanced_five_thirds {n : ℕ} (hn : 4 ≤ n)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π (5 / 3) f₀ := by
  refine (exists_isBalanced_iff π (by norm_num : (1 : ℝ) ≤ 5 / 3)).mpr ⟨by omega, fun v => ?_⟩
  rw [hπ v]
  have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  linarith

private theorem dsUnified_deltaEff_le_one (x : UnifiedVertexCutInput) :
    0 ≤ x.1.δEff ∧ x.1.δEff ≤ 1 ∧
    x.toInvDegCutInput.1.δ = x.1.δEff ∧
    x.toDegTwoThirdsCutInput.1.δ = x.1.δEff := by
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by have := x.2.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
  have hK_pos : (0 : ℝ) < (x.1.K : ℝ) := by have := x.1.K_ge_three; exact_mod_cast (by omega : 0 < x.1.K)
  have hdl : (x.1.delta : ℝ) ≤ (x.1.K : ℝ) := by
    have h1 := x.2.delta_le
    have h2 : x.1.U ≤ x.1.K := le_max_right 3 x.1.U
    exact_mod_cast h1.trans h2
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hK_pos),
    (div_le_one hK_pos).mpr hdl, ?_, ?_⟩
  · unfold DirectedCutData.δ UnifiedVertexCutInput.toInvDegCutInput
      UnifiedVertexCutData.toInvDegCutData UnifiedVertexCutData.δEff
    dsimp only; push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hK_pos]
  · unfold DirectedCutData.δ UnifiedVertexCutInput.toDegTwoThirdsCutInput
      UnifiedVertexCutData.toDegTwoThirdsCutData UnifiedVertexCutData.δEff
    dsimp only; push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt hK_pos]

private theorem dsUnified_uOfCutData_invDeg_eq (x : UnifiedVertexCutInput) :
    (uOfCutData x.toInvDegCutInput.1).toInvDegCutData.U = x.toInvDegCutInput.1.U ∧
    (∀ v : Fin x.1.n, (uOfCutData x.toInvDegCutInput.1).toInvDegCutData.cVNum v =
      x.toInvDegCutInput.1.cVNum v) ∧
    (uOfCutData x.toInvDegCutInput.1).toInvDegCutData.toCapacities
        (UnifiedVertexCutData.toInvDegCutData_valid (uOfCutData_valid x.toInvDegCutInput.2)) =
      x.toInvDegCutInput.1.toCapacities x.toInvDegCutInput.2 := by
  have hn0 : 0 < x.1.n := by have := x.2.n_ge_two; omega
  have hK3 : 3 ≤ x.1.K := x.1.K_ge_three
  have hK_eq : (uOfCutData x.toInvDegCutInput.1).K = x.1.K := by
    change max 3 (max 3 ((x.1.n * x.1.K) / x.1.n)) = x.1.K
    rw [Nat.mul_div_cancel_left _ hn0, max_eq_right hK3, max_eq_right hK3]
  have hU_eq : (uOfCutData x.toInvDegCutInput.1).toInvDegCutData.U = x.toInvDegCutInput.1.U := by
    change x.1.n * (uOfCutData x.toInvDegCutInput.1).K = x.1.n * x.1.K
    rw [hK_eq]
  have hcV_eq : ∀ v : Fin x.1.n,
      (uOfCutData x.toInvDegCutInput.1).toInvDegCutData.cVNum v = x.toInvDegCutInput.1.cVNum v := by
    intro v
    change (uOfCutData x.toInvDegCutInput.1).K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) =
      x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    rw [hK_eq]
  refine ⟨hU_eq, hcV_eq, dsCapacities_eq_of_fields (funext fun v => ?_) (funext fun e => ?_)⟩
  · simp only [DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
      DirectedCutData.toSpectralData, hcV_eq v, hU_eq]
  · rfl

private theorem dsUnified_uOfCutData_degTwoThirds_eq (x : UnifiedVertexCutInput) :
    (uOfCutData x.toDegTwoThirdsCutInput.1).toDegTwoThirdsCutData.U = x.toDegTwoThirdsCutInput.1.U ∧
    (∀ v : Fin x.1.n, (uOfCutData x.toDegTwoThirdsCutInput.1).toDegTwoThirdsCutData.cVNum v =
      x.toDegTwoThirdsCutInput.1.cVNum v) ∧
    (uOfCutData x.toDegTwoThirdsCutInput.1).toDegTwoThirdsCutData.toCapacities
        (UnifiedVertexCutData.toDegTwoThirdsCutData_valid (uOfCutData_valid x.toDegTwoThirdsCutInput.2)) =
      x.toDegTwoThirdsCutInput.1.toCapacities x.toDegTwoThirdsCutInput.2 := by
  have hn0 : 0 < x.1.n := by have := x.2.n_ge_two; omega
  have hK3 : 3 ≤ x.1.K := x.1.K_ge_three
  have hK_eq : (uOfCutData x.toDegTwoThirdsCutInput.1).K = x.1.K := by
    change max 3 (max 3 ((x.1.n * x.1.K) / x.1.n)) = x.1.K
    rw [Nat.mul_div_cancel_left _ hn0, max_eq_right hK3, max_eq_right hK3]
  have hU_eq : (uOfCutData x.toDegTwoThirdsCutInput.1).toDegTwoThirdsCutData.U =
      x.toDegTwoThirdsCutInput.1.U := by
    change x.1.n * (uOfCutData x.toDegTwoThirdsCutInput.1).K = x.1.n * x.1.K
    rw [hK_eq]
  have hcV_eq : ∀ v : Fin x.1.n,
      (uOfCutData x.toDegTwoThirdsCutInput.1).toDegTwoThirdsCutData.cVNum v =
        x.toDegTwoThirdsCutInput.1.cVNum v := by
    intro v
    change 2 * (uOfCutData x.toDegTwoThirdsCutInput.1).K *
        UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v) =
      2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    rw [hK_eq]
  refine ⟨hU_eq, hcV_eq, dsCapacities_eq_of_fields (funext fun v => ?_) (funext fun e => ?_)⟩
  · simp only [DirectedCutData.toCapacities, DirectedSpectralData.toCapacities,
      DirectedCutData.toSpectralData, hcV_eq v, hU_eq]
  · rfl

private theorem dsSimpleGraph_deg_add_one_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    deg Γ v + 1 ≤ n := by
  classical
  have hlt : deg Γ v < n := by
    unfold deg
    have hss : Finset.univ.filter (fun u : Fin n => Γ.Adj v u) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have hmem : v ∈ Finset.univ.filter (fun u : Fin n => Γ.Adj v u) := by
        rw [heq]; exact Finset.mem_univ v
      exact Γ.ne_of_adj (Finset.mem_filter.mp hmem).2 rfl
    simpa using Finset.card_lt_card hss
  omega

/-- **Corollary 1 (3D Ball Graphs — ZERO `√(log m)`!)**:
on any 3D ball-intersection graph (`IsBallGraph 3 Γ`, `4 ≤ n`), any output accepted by
`tUnifiedDegreeSignBase` achieves balanced out-boundary size
`≤ 21795840 * D^{1/3} * n^{1/3} * √(log(8 D / n))` (where `D = ∑ (deg + 1) = 2 m_undir + n`). -/
theorem dsUnified_accepts_ballGraph3_zeroLogM (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hball : IsBallGraph 3 Γ) :
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      21795840 * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  dsimp only
  set S : Finset (Fin x.1.n) := Output.cutSet y
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  obtain ⟨_, _, _, _, ⟨y3, hy3_acc, hy3_le⟩⟩ := hacc
  set xC := x.toDegTwoThirdsCutInput
  have hpi := UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2
  obtain ⟨hU_eq, hcV_eq, hcap_eq⟩ := dsUnified_uOfCutData_degTwoThirds_eq x
  obtain ⟨ℓ, hℓ_nn, hℓ_E, hℓ_bd⟩ := (hy3_acc.2.2.2 Γ hbi hpi).2 hcap_eq.symm
  -- Rewrite `d2` weights in `hℓ_E` to `xC.1` weights and bound via `toDegTwoThirdsCutData_cV_approx`.
  have hdeg_lt : ∀ v : Fin x.1.n, x.1.degOut v + 1 ≤ x.1.n := fun v => by
    rw [hdeg v]; exact dsSimpleGraph_deg_add_one_le Γ v
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) ≤ (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) := fun v => by
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).1
    rw [hdeg v] at h
    exact le_trans (le_of_eq (by congr 1; push_cast; ring)) h
  have hcV_hi : ∀ v : Fin x.1.n,
      (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) := fun v => by
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).2
    rw [hdeg v] at h
    exact le_trans h (le_of_eq (by congr 2; push_cast; ring))
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xC.1.cVNum v := fun v => by
    change 0 < 2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    have hK := x.1.K_ge_three
    have hq := (UnifiedVertexCutData.degTwoThirdsQ_bounds x.2.n_ge_two (x.1.degOut v)).1
    exact Nat.mul_pos (by omega) (by omega)
  have hgam_le : xC.1.targetGamma xC.2 ≤ 2097152 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by
    have htg : xC.1.targetGamma xC.2 =
        gammaKappa xC.1.toDigraph (xC.1.toMeasure xC.2) (xC.1.toCapacities xC.2) (5 / 3) := by
      unfold DirectedCutData.targetGamma
      change (if (5 : ℕ) = 0 then _ else _) = _
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      congr 1
    rw [htg, dsToCapacities_eq_vertexCost xC.1 xC.2 hcV_pos (fun _ => rfl)]
    have hmul := dsGammaKappa_vertexCost_le_mul xC.1.toDigraph (xC.1.toMeasure xC.2)
      (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos))
      (fun v => Real.rpow_pos_of_pos (by positivity) (-((2 : ℝ) / 3)))
      (by norm_num : (0 : ℝ) < 2) hcV_hi (dsExists_balanced_five_thirds hn4 hpi)
    have hball_gam := ballGraph_gamma_balanced_degWeighted_le hn4 (d := 3) (by decide) hbi hball hpi
    dsimp only at hball_gam
    have hcap2 :
        vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
          (fun v => Real.rpow_pos_of_pos (by positivity) _) =
        vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)))
          (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
      simp only [vertexCostCapacities]; congr 1; funext v; congr 2; push_cast; ring
    rw [hcap2] at hmul
    have hexp : (1 : ℝ) - (2 : ℝ) / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 := by norm_num
    rw [hexp] at hball_gam
    have hball_gam' :
        gammaKappa xC.1.toDigraph (xC.1.toMeasure xC.2)
          (vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)))
            (fun v => Real.rpow_pos_of_pos (by positivity) _)) (5 / 3) ≤
          1048576 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := hball_gam
    linarith [hmul, hball_gam']
  have hE_le : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2 ≤
      7095 ^ 2 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2 ≤
        ∑ v : Fin x.1.n, ((xC.1.cVNum v : ℝ) / (xC.1.U : ℝ)) * (ℓ v) ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcV_lo v) (sq_nonneg _)
    have h2 : ∑ v : Fin x.1.n, ((xC.1.cVNum v : ℝ) / (xC.1.U : ℝ)) * (ℓ v) ^ 2 =
        ∑ v : Fin x.1.n, (((uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v : ℝ) /
          ((uOfCutData xC.1).toDegTwoThirdsCutData.U : ℝ)) * (ℓ v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => by rw [hcV_eq v, hU_eq]
    have hℓ_E' : ∑ v : Fin x.1.n, (((uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v : ℝ) /
        ((uOfCutData xC.1).toDegTwoThirdsCutData.U : ℝ)) * (ℓ v) ^ 2 ≤
        24 * xC.1.targetGamma xC.2 + 17 * xC.1.δ := hℓ_E
    have hdel_le1 : xC.1.δ ≤ 1 := by
      rw [(dsUnified_deltaEff_le_one x).2.2.2]; exact (dsUnified_deltaEff_le_one x).2.1
    have hn_ge1 : (1 : ℝ) ≤ (x.1.n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x.1.n)) (by norm_num)
    linarith [h1, h2, hℓ_E', hgam_le, hdel_le1, hn_ge1]
  have hjensen := degreeSepPotential_le_degWeighted_jensen (by omega : 1 ≤ x.1.n) Γ hℓ_nn
    (p := 2 / 3) (by norm_num) le_rfl
  dsimp only at hjensen
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have hsqrtE : Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) ≤
      7095 * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) := by
    calc Real.sqrt _ ≤ Real.sqrt (7095 ^ 2 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3)) := Real.sqrt_le_sqrt hE_le
      _ = 7095 * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
            Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 2; norm_num
  have hcast : min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) := by
    rw [← Nat.cast_min, ← Nat.cast_min]; exact_mod_cast hy3_le
  have hfac_nn : 0 ≤ D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg (le_of_lt hn_pos) _))
      (Real.sqrt_nonneg _)
  have hpot_le : degreeSepPotential Γ ℓ ≤
      7095 * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrtE hfac_nn
    have hpow_n : (x.1.n : ℝ) ^ ((1 : ℝ) / 6) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) =
        (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have hpow_D : ((2 : ℝ) / 3) / 2 = (1 : ℝ) / 3 := by norm_num
    have hrew : (7095 * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
        (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
        7095 * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
      rw [hpow_D]
      calc (7095 * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
            (D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))))
          = 7095 * D ^ ((1 : ℝ) / 3) *
              ((x.1.n : ℝ) ^ ((1 : ℝ) / 6) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2)) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
        _ = _ := by rw [hpow_n]
    have h1 : Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) *
        D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) =
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) *
          (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) := by ring
    linarith [hjensen, hmul, hrew, h1]
  have hconst : (3072 : ℝ) * (7095 * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
      21795840 * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
  have hℓ_bd' : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) ≤
      3072 * degreeSepPotential Γ ℓ := hℓ_bd
  linarith [hcast, hℓ_bd', hpot_le, hconst]

/-- **Corollary 2 (Unconditional 3D Mixed Ball–Sphere Graphs — ZERO `√(log m)`, ZERO `L`!)**:
on ANY 3D mixed ball–sphere graph (`IsMixedBallSphereGraph 3 Γ`, `4 ≤ n`, NO nesting bound `L`,
NO ply bound!), any output accepted by `tUnifiedDegreeSignBase` achieves balanced out-boundary size
`≤ 123288576 * D^{25/48} * n^{1/6} * √(log(8 D / n))`. -/
theorem dsUnified_accepts_mixedBallSphere3_zeroLogM (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hmix : IsMixedBallSphereGraph 3 Γ) :
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      123288576 * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
  dsimp only
  set S : Finset (Fin x.1.n) := Output.cutSet y
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  obtain ⟨_, _, _, _, ⟨y3, hy3_acc, hy3_le⟩⟩ := hacc
  set xC := x.toDegTwoThirdsCutInput
  have hpi := UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2
  obtain ⟨hU_eq, hcV_eq, hcap_eq⟩ := dsUnified_uOfCutData_degTwoThirds_eq x
  obtain ⟨ℓ, hℓ_nn, hℓ_E, hℓ_bd⟩ := (hy3_acc.2.2.2 Γ hbi hpi).2 hcap_eq.symm
  have hdeg_lt : ∀ v : Fin x.1.n, x.1.degOut v + 1 ≤ x.1.n := fun v => by
    rw [hdeg v]; exact dsSimpleGraph_deg_add_one_le Γ v
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) ≤ (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) := fun v => by
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).1
    rw [hdeg v] at h
    exact le_trans (le_of_eq (by congr 1; push_cast; ring)) h
  have hcV_hi : ∀ v : Fin x.1.n,
      (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) := fun v => by
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).2
    rw [hdeg v] at h
    exact le_trans h (le_of_eq (by congr 2; push_cast; ring))
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xC.1.cVNum v := fun v => by
    change 0 < 2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    have hK := x.1.K_ge_three
    have hq := (UnifiedVertexCutData.degTwoThirdsQ_bounds x.2.n_ge_two (x.1.degOut v)).1
    exact Nat.mul_pos (by omega) (by omega)
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hD_ge_n : (x.1.n : ℝ) ≤ D := by
    calc (x.1.n : ℝ) = ∑ _v : Fin x.1.n, (1 : ℝ) := by simp
      _ ≤ D := Finset.sum_le_sum fun v _ => by linarith [Nat.cast_nonneg (α := ℝ) (deg Γ v)]
  have hD_pos : 0 < D := lt_of_lt_of_le hn_pos hD_ge_n
  have hgam_le : xC.1.targetGamma xC.2 ≤ 67108864 * D ^ ((3 : ℝ) / 8) := by
    have htg : xC.1.targetGamma xC.2 =
        gammaKappa xC.1.toDigraph (xC.1.toMeasure xC.2) (xC.1.toCapacities xC.2) (5 / 3) := by
      unfold DirectedCutData.targetGamma
      change (if (5 : ℕ) = 0 then _ else _) = _
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      congr 1
    rw [htg, dsToCapacities_eq_vertexCost xC.1 xC.2 hcV_pos (fun _ => rfl)]
    have hmul := dsGammaKappa_vertexCost_le_mul xC.1.toDigraph (xC.1.toMeasure xC.2)
      (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xC.2.U_pos))
      (fun v => Real.rpow_pos_of_pos (by positivity) (-((2 : ℝ) / 3)))
      (by norm_num : (0 : ℝ) < 2) hcV_hi (dsExists_balanced_five_thirds hn4 hpi)
    have hmix_gam := mixedBallSphere_unconditional_gamma3_twoThirds_le hn4 hbi hmix hpi
    dsimp only at hmix_gam
    have hcap2 :
        vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)))
          (fun v => Real.rpow_pos_of_pos (by positivity) _) =
        vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3))
          (fun v => Real.rpow_pos_of_pos (by positivity) _) := by
      simp only [vertexCostCapacities]; congr 1; funext v; congr 2; ring
    rw [hcap2] at hmul
    have hmix_gam' :
        gammaKappa xC.1.toDigraph (xC.1.toMeasure xC.2)
          (vertexCostCapacities xC.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3))
            (fun v => Real.rpow_pos_of_pos (by positivity) _)) (5 / 3) ≤
          33554432 * D ^ ((3 : ℝ) / 8) := hmix_gam
    linarith [hmul, hmix_gam']
  have hE_le : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2 ≤
      40133 ^ 2 * D ^ ((3 : ℝ) / 8) := by
    have h1 : ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2 ≤
        ∑ v : Fin x.1.n, ((xC.1.cVNum v : ℝ) / (xC.1.U : ℝ)) * (ℓ v) ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcV_lo v) (sq_nonneg _)
    have h2 : ∑ v : Fin x.1.n, ((xC.1.cVNum v : ℝ) / (xC.1.U : ℝ)) * (ℓ v) ^ 2 =
        ∑ v : Fin x.1.n, (((uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v : ℝ) /
          ((uOfCutData xC.1).toDegTwoThirdsCutData.U : ℝ)) * (ℓ v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => by rw [hcV_eq v, hU_eq]
    have hℓ_E' : ∑ v : Fin x.1.n, (((uOfCutData xC.1).toDegTwoThirdsCutData.cVNum v : ℝ) /
        ((uOfCutData xC.1).toDegTwoThirdsCutData.U : ℝ)) * (ℓ v) ^ 2 ≤
        24 * xC.1.targetGamma xC.2 + 17 * xC.1.δ := hℓ_E
    have hdel_le1 : xC.1.δ ≤ 1 := by
      rw [(dsUnified_deltaEff_le_one x).2.2.2]; exact (dsUnified_deltaEff_le_one x).2.1
    have hD_ge1 : (1 : ℝ) ≤ D ^ ((3 : ℝ) / 8) :=
      Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ (x.1.n : ℝ) by exact_mod_cast (by omega : 1 ≤ x.1.n)])
        (by norm_num)
    linarith [h1, h2, hℓ_E', hgam_le, hdel_le1, hD_ge1]
  have hjensen := degreeSepPotential_le_degWeighted_jensen (by omega : 1 ≤ x.1.n) Γ hℓ_nn
    (p := 2 / 3) (by norm_num) le_rfl
  dsimp only at hjensen
  have hsqrtE : Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) ≤
      40133 * D ^ ((3 : ℝ) / 16) := by
    calc Real.sqrt _ ≤ Real.sqrt (40133 ^ 2 * D ^ ((3 : ℝ) / 8)) := Real.sqrt_le_sqrt hE_le
      _ = 40133 * D ^ ((3 : ℝ) / 16) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
            Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hD_pos)]
          congr 2; norm_num
  have hcast : min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) := by
    rw [← Nat.cast_min, ← Nat.cast_min]; exact_mod_cast hy3_le
  have hfac_nn : 0 ≤ D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hD_pos) _) (Real.rpow_nonneg (le_of_lt hn_pos) _))
      (Real.sqrt_nonneg _)
  have hpot_le : degreeSepPotential Γ ℓ ≤
      40133 * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrtE hfac_nn
    have hpow_D : D ^ ((3 : ℝ) / 16) * D ^ (((2 : ℝ) / 3) / 2) = D ^ ((25 : ℝ) / 48) := by
      rw [← Real.rpow_add hD_pos]; congr 1; norm_num
    have hpow_n : ((1 : ℝ) - 2 / 3) / 2 = (1 : ℝ) / 6 := by norm_num
    have hrew : (40133 * D ^ ((3 : ℝ) / 16)) *
        (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
        40133 * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by
      rw [hpow_n]
      calc (40133 * D ^ ((3 : ℝ) / 16)) *
            (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))))
          = 40133 * (D ^ ((3 : ℝ) / 16) * D ^ (((2 : ℝ) / 3) / 2)) *
              (x.1.n : ℝ) ^ ((1 : ℝ) / 6) * Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
        _ = _ := by rw [hpow_D]
    have h1 : Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) *
        D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
          Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) =
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-((2 : ℝ) / 3)) * (ℓ v) ^ 2) *
          (D ^ (((2 : ℝ) / 3) / 2) * (x.1.n : ℝ) ^ ((1 - (2 : ℝ) / 3) / 2) *
            Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) := by ring
    linarith [hjensen, hmul, hrew, h1]
  have hconst : (3072 : ℝ) * (40133 * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
      Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) =
      123288576 * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
        Real.sqrt (Real.log (8 * D / (x.1.n : ℝ))) := by ring
  have hℓ_bd' : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) ≤
      3072 * degreeSepPotential Γ ℓ := hℓ_bd
  linarith [hcast, hℓ_bd', hpot_le, hconst]

/-- **Corollary 3 (Arbitrary `H`-Induced-Minor-Free Graphs — Degree-Sensitive, ZERO `√(log m)`!)**:
on ANY `H`-induced-minor-free graph (`IsInducedMinorFree H Γ`, `4 ≤ n`) with maximum degree `≤ Δ`,
any output accepted by `tUnifiedDegreeSignBase` achieves balanced out-boundary size
`≤ 9437184000 * √(|V(H)| + |E(H)| + 1) * log(4 * max |V(H)| (max |E(H)| 2)) * √(log(2 Δ + 2)) * √D`
(ZERO `√(log m)` on bounded-degree graphs!). -/
theorem dsUnified_accepts_inducedMinorFree_degSens (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hfree : IsInducedMinorFree H Γ)
    {Δ : ℕ} (hΔ : ∀ v : Fin x.1.n, deg Γ v ≤ Δ) :
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    let logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
    min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      9437184000 * Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) * logM *
        Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * Real.sqrt D := by
  dsimp only
  set S : Finset (Fin x.1.n) := Output.cutSet y
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  set M_H : ℝ := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
  set logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hpi := UnifiedVertexCutData.toInvDegCutData_toMeasure x.2
  obtain ⟨hU_eq, hcV_eq, hcap_eq⟩ := dsUnified_uOfCutData_invDeg_eq x
  obtain ⟨ℓ, hℓ_nn, hℓ_E, hℓ_bd⟩ := (hy2_acc.2.2.2 Γ hbi hpi).1 hcap_eq.symm
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; have := dsSimpleGraph_deg_add_one_le Γ v; omega
  have hK_pos_r : (0 : ℝ) < (x.1.K : ℝ) := by have := x.1.K_ge_three; exact_mod_cast (by omega : 0 < x.1.K)
  have hcv_rew : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    unfold xB UnifiedVertexCutInput.toInvDegCutInput UnifiedVertexCutData.toInvDegCutData
    dsimp only; push_cast
    field_simp [ne_of_gt hK_pos_r]
  have hcV_lo : ∀ v : Fin x.1.n,
      1 / ((deg Γ v : ℝ) + 1) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hcv_rew v, ← hdeg v]; exact UnifiedVertexCutData.toInvDegCutData_cV_ge_exact x.2 v
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [hcv_rew v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK := x.1.K_ge_three
    have hn := x.2.n_ge_two
    exact Nat.mul_pos (by omega) (Nat.div_pos (by omega) (Nat.succ_pos _))
  have hpi4 : ∀ v : Fin x.1.n, (xB.1.toMeasure xB.2) v ≤ 1 / 4 := fun v => by
    change (x.1.toInvDegCutData.toMeasure xB.2) v ≤ 1 / 4
    rw [hpi v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
  have hdegC : ∀ v : Fin x.1.n, (deg Γ v : ℝ) * ((xB.1.cVNum v : ℝ) / (xB.1.U : ℝ)) ≤ 2 := fun v => by
    have h1 := mul_le_mul_of_nonneg_left (hcV_hi v) (Nat.cast_nonneg (α := ℝ) (deg Γ v))
    have h2 : (deg Γ v : ℝ) * (2 / ((deg Γ v : ℝ) + 1)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    exact h1.trans h2
  have hgam_le : xB.1.targetGamma xB.2 ≤ 160000 * (1536 * logM) ^ 2 * M_H := by
    have htg : xB.1.targetGamma xB.2 =
        gammaKappa xB.1.toDigraph (xB.1.toMeasure xB.2) (xB.1.toCapacities xB.2) (5 / 3) := by
      unfold DirectedCutData.targetGamma
      change (if (5 : ℕ) = 0 then _ else _) = _
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      congr 1
    rw [htg, dsToCapacities_eq_vertexCost xB.1 xB.2 hcV_pos (fun _ => rfl)]
    have h1 := inducedMinorFree_gamma_balanced_le hbi hfree (xB.1.toMeasure xB.2) hpi4
      (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xB.2.U_pos))
      (by norm_num : (0 : ℝ) < 2) hdegC
    have h1' :
        gammaKappa xB.1.toDigraph (xB.1.toMeasure xB.2)
          (vertexCostCapacities xB.1.toDigraph (fun v => (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ))
            (fun v => div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast xB.2.U_pos))) (5 / 3) ≤
          80000 * (1536 * logM) ^ 2 * M_H * 2 := h1
    linarith [h1']
  have hlogM_ge2 : (2 : ℝ) ≤ logM := by
    have h8 : (8 : ℝ) ≤ 4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
      have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have h28 : (2 : ℝ) < Real.log 8 := by
      have he3 : (Real.exp 1) ^ 2 < 8 := by
        have h := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos 1]
      have h1 : Real.log ((Real.exp 1) ^ 2) < Real.log 8 :=
        Real.log_lt_log (by positivity) he3
      rw [Real.log_pow, Real.log_exp] at h1
      push_cast at h1; linarith
    linarith [h28, Real.log_le_log (by norm_num) h8]
  have hMH_ge1 : (1 : ℝ) ≤ M_H := by
    dsimp only [M_H]; linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) H.edgeFinset.card]
  have hE_le : ∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2 ≤
      (3072000 * logM) ^ 2 * M_H := by
    have h1 : ∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2 ≤
        ∑ v : Fin x.1.n, ((xB.1.cVNum v : ℝ) / (xB.1.U : ℝ)) * (ℓ v) ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcV_lo v) (sq_nonneg _)
    have h2 : ∑ v : Fin x.1.n, ((xB.1.cVNum v : ℝ) / (xB.1.U : ℝ)) * (ℓ v) ^ 2 =
        ∑ v : Fin x.1.n, (((uOfCutData xB.1).toInvDegCutData.cVNum v : ℝ) /
          ((uOfCutData xB.1).toInvDegCutData.U : ℝ)) * (ℓ v) ^ 2 := by
      refine Finset.sum_congr rfl fun v _ => by rw [hcV_eq v, hU_eq]
    have hℓ_E' : ∑ v : Fin x.1.n, (((uOfCutData xB.1).toInvDegCutData.cVNum v : ℝ) /
        ((uOfCutData xB.1).toInvDegCutData.U : ℝ)) * (ℓ v) ^ 2 ≤
        24 * xB.1.targetGamma xB.2 + 17 * xB.1.δ := hℓ_E
    have hdel_le1 : xB.1.δ ≤ 1 := by
      rw [(dsUnified_deltaEff_le_one x).2.2.1]; exact (dsUnified_deltaEff_le_one x).2.1
    have hlogM2_M : (4 : ℝ) ≤ logM ^ 2 * M_H := by nlinarith [hlogM_ge2, hMH_ge1]
    have h25 : 24 * (160000 * (1536 * logM) ^ 2 * M_H) + 17 ≤ (3072000 * logM) ^ 2 * M_H := by
      nlinarith [hlogM2_M]
    linarith [h1, h2, hℓ_E', hgam_le, hdel_le1, h25]
  -- Bound `degreeSepPotential Γ ℓ ≤ √(log(2 Δ + 2)) * ∑ ℓ ≤ √(log(2 Δ + 2)) * √E * √D`.
  have hpot_deg : degreeSepPotential Γ ℓ ≤
      Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * ∑ v : Fin x.1.n, ℓ v := by
    rw [Finset.mul_sum]
    unfold degreeSepPotential
    refine Finset.sum_le_sum fun v _ => ?_
    refine (min_le_right _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hℓ_nn v)
    apply Real.sqrt_le_sqrt
    have hdl : (degLe Γ ℓ v : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast (degLe_le_deg Γ ℓ v).trans (hΔ v)
    exact Real.log_le_log (by positivity) (by linarith)
  have hsum_cs : ∑ v : Fin x.1.n, ℓ v ≤
      Real.sqrt (∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2) * Real.sqrt D := by
    let a : Fin x.1.n → ℝ := fun v => (1 / Real.sqrt ((deg Γ v : ℝ) + 1)) * ℓ v
    let b : Fin x.1.n → ℝ := fun v => Real.sqrt ((deg Γ v : ℝ) + 1)
    have hfact : ∀ v : Fin x.1.n, ℓ v = a v * b v := fun v => by
      have hp : (0 : ℝ) < Real.sqrt ((deg Γ v : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      dsimp only [a, b]; field_simp [ne_of_gt hp]
    have ha2 : ∀ v : Fin x.1.n, (a v) ^ 2 = (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2 := fun v => by
      dsimp only [a]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hb2 : ∀ v : Fin x.1.n, (b v) ^ 2 = (deg Γ v : ℝ) + 1 := fun v =>
      Real.sq_sqrt (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin x.1.n)) a b
    have hsum_a : ∑ v : Fin x.1.n, (a v) ^ 2 =
        ∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2 :=
      Finset.sum_congr rfl fun v _ => ha2 v
    have hsum_b : ∑ v : Fin x.1.n, (b v) ^ 2 = D := Finset.sum_congr rfl fun v _ => hb2 v
    have hsum_ab : ∑ v : Fin x.1.n, a v * b v = ∑ v : Fin x.1.n, ℓ v :=
      Finset.sum_congr rfl fun v _ => (hfact v).symm
    rw [hsum_a, hsum_b, hsum_ab] at hcs
    have hlhs_nn : 0 ≤ ∑ v : Fin x.1.n, ℓ v := Finset.sum_nonneg fun v _ => hℓ_nn v
    have hE_nn : 0 ≤ ∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (sq_nonneg _)
    calc ∑ v : Fin x.1.n, ℓ v = Real.sqrt ((∑ v : Fin x.1.n, ℓ v) ^ 2) := (Real.sqrt_sq hlhs_nn).symm
      _ ≤ Real.sqrt ((∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2) * D) :=
          Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2) * Real.sqrt D :=
          Real.sqrt_mul hE_nn D
  have hsqrtE : Real.sqrt (∑ v : Fin x.1.n, (1 / ((deg Γ v : ℝ) + 1)) * (ℓ v) ^ 2) ≤
      3072000 * logM * Real.sqrt M_H := by
    calc Real.sqrt _ ≤ Real.sqrt ((3072000 * logM) ^ 2 * M_H) := Real.sqrt_le_sqrt hE_le
      _ = 3072000 * logM * Real.sqrt M_H := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hlogM_ge2])]
  have hcast : min ((x.1.toDigraph.outBoundary S).card : ℝ)
        ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    rw [← Nat.cast_min, ← Nat.cast_min]; exact_mod_cast hy2_le
  have hsum_bd : ∑ v : Fin x.1.n, ℓ v ≤ 3072000 * logM * Real.sqrt M_H * Real.sqrt D :=
    hsum_cs.trans (mul_le_mul_of_nonneg_right hsqrtE (Real.sqrt_nonneg _))
  have hpot_bd : degreeSepPotential Γ ℓ ≤
      3072000 * Real.sqrt M_H * logM * Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * Real.sqrt D := by
    have h1 := hpot_deg.trans (mul_le_mul_of_nonneg_left hsum_bd (Real.sqrt_nonneg _))
    linarith [h1]
  have hconst : (3072 : ℝ) * (3072000 * Real.sqrt M_H * logM *
      Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * Real.sqrt D) =
      9437184000 * Real.sqrt M_H * logM *
        Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * Real.sqrt D := by ring
  have hℓ_bd' : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) ≤
      3072 * degreeSepPotential Γ ℓ := hℓ_bd
  linarith [hcast, hℓ_bd', hpot_bd, hconst]

/-- **Compiled Parameter-Free Genuine `Õ(n + m)` Word-RAM Degree-Sensitive Spectral Cut
(`tSpectralDegreeSignCut`)**:
takes ONLY `(n, m, U, delta, tail, head)` (NO capacities, NO graph parameters `h, d, Δ, L`), runs in
genuine `Õ(n + m)` Monte Carlo Word-RAM time with failure probability `≤ 1 / R^a`, and returns a
constant-fraction balanced vertex cut `S = Output.cutSet y`
(`3 * n ≤ 167772160 * min S.card Sᶜ.card`) simultaneously achieving (with **ZERO `√(log m)`**!):
1. **3D ball graphs (`IsBallGraph 3 Γ`, `4 ≤ n`):**
   `min |∂⁺ S| |∂⁺ Sᶜ| ≤ 21795840 · D^{1/3} · n^{1/3} · √(log(8 D / n))`
2. **Unconditional 3D mixed ball–sphere graphs (`IsMixedBallSphereGraph 3 Γ`, `4 ≤ n`, ZERO `L`!):**
   `min |∂⁺ S| |∂⁺ Sᶜ| ≤ 123288576 · D^{25/48} · n^{1/6} · √(log(8 D / n))`
3. **Arbitrary `H`-induced-minor-free graphs (`IsInducedMinorFree H Γ`, `4 ≤ n`, max degree `≤ Δ`):**
   `min |∂⁺ S| |∂⁺ Sᶜ| ≤ 9437184000 · √(|V(H)| + |E(H)| + 1) · log(4 max(|V(H)|, |E(H)|, 2)) · √(log(2 Δ + 2)) · √D`
where `D = ∑ v, (deg Γ v + 1) = 2 m_undir + n`. -/
theorem tSpectralDegreeSignCut (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      let S : Finset (Fin x.1.n) := Output.cutSet y
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDegreeSignDual x y ∧
      y.2.2.1.length = x.1.n ∧
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        (IsBallGraph 3 Γ →
          min ((x.1.toDigraph.outBoundary S).card : ℝ)
              ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
            21795840 * D ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) ∧
        (IsMixedBallSphereGraph 3 Γ →
          min ((x.1.toDigraph.outBoundary S).card : ℝ)
              ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
            123288576 * D ^ ((25 : ℝ) / 48) * (x.1.n : ℝ) ^ ((1 : ℝ) / 6) *
              Real.sqrt (Real.log (8 * D / (x.1.n : ℝ)))) ∧
        (∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          ∀ {Δ : ℕ}, (∀ v : Fin x.1.n, deg Γ v ≤ Δ) →
          min ((x.1.toDigraph.outBoundary S).card : ℝ)
              ((x.1.toDigraph.outBoundary Sᶜ).card : ℝ) ≤
            9437184000 * Real.sqrt ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) *
              Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2)) *
              Real.sqrt (Real.log (2 * (Δ : ℝ) + 2)) * Real.sqrt D))) a :=
  (tUnifiedDegreeSignBase a).mono fun x y hacc =>
    ⟨hacc, hacc.1, hacc.2.1, fun hn4 {_Γ} hbi hdeg =>
      ⟨fun hball => dsUnified_accepts_ballGraph3_zeroLogM x y hacc hn4 hbi hdeg hball,
       fun hmix => dsUnified_accepts_mixedBallSphere3_zeroLogM x y hacc hn4 hbi hdeg hmix,
       fun {_h} {_H} _ hfree {_Δ} hΔ =>
         dsUnified_accepts_inducedMinorFree_degSens x y hacc hn4 hbi hdeg hfree hΔ⟩⟩

end BlockFlow.Word.DirectedSpectral
