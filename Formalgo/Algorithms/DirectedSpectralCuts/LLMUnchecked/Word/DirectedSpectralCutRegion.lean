import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SpectralSolveRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundRegion

set_option linter.all false

/-!
# Compiled Word-RAM Theorem 2 (`TDirectedSpectralCut`, `DirectedSpectralCutRegion.lean`)

End-to-end almost-linear `Õ(n + m)` Monte Carlo Word-RAM algorithm for Directed Spectral Cuts
(Spalding-Jamieson, Theorem 2), composing:

1. **Stream Parser (`parseDirectedCutRegion`)**: decodes `Formalgo.Code.encode d.sections` into
   `DirectedCutFlat` in `O(n + m + 1)` steps.
2. **Capacity-Preserving Spectral Lift (`cutToSpectralFlatKeepRegion`) & Computable Caps
   (`dcComputeCapsRegion`)**: lifts `DirectedCutFlat` to `(cutToSpectral d).toFlat` (constant
   accuracy `ε = 1/2`, `δ_solve ≤ δ² / (M_{c/π} · Ξ_π(Γ_c))`) and computes exact polylogarithmic
   caps `solveTapeCap`, `kMax`, `MMax`, `RMax`, `roundTapeCap`.
3. **Disjoint 0/1 Tape Slicing**: slices `xs` into disjoint `0/1` slices `xs1` (length
   `solveTapeCap`) and `xs2` (length `roundTapeCap`), bounding `inputMetric xs1 ≤ solveTapeCap + 2`
   unconditionally on all tapes.
4. **Spectral Solver (`spectralSolveCoreRegion (a + 1)`)**: computes a `512 · effKappa`-balanced
   rational embedding `ySolve` in `Õ(n + m)` word-RAM time with risk `≤ 1 / R_S ^ (a + 1)`.
5. **`O(n · k)` Exact Integer Verifier + `RoundCoreFlat` Builder (`dcVerifyAndRoundRegion`)**:
   checks `ySolve.1 = 1`, `1 ≤ embedDen ≤ MMax`, `1 ≤ k ≤ kMax`, `ySolve.2.2.2.length = n * k`,
   `embedMax ≤ MMax`, exact integer centering (`∑ piNum · p = ∑ piNum · q`), nonzero norm, and
   exact integer balance (`kapDen · piTotal · vSq(v) ≤ kapNum · totSq`). On pass, constructs a
   provably valid `RoundCoreData` with `I.k ≤ kMax`, `I.R ≤ RMax`, and calls
   `roundCoreRegion (a + 1)` on `(I.toFlat, xs2)` (returning `(0, 1, [], [])` on fail).
6. **Main Theorem (`tDirectedSpectralCut (a : ℕ) : TDirectedSpectralCut a`)**: combines the
   two-stage independent failure probability union bound (`≤ 1 / R^(a+1) + 1 / R^(a+1) ≤ 1 / R^a`),
   `cutToSpectral_round_accepts`, and `solvesNearLinearMC_of_region`.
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
open BlockFlow.Word.Exit.Pass
open BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Program.RefineRegion.StageBounds
open BlockFlow.Word.Applications.Multi

/-! ## 1. Primitive Arithmetic, `inputMetric`, and Two-Stage Probability Helpers -/

private def dcMax (a b : ℕ) : ℕ := if a ≤ b then b else a
private def dcMin (a b : ℕ) : ℕ := if a ≤ b then a else b
private def dcAbsDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private theorem dcMax_eq (a b : ℕ) : dcMax a b = max a b := by
  unfold dcMax; split_ifs <;> omega

private theorem dcMin_eq (a b : ℕ) : dcMin a b = min a b := by
  unfold dcMin; split_ifs <;> omega

private theorem dcAbsDiff_sq_real (a b : ℕ) :
    ((dcAbsDiff a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold dcAbsDiff
  split_ifs with h
  · rw [Nat.cast_sub h]; ring
  · rw [Nat.cast_sub (by omega)]

private theorem dcLog2_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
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

private theorem dcClog_le_poly {C d R : ℕ} (x : ℕ) (hx : x ≤ C * R ^ d) :
    Nat.clog 2 x + 1 ≤ (C.log2 + 2) + d * Nat.clog 2 R := by
  have h1 : C ≤ 2 ^ (Nat.log 2 C + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : R ≤ 2 ^ Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hpow : x ≤ 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
    calc x ≤ C * R ^ d := hx
      _ ≤ 2 ^ (Nat.log 2 C + 1) * (2 ^ Nat.clog 2 R) ^ d :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d)
      _ = 2 ^ ((Nat.log 2 C + 1) + d * Nat.clog 2 R) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have hc := Nat.clog_le_of_le_pow hpow
  rw [Nat.log2_eq_log_two]; omega

private theorem dcFoldl_range_sum_eq (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    rfl

private theorem dcFoldl_range_max_le (n B : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => max acc (f i)) 0 ≤ B ↔ ∀ i < n, f i ≤ B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, max_le_iff, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

private theorem list_mem_le_inputMetric_pair {xs : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ xs) :
    p.1 ≤ inputMetric xs ∧ p.2 ≤ inputMetric xs := by
  rw [inputMetric_le_of_measure]
  change p.1 ≤ max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2 ∧
    p.2 ≤ max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2
  have haux : ∀ (ys : List (ℕ × ℕ)) (z : ℕ × ℕ),
      z.2 ≤ (ys.foldl (fun z (q : ℕ × ℕ) => RawMetricPlan.merge z (2, max q.1 q.2)) z).2 ∧
      ∀ q ∈ ys, max q.1 q.2 ≤
        (ys.foldl (fun z (q : ℕ × ℕ) => RawMetricPlan.merge z (2, max q.1 q.2)) z).2 := by
    intro ys
    induction ys with
    | nil => intro z; simp
    | cons a rest ih =>
      intro z
      simp only [List.foldl_cons]
      have hrec := ih (RawMetricPlan.merge z (2, max a.1 a.2))
      have hz : z.2 ≤ (RawMetricPlan.merge z (2, max a.1 a.2)).2 := by
        simp only [RawMetricPlan.merge]; exact le_max_left _ _
      have ha : max a.1 a.2 ≤ (RawMetricPlan.merge z (2, max a.1 a.2)).2 := by
        simp only [RawMetricPlan.merge]; exact le_max_right _ _
      refine ⟨hz.trans hrec.1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact ha.trans hrec.1
      · exact hrec.2 q hrest
  have hm := (haux xs (1, xs.length)).2 p hp
  have hle : max p.1 p.2 ≤
      max (RawMetricPlan.listStats xs).1 (RawMetricPlan.listStats xs).2 := by
    unfold RawMetricPlan.listStats RawMetricPlan.rowStats
    exact hm.trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

private theorem output_mem_le_inputMetric (y : Output) :
    y.2.1 ≤ inputMetric y ∧
    ∀ p ∈ y.2.2.2, p.1 ≤ inputMetric y ∧ p.2 ≤ inputMetric y := by
  rcases y with ⟨flag, den, l1, l2⟩
  refine ⟨?_, ?_⟩
  · have h1 := inputMetric_snd_le flag (den, l1, l2)
    have h2 := inputMetric_fst_le den (l1, l2)
    rw [inputMetric_nat] at h2
    exact (le_max_right 1 den).trans (h2.trans h1)
  · intro p hp
    have h1 := list_mem_le_inputMetric_pair hp
    have h2 := inputMetric_snd_le l1 l2
    have h3 := inputMetric_snd_le den (l1, l2)
    have h4 := inputMetric_snd_le flag (den, l1, l2)
    have hle := (h2.trans h3).trans h4
    exact ⟨h1.1.trans hle, h1.2.trans hle⟩

private theorem inputMetric_cutToSpectral_toFlat_le (d : DirectedCutData) (h : d.Valid) :
    inputMetric (DirectedSpectralData.toFlat (cutToSpectral d)) ≤ 25 * (cutToSpectral d).R ^ 2 := by
  set dS := cutToSpectral d
  have hS : dS.Valid := cutToSpectral_valid h
  have hR4 : 4 ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hR1 : 1 ≤ dS.R := by omega
  have h1sq : 1 ≤ dS.R ^ 2 := Nat.one_le_pow 2 dS.R hR1
  have hnR : dS.n ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hmR : dS.m ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hUR : dS.U ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hR_le_sq : dS.R ≤ dS.R ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) dS.R
  have hU2_le : dS.U ^ 2 ≤ dS.R ^ 2 := Nat.pow_le_pow_left hUR 2
  have hmeta : inputMetric (DirectedSpectralData.toFlat dS).1 ≤ 10 * dS.R ^ 2 := by
    have hnat : ∀ a : ℕ, a ≤ dS.R ^ 2 → inputMetric a ≤ dS.R ^ 2 := fun a ha => by
      rw [inputMetric_nat]; exact max_le h1sq ha
    have h1 : inputMetric dS.n ≤ dS.R ^ 2 := hnat _ (hnR.trans hR_le_sq)
    have h2 : inputMetric dS.m ≤ dS.R ^ 2 := hnat _ (hmR.trans hR_le_sq)
    have h3 : inputMetric dS.U ≤ dS.R ^ 2 := hnat _ (hUR.trans hR_le_sq)
    have h4 : inputMetric dS.eps ≤ dS.R ^ 2 := hnat _ ((hS.eps_le.trans hUR).trans hR_le_sq)
    have h5 : inputMetric dS.delta ≤ dS.R ^ 2 := hnat _ ((hS.delta_le.trans hUR).trans hR_le_sq)
    have h6 : inputMetric dS.kappaNum ≤ dS.R ^ 2 := hnat _ (hS.kappaNum_le.trans hU2_le)
    have h7 : inputMetric dS.kappaDen ≤ dS.R ^ 2 := hnat _ ((hS.kappaDen_le.trans hUR).trans hR_le_sq)
    dsimp only [DirectedSpectralData.toFlat]
    have p1 := inputMetric_prod_le dS.n (dS.m, dS.U, dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p2 := inputMetric_prod_le dS.m (dS.U, dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p3 := inputMetric_prod_le dS.U (dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p4 := inputMetric_prod_le dS.eps (dS.delta, dS.kappaNum, dS.kappaDen)
    have p5 := inputMetric_prod_le dS.delta (dS.kappaNum, dS.kappaDen)
    have p6 := inputMetric_prod_le dS.kappaNum dS.kappaDen
    omega
  have harr : inputMetric (DirectedSpectralData.toFlat dS).2 ≤ 15 * dS.R ^ 2 := by
    have htail : inputMetric (List.ofFn fun e : Fin dS.m => (dS.tail e).val) ≤ 3 * dS.R ^ 2 := by
      have := inputMetric_list_nat_le (List.ofFn fun e : Fin dS.m => (dS.tail e).val) (dS.R ^ 2)
        (fun a ha => by
          rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
          exact (le_of_lt (dS.tail e).isLt).trans (hnR.trans hR_le_sq))
      simp only [List.length_ofFn] at this; omega
    have hhead : inputMetric (List.ofFn fun e : Fin dS.m => (dS.head e).val) ≤ 3 * dS.R ^ 2 := by
      have := inputMetric_list_nat_le (List.ofFn fun e : Fin dS.m => (dS.head e).val) (dS.R ^ 2)
        (fun a ha => by
          rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
          exact (le_of_lt (dS.head e).isLt).trans (hnR.trans hR_le_sq))
      simp only [List.length_ofFn] at this; omega
    have hcE : inputMetric (List.ofFn dS.cENum) ≤ 3 * dS.R ^ 2 := by
      have := inputMetric_list_nat_le (List.ofFn dS.cENum) (dS.R ^ 2)
        (fun a ha => by
          rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
          exact (hS.cE_le e).trans hU2_le)
      simp only [List.length_ofFn] at this; omega
    have hpi : inputMetric (List.ofFn dS.piNum) ≤ 3 * dS.R ^ 2 := by
      have := inputMetric_list_nat_le (List.ofFn dS.piNum) (dS.R ^ 2)
        (fun a ha => by
          rw [List.mem_ofFn] at ha; rcases ha with ⟨v, rfl⟩
          exact (hS.pi_le v).trans hU2_le)
      simp only [List.length_ofFn] at this; omega
    have hcV : inputMetric (List.ofFn dS.cVNum) ≤ 3 * dS.R ^ 2 := by
      have := inputMetric_list_nat_le (List.ofFn dS.cVNum) (dS.R ^ 2)
        (fun a ha => by
          rw [List.mem_ofFn] at ha; rcases ha with ⟨v, rfl⟩
          exact (hS.cV_le v).trans hU2_le)
      simp only [List.length_ofFn] at this; omega
    dsimp only [DirectedSpectralData.toFlat]
    have p1 := inputMetric_prod_le (List.ofFn fun e : Fin dS.m => (dS.tail e).val)
      (List.ofFn fun e : Fin dS.m => (dS.head e).val, List.ofFn dS.cENum,
        List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p2 := inputMetric_prod_le (List.ofFn fun e : Fin dS.m => (dS.head e).val)
      (List.ofFn dS.cENum, List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p3 := inputMetric_prod_le (List.ofFn dS.cENum) (List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p4 := inputMetric_prod_le (List.ofFn dS.piNum) (List.ofFn dS.cVNum)
    omega
  have hp := inputMetric_prod_le (DirectedSpectralData.toFlat dS).1 (DirectedSpectralData.toFlat dS).2
  change inputMetric ((DirectedSpectralData.toFlat dS).1, (DirectedSpectralData.toFlat dS).2) ≤ _
  omega

private theorem dc_tapeFraction_real_eq (n : ℕ) (event : List Bool → Prop)
    [DecidablePred fun bits : Fin n → Fin 2 => event ((List.ofFn bits).map finTwoEquiv)] :
    (tapeFraction n event : ℝ) =
      ((Finset.univ.filter fun bits : Fin n → Fin 2 =>
        event ((List.ofFn bits).map finTwoEquiv)).card : ℝ) / (2 : ℝ) ^ n := by
  unfold tapeFraction
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  congr 3
  ext bits
  simp

/-- Two-stage adaptive independent-slice union bound for `tapeFraction`:
if `bad1` fails with probability `≤ p1` on the first `L1` bits, and for every `bs1` off `bad1`,
`bad2 bs1` fails with probability `≤ p2` on the next `L2` bits, then `bad1 ∨ bad2` on `N ≥ L1 + L2`
bits fails with probability `≤ p1 + p2`. -/
private theorem tapeFraction_two_stage_le (L1 L2 N : ℕ) (hN : L1 + L2 ≤ N)
    (bad1 : List Bool → Prop) (bad2 : List Bool → List Bool → Prop)
    {p1 p2 : ℝ} (hp2_nn : 0 ≤ p2) (hp1 : (tapeFraction L1 bad1 : ℝ) ≤ p1)
    (hp2 : ∀ bs1 : List Bool, bs1.length = L1 → ¬ bad1 bs1 →
      (tapeFraction L2 (bad2 bs1) : ℝ) ≤ p2) :
    (tapeFraction N (fun bs => bad1 (bs.take L1) ∨ bad2 (bs.take L1) ((bs.drop L1).take L2)) : ℝ) ≤
      p1 + p2 := by
  classical
  let bits : ∀ {k : ℕ}, (Fin k → Fin 2) → List Bool :=
    fun f => (List.ofFn f).map finTwoEquiv
  let R := N - (L1 + L2)
  let e : (Fin N → Fin 2) ≃ (Fin L1 → Fin 2) × (Fin L2 → Fin 2) × (Fin R → Fin 2) :=
    { toFun := fun f =>
        (fun i => f ⟨i.val, by omega⟩,
         fun j => f ⟨L1 + j.val, by omega⟩,
         fun k => f ⟨L1 + L2 + k.val, by omega⟩)
      invFun := fun g i =>
        if h1 : i.val < L1 then g.1 ⟨i.val, h1⟩
        else if h2 : i.val < L1 + L2 then g.2.1 ⟨i.val - L1, by omega⟩
        else g.2.2 ⟨i.val - (L1 + L2), by omega⟩
      left_inv := fun f => by
        funext i
        by_cases h1 : i.val < L1
        · simp [h1]
        · by_cases h2 : i.val < L1 + L2
          · simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨g1, g2, g3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.isLt]
        · funext j
          have h1 : ¬ L1 + j.val < L1 := by omega
          have h2 : L1 + j.val < L1 + L2 := by omega
          simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
        · funext k
          have h1 : ¬ L1 + L2 + k.val < L1 := by omega
          have h2 : ¬ L1 + L2 + k.val < L1 + L2 := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have htake : ∀ f : Fin N → Fin 2, (bits f).take L1 = bits (e f).1 := by
    intro f
    apply List.ext_getElem (by simp [bits]; omega)
    intro i hi1 hi2
    have hi : i < L1 := by simpa [bits] using hi2
    simp [bits, e, hi]
  have hdrop : ∀ f : Fin N → Fin 2, ((bits f).drop L1).take L2 = bits (e f).2.1 := by
    intro f
    apply List.ext_getElem (by simp [bits]; omega)
    intro i hi1 hi2
    have hi : i < L2 := by simpa [bits] using hi2
    simp [bits, e, hi]
  have hcard_eq :
      (Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card =
      ((Finset.univ : Finset (Fin L1 → Fin 2)).sum fun g1 =>
        (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card) * 2 ^ R := by
    let S := Finset.univ.filter fun p : (Fin L1 → Fin 2) × (Fin L2 → Fin 2) × (Fin R → Fin 2) =>
      bad1 (bits p.1) ∨ bad2 (bits p.1) (bits p.2.1)
    have hbij : (Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card =
        S.card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf ⊢
        rwa [htake f, hdrop f] at hf
      · intro f1 _ f2 _ heq; exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        rw [htake (e.symm p), hdrop (e.symm p), e.apply_symm_apply p]
        exact hp
    rw [hbij]
    have hS : S.card = ∑ g1 : Fin L1 → Fin 2, ∑ g2 : Fin L2 → Fin 2, ∑ _g3 : Fin R → Fin 2,
        if bad1 (bits g1) ∨ bad2 (bits g1) (bits g2) then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun g1 _ => Fintype.sum_prod_type _
    rw [hS]
    have hinner : ∀ g1 : Fin L1 → Fin 2,
        ∑ g2 : Fin L2 → Fin 2, ∑ _g3 : Fin R → Fin 2,
          (if bad1 (bits g1) ∨ bad2 (bits g1) (bits g2) then (1 : ℕ) else 0) =
        (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card * 2 ^ R := by
      intro g1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.card_filter]
      exact Nat.mul_comm _ _
    simp_rw [hinner, ← Finset.sum_mul]
  have h2L1 : (0 : ℝ) < (2 : ℝ) ^ L1 := by positivity
  have h2L2 : (0 : ℝ) < (2 : ℝ) ^ L2 := by positivity
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ L1 * (2 : ℝ) ^ L2 * (2 : ℝ) ^ R := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hterm : ∀ g1 : Fin L1 → Fin 2,
      ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤
        (if bad1 (bits g1) then (2 : ℝ) ^ L2 else 0) + p2 * (2 : ℝ) ^ L2 := by
    intro g1
    by_cases h1 : bad1 (bits g1)
    · rw [if_pos h1]
      have hc : (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card ≤ 2 ^ L2 := by
        calc _ ≤ (Finset.univ : Finset (Fin L2 → Fin 2)).card := Finset.card_le_univ _
          _ = 2 ^ L2 := by simp [Fintype.card_fun, Fintype.card_fin]
      have hcR : ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤ (2 : ℝ) ^ L2 := by
        exact_mod_cast hc
      have hp2m : 0 ≤ p2 * (2 : ℝ) ^ L2 := mul_nonneg hp2_nn (le_of_lt h2L2)
      linarith only [hcR, hp2m]
    · rw [if_neg h1, zero_add]
      have hp2' := hp2 (bits g1) (by simp [bits]) h1
      rw [dc_tapeFraction_real_eq] at hp2'
      have hsub : (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card =
          (Finset.univ.filter fun g2 : Fin L2 → Fin 2 => bad2 (bits g1) (bits g2)).card := by
        congr 1; ext g2; simp [h1]
      rw [hsub]
      exact (div_le_iff₀ h2L2).mp hp2'
  have hbad1_card : ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) ≤
      p1 * (2 : ℝ) ^ L1 := by
    rw [dc_tapeFraction_real_eq] at hp1
    exact (div_le_iff₀ h2L1).mp hp1
  have hsum_le : ∑ g1 : Fin L1 → Fin 2,
      ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤
      (p1 + p2) * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) := by
    have h1 := Finset.sum_le_sum fun g1 (_ : g1 ∈ Finset.univ) => hterm g1
    rw [Finset.sum_add_distrib] at h1
    have hA : ∑ g1 : Fin L1 → Fin 2, (if bad1 (bits g1) then (2 : ℝ) ^ L2 else 0) =
        ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) * (2 : ℝ) ^ L2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ _g1 : Fin L1 → Fin 2, p2 * (2 : ℝ) ^ L2 =
        p2 * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hA_le : ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) *
        (2 : ℝ) ^ L2 ≤ p1 * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) :=
      (mul_le_mul_of_nonneg_right hbad1_card (le_of_lt h2L2)).trans_eq (by ring)
    linarith only [h1, hA, hB, hA_le]
  rw [dc_tapeFraction_real_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  change ((Finset.univ.filter fun f : Fin N → Fin 2 =>
      bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card : ℝ) ≤ _
  rw [hcard_eq, h2N]
  push_cast
  exact (mul_le_mul_of_nonneg_right hsum_le (le_of_lt h2R)).trans_eq (by ring)

/-! ## 2. Stream Parser `parseDirectedCutRegion` (`List ℕ → DirectedCutFlat`) -/

private abbrev CutHdr := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev CutParseState := CutHdr × List ℕ

private def dcExtractHdr (raw : List ℕ) : CutParseState :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let U := raw.getD 5 0
  let delta := raw.getD 6 0
  let kapN := raw.getD 7 0
  let kapD := raw.getD 8 0
  let off2 := 10 + 4 * m
  ((n, m, U, delta, kapN, kapD, off2), raw)

private def dcTailWord (s : CutParseState) (e : ℕ) : ℕ := s.2.getD (10 + 4 * e + 1) 0
private def dcHeadWord (s : CutParseState) (e : ℕ) : ℕ := s.2.getD (10 + 4 * e + 2) 0
private def dcCEWord (s : CutParseState) (e : ℕ) : ℕ := s.2.getD (10 + 4 * e + 3) 0
private def dcPiWord (s : CutParseState) (v : ℕ) : ℕ :=
  s.2.getD (s.1.2.2.2.2.2.2 + 1 + 3 * v + 1) 0
private def dcCVWord (s : CutParseState) (v : ℕ) : ℕ :=
  s.2.getD (s.1.2.2.2.2.2.2 + 1 + 3 * v + 2) 0

private def dcArcWork (s : CutParseState) : ℕ := 3 * s.1.2.1 + 4
private def dcVertWork (s : CutParseState) : ℕ := 3 * s.1.1 + 4
private instance : Growth dcArcWork := by unfold dcArcWork; infer_instance
private instance : Growth dcVertWork := by unfold dcVertWork; infer_instance

private noncomputable def dcTailReg :
    VerifiedRegion (fun s : CutParseState => (s, (List.range s.1.2.1).map (dcTailWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : CutParseState => s.1.2.1) dcTailWord,
    dcArcWork, fill_cost (fun s : CutParseState => s.1.2.1) dcTailWord)

private noncomputable def dcHeadReg :
    VerifiedRegion (fun s : CutParseState => (s, (List.range s.1.2.1).map (dcHeadWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : CutParseState => s.1.2.1) dcHeadWord,
    dcArcWork, fill_cost (fun s : CutParseState => s.1.2.1) dcHeadWord)

private noncomputable def dcCEReg :
    VerifiedRegion (fun s : CutParseState => (s, (List.range s.1.2.1).map (dcCEWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : CutParseState => s.1.2.1) dcCEWord,
    dcArcWork, fill_cost (fun s : CutParseState => s.1.2.1) dcCEWord)

private noncomputable def dcPiReg :
    VerifiedRegion (fun s : CutParseState => (s, (List.range s.1.1).map (dcPiWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : CutParseState => s.1.1) dcPiWord,
    dcVertWork, fill_cost (fun s : CutParseState => s.1.1) dcPiWord)

private noncomputable def dcCVReg :
    VerifiedRegion (fun s : CutParseState => (s, (List.range s.1.1).map (dcCVWord s))) :=
  verified_bounded(Algorithm.fillRows (fun s : CutParseState => s.1.1) dcCVWord,
    dcVertWork, fill_cost (fun s : CutParseState => s.1.1) dcCVWord)

/-- Compiled `O(n + m + 1)` stream parser matching `parseDirectedCut`. -/
noncomputable def parseDirectedCutRegion : VerifiedRegion parseDirectedCut :=
  (verified_moving_action(dcExtractHdr)
    |>.thenDo dcTailReg
    |>.thenDo (dcHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (CutParseState × List ℕ) × List ℕ => (z.1.1, (z.2, z.1.2))))
    |>.thenDo (dcCEReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (CutParseState × List ℕ) × (List ℕ × List ℕ) => (z.1.1, (z.2.1, z.2.2, z.1.2))))
    |>.thenDo (dcPiReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (CutParseState × List ℕ) × (List ℕ × List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))
    |>.thenDo (dcCVReg.first (List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (CutParseState × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) =>
        let h := z.1.1.1; let cV := z.1.2
        let tail := z.2.1; let head := z.2.2.1; let cE := z.2.2.2.1; let piN := z.2.2.2.2
        (((h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1),
          (tail, head, cE, piN, cV)) : DirectedCutFlat))))
    |>.congr (fun _ => rfl)

theorem parseDirectedCutRegion_cost (raw : List ℕ) :
    parseDirectedCutRegion.plan.cost raw ≤ 6 * raw.getD 3 0 + 9 * raw.getD 4 0 + 30 := by
  dsimp only [parseDirectedCutRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((1 + (3 * raw.getD 4 0 + 4)) + (3 * raw.getD 4 0 + 4)) + 1) +
    (3 * raw.getD 4 0 + 4)) + 1) + (3 * raw.getD 3 0 + 4)) + 1) +
    (3 * raw.getD 3 0 + 4)) + 1) ≤ _
  omega

/-! ## 3. Spectral Lift (`cutToSpectralFlatKeepRegion`), Caps, and Disjoint Bit Slicing -/

/-- Flat RAM lift matching `(cutToSpectral d).toFlat`. -/
def cutToSpectralFlat (x : DirectedCutFlat) : DirectedSpectralFlat :=
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
  let halfScale := (m + 1) * n * (n + 2) * U * U * U * U
  let fullScale := 2 * halfScale
  let U_S := U * fullScale
  let eps_S := U * halfScale
  let tail := (List.range m).map fun e => x.2.1.getD e 0
  let head := (List.range m).map fun e => x.2.2.1.getD e 0
  let cENum := (List.range m).map fun e => x.2.2.2.1.getD e 0 * fullScale
  let piNum := (List.range n).map fun v => x.2.2.2.2.1.getD v 0
  let cVNum := (List.range n).map fun v => x.2.2.2.2.2.getD v 0 * fullScale
  ((n, m, U_S, eps_S, 1, kapN, kapD), (tail, head, cENum, piNum, cVNum))

theorem cutToSpectralFlat_eq_toFlat (d : DirectedCutData) :
    cutToSpectralFlat (DirectedCutData.toFlat d) = DirectedSpectralData.toFlat (cutToSpectral d) := by
  have hhalf : (d.m + 1) * d.n * (d.n + 2) * d.U * d.U * d.U * d.U =
      cutToSpectralHalfScale d := by
    unfold cutToSpectralHalfScale; ring
  have hfull : 2 * ((d.m + 1) * d.n * (d.n + 2) * d.U * d.U * d.U * d.U) =
      cutToSpectralScale d := by
    unfold cutToSpectralScale; rw [hhalf]
  unfold cutToSpectralFlat DirectedCutData.toFlat DirectedSpectralData.toFlat cutToSpectral
  dsimp only
  rw [hfull, hhalf]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < d.m := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < d.m := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < d.m := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < d.n := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro i h1 _
    have hi : i < d.n := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]

private def liftTailWord (x : DirectedCutFlat) (e : ℕ) : ℕ := x.2.1.getD e 0
private def liftHeadWord (x : DirectedCutFlat) (e : ℕ) : ℕ := x.2.2.1.getD e 0
private def liftCEWord (x : DirectedCutFlat) (e : ℕ) : ℕ :=
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let fullScale := 2 * ((m + 1) * n * (n + 2) * U * U * U * U)
  x.2.2.2.1.getD e 0 * fullScale
private def liftPiWord (x : DirectedCutFlat) (v : ℕ) : ℕ := x.2.2.2.2.1.getD v 0
private def liftCVWord (x : DirectedCutFlat) (v : ℕ) : ℕ :=
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let fullScale := 2 * ((m + 1) * n * (n + 2) * U * U * U * U)
  x.2.2.2.2.2.getD v 0 * fullScale

private def liftArcWork (x : DirectedCutFlat) : ℕ := 3 * x.1.2.1 + 4
private def liftVertWork (x : DirectedCutFlat) : ℕ := 3 * x.1.1 + 4
private instance : Growth liftArcWork := by unfold liftArcWork; infer_instance
private instance : Growth liftVertWork := by unfold liftVertWork; infer_instance

private noncomputable def liftTailReg :
    VerifiedRegion (fun x : DirectedCutFlat => (x, (List.range x.1.2.1).map (liftTailWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DirectedCutFlat => x.1.2.1) liftTailWord,
    liftArcWork, fill_cost (fun x : DirectedCutFlat => x.1.2.1) liftTailWord)

private noncomputable def liftHeadReg :
    VerifiedRegion (fun x : DirectedCutFlat => (x, (List.range x.1.2.1).map (liftHeadWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DirectedCutFlat => x.1.2.1) liftHeadWord,
    liftArcWork, fill_cost (fun x : DirectedCutFlat => x.1.2.1) liftHeadWord)

private noncomputable def liftCEReg :
    VerifiedRegion (fun x : DirectedCutFlat => (x, (List.range x.1.2.1).map (liftCEWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DirectedCutFlat => x.1.2.1) liftCEWord,
    liftArcWork, fill_cost (fun x : DirectedCutFlat => x.1.2.1) liftCEWord)

private noncomputable def liftPiReg :
    VerifiedRegion (fun x : DirectedCutFlat => (x, (List.range x.1.1).map (liftPiWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DirectedCutFlat => x.1.1) liftPiWord,
    liftVertWork, fill_cost (fun x : DirectedCutFlat => x.1.1) liftPiWord)

private noncomputable def liftCVReg :
    VerifiedRegion (fun x : DirectedCutFlat => (x, (List.range x.1.1).map (liftCVWord x))) :=
  verified_bounded(Algorithm.fillRows (fun x : DirectedCutFlat => x.1.1) liftCVWord,
    liftVertWork, fill_cost (fun x : DirectedCutFlat => x.1.1) liftCVWord)

/-- Compiled `O(n + m + 1)` region lifting `x : DirectedCutFlat` to `(x, cutToSpectralFlat x)`. -/
noncomputable def cutToSpectralFlatKeepRegion :
    VerifiedRegion (fun x : DirectedCutFlat => (x, cutToSpectralFlat x)) :=
  (liftTailReg
    |>.thenDo (liftHeadReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × List ℕ) × List ℕ => (z.1.1, (z.2, z.1.2))))
    |>.thenDo (liftCEReg.first (List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × List ℕ) × (List ℕ × List ℕ) => (z.1.1, (z.2.1, z.2.2, z.1.2))))
    |>.thenDo (liftPiReg.first (List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × List ℕ) × (List ℕ × List ℕ × List ℕ) =>
        (z.1.1, (z.2.1, z.2.2.1, z.2.2.2, z.1.2))))
    |>.thenDo (liftCVReg.first (List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) =>
        let x := z.1.1; let cV := z.1.2
        let tail := z.2.1; let head := z.2.2.1; let cE := z.2.2.2.1; let piN := z.2.2.2.2
        let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
        let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
        let halfScale := (m + 1) * n * (n + 2) * U * U * U * U
        let fullScale := 2 * halfScale
        (x, (((n, m, U * fullScale, U * halfScale, 1, kapN, kapD),
          (tail, head, cE, piN, cV)) : DirectedSpectralFlat)))))
    |>.congr (fun _ => rfl)

theorem cutToSpectralFlatKeepRegion_cost (x : DirectedCutFlat) :
    cutToSpectralFlatKeepRegion.plan.cost x ≤ 6 * x.1.1 + 9 * x.1.2.1 + 30 := by
  dsimp only [cutToSpectralFlatKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change (((((((((3 * x.1.2.1 + 4) + (3 * x.1.2.1 + 4)) + 1) +
    (3 * x.1.2.1 + 4)) + 1) + (3 * x.1.1 + 4)) + 1) + (3 * x.1.1 + 4)) + 1) ≤ _
  omega

/-- Computable polylogarithmic/polynomial caps for a `DirectedCutFlat`:
`((piTot, solveTapeCap, kMax), (MMax, RMax, roundTapeCap))`. -/
abbrev DcCaps := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Pure functional computation of `DcCaps` from `DirectedCutFlat` and compile-time constants. -/
def dcComputeCaps (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ) (x : DirectedCutFlat) : DcCaps :=
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
  let piTot := (List.range n).foldl (fun acc v => acc + x.2.2.2.2.1.getD v 0) 0
  let R_d := 2 * (2 + n + m + U)
  let halfScale := (m + 1) * n * (n + 2) * U * U * U * U
  let fullScale := 2 * halfScale
  let U_S := U * fullScale
  let R_S := 2 * (2 + n + m + U_S)
  let logRS := Nat.clog 2 R_S + 1
  let solveTapeCap := C_ts * 2187 * (n + m + 1) * logRS ^ d_ts
  let kMax := (C_ks * 3 ^ d_ks) * logRS ^ d_ks
  let MMax := C_ms * (30 * R_S * R_S + solveTapeCap + 4) ^ d_ms
  let RMax := 128 + R_d + 2 * kMax + 2 * MMax + 512 * piTot + 512 * kapN + kapD + delta + U + 1
  let logRMax := Nat.clog 2 RMax + 1
  let roundTapeCap := C_tr * (n + m + 1) * (kMax + 1) * logRMax ^ d_tr
  ((piTot, solveTapeCap, kMax), (MMax, RMax, roundTapeCap))

private def dcPiTotStep (x : DirectedCutFlat) (acc v : ℕ) : ℕ :=
  acc + x.2.2.2.2.1.getD v 0

private def dcPiTotWork (z : DirectedCutFlat × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth dcPiTotWork := by unfold dcPiTotWork; infer_instance

private noncomputable def dcPiTotFoldReg :
    VerifiedRegion (fun z : DirectedCutFlat × ℕ =>
      (z.1, (List.range z.1.1.1).foldl (dcPiTotStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun x : DirectedCutFlat => x.1.1) dcPiTotStep,
    dcPiTotWork, foldPlan_cost (fun x : DirectedCutFlat => x.1.1) dcPiTotStep)

private def dcCapsStage1Fn (d_ts d_ks : ℕ) (x : DirectedCutFlat) :
    (ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat :=
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let piTot := (List.range n).foldl (dcPiTotStep x) 0
  let halfScale := (m + 1) * n * (n + 2) * U * U * U * U
  let U_S := U * (2 * halfScale)
  let R_S := 2 * (2 + n + m + U_S)
  let logRS := Nat.clog 2 R_S + 1
  ((piTot, R_S, logRS ^ d_ts, logRS ^ d_ks), x)

private noncomputable def dcCapsStage1Reg (d_ts d_ks : ℕ) :
    VerifiedRegion (dcCapsStage1Fn d_ts d_ks) :=
  ((verified_moving_action (fun x : DirectedCutFlat => (x, (0 : ℕ))))
    |>.thenDo dcPiTotFoldReg
    |>.thenDo (verified_moving_action (fun z : DirectedCutFlat × ℕ =>
      let x := z.1; let piTot := z.2
      let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
      let halfScale := (m + 1) * n * (n + 2) * U * U * U * U
      let R_S := 2 * (2 + n + m + U * (2 * halfScale))
      (R_S, (piTot, R_S, x))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × DirectedCutFlat))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × DirectedCutFlat) =>
      (z.1 + 1, (z.1 + 1, z.2))))
    |>.thenDo ((powNatRegion d_ts).first (ℕ × ℕ × ℕ × DirectedCutFlat))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ × DirectedCutFlat) =>
      (z.2.1, (z.1, z.2.2))))
    |>.thenDo ((powNatRegion d_ks).first (ℕ × ℕ × ℕ × DirectedCutFlat))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ × DirectedCutFlat) =>
      let pKs := z.1; let pTs := z.2.1; let piTot := z.2.2.1; let R_S := z.2.2.2.1; let x := z.2.2.2.2
      ((piTot, R_S, pTs, pKs), x))))
    |>.congr (fun _ => rfl)

private theorem dcCeilLogRegion_cost (n : ℕ) :
    ceilLogRegion.plan.cost n = 2 * n.log2 + 6 := rfl

private theorem dcCapsStage1Reg_cost (d_ts d_ks : ℕ) (x : DirectedCutFlat) :
    let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
    let R_S := 2 * (2 + n + m + U * (2 * ((m + 1) * n * (n + 2) * U * U * U * U)))
    (dcCapsStage1Reg d_ts d_ks).plan.cost x ≤
      4 * n + 2 * R_S.log2 + 2 * d_ts + 2 * d_ks + 25 := by
  dsimp only [dcCapsStage1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := x.1.1; set m := x.1.2.1; set U := x.1.2.2.1
  set R_S := 2 * (2 + n + m + U * (2 * ((m + 1) * n * (n + 2) * U * U * U * U)))
  have hcl := dcCeilLogRegion_cost R_S
  have hp1 := powNatRegion_cost_le d_ts (Nat.clog 2 R_S + 1)
  have hp2 := powNatRegion_cost_le d_ks (Nat.clog 2 R_S + 1)
  change ((((((((1 + (4 * n + 3)) + 1) + ceilLogRegion.plan.cost R_S) + 1) +
    (powNatRegion d_ts).plan.cost (Nat.clog 2 R_S + 1)) + 1) +
    (powNatRegion d_ks).plan.cost (Nat.clog 2 R_S + 1)) + 1) ≤ _
  omega

private def dcCapsStage2Fn (C_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (u : (ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat) : DirectedCutFlat × DcCaps :=
  let piTot := u.1.1; let R_S := u.1.2.1; let pTs := u.1.2.2.1; let pKs := u.1.2.2.2
  let x := u.2
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
  let R_d := 2 * (2 + n + m + U)
  let solveTapeCap := C_ts * 2187 * (n + m + 1) * pTs
  let kMax := (C_ks * 3 ^ d_ks) * pKs
  let MMax := C_ms * (30 * R_S * R_S + solveTapeCap + 4) ^ d_ms
  let RMax := 128 + R_d + 2 * kMax + 2 * MMax + 512 * piTot + 512 * kapN + kapD + delta + U + 1
  let roundTapeCap := C_tr * (n + m + 1) * (kMax + 1) * (Nat.clog 2 RMax + 1) ^ d_tr
  (x, ((piTot, solveTapeCap, kMax), (MMax, RMax, roundTapeCap)))

private noncomputable def dcCapsStage2Reg (C_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ) :
    VerifiedRegion (dcCapsStage2Fn C_ts C_ms d_ms C_ks d_ks C_tr d_tr) :=
  ((verified_moving_action (fun u : (ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat => ((0 : ℕ), u)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion (C_ts * 2187)).first ((ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × ((ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat) => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion (C_ks * 3 ^ d_ks)).first (ℕ × ((ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat)))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × ((ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat)) =>
        let cKs := z.1; let cTs := z.2.1
        let piTot := z.2.2.1.1; let R_S := z.2.2.1.2.1
        let pTs := z.2.2.1.2.2.1; let pKs := z.2.2.1.2.2.2; let x := z.2.2.2
        let n := x.1.1; let m := x.1.2.1
        let solveTapeCap := cTs * (n + m + 1) * pTs
        let kMax := cKs * pKs
        (30 * R_S * R_S + solveTapeCap + 4, (piTot, solveTapeCap, kMax, x))))
    |>.thenDo ((powNatRegion d_ms).first (ℕ × ℕ × ℕ × DirectedCutFlat))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ × DirectedCutFlat) => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion C_ms).first (ℕ × (ℕ × ℕ × ℕ × DirectedCutFlat)))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × (ℕ × ℕ × ℕ × DirectedCutFlat)) =>
      let cMs := z.1; let pMs := z.2.1
      let piTot := z.2.2.1; let solveTapeCap := z.2.2.2.1; let kMax := z.2.2.2.2.1
      let x := z.2.2.2.2.2
      let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
      let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
      let R_d := 2 * (2 + n + m + U)
      let MMax := cMs * pMs
      let RMax := 128 + R_d + 2 * kMax + 2 * MMax + 512 * piTot + 512 * kapN + kapD + delta + U + 1
      (RMax, (piTot, solveTapeCap, kMax, MMax, RMax, x))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × ℕ × ℕ × ℕ × DirectedCutFlat))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × DirectedCutFlat) => (z.1 + 1, z.2)))
    |>.thenDo ((powNatRegion d_tr).first (ℕ × ℕ × ℕ × ℕ × ℕ × DirectedCutFlat))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × DirectedCutFlat) => ((0 : ℕ), z)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.scalarRegion C_tr).first (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × DirectedCutFlat)))
    |>.thenDo (verified_moving_action
      (fun z : ℕ × (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × DirectedCutFlat)) =>
        let cTr := z.1; let pTr := z.2.1
        let piTot := z.2.2.1; let solveTapeCap := z.2.2.2.1; let kMax := z.2.2.2.2.1
        let MMax := z.2.2.2.2.2.1; let RMax := z.2.2.2.2.2.2.1; let x := z.2.2.2.2.2.2.2
        let roundTapeCap := cTr * (x.1.1 + x.1.2.1 + 1) * (kMax + 1) * pTr
        (x, (((piTot, solveTapeCap, kMax), (MMax, RMax, roundTapeCap)) : DcCaps)))))
    |>.congr (fun _ => rfl)

private theorem dcCapsStage2Reg_cost (C_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (u : (ℕ × ℕ × ℕ × ℕ) × DirectedCutFlat) :
    let piTot := u.1.1; let R_S := u.1.2.1; let pTs := u.1.2.2.1; let pKs := u.1.2.2.2
    let x := u.2
    let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
    let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
    let solveTapeCap := C_ts * 2187 * (n + m + 1) * pTs
    let kMax := (C_ks * 3 ^ d_ks) * pKs
    let MMax := C_ms * (30 * R_S * R_S + solveTapeCap + 4) ^ d_ms
    let RMax := 128 + 2 * (2 + n + m + U) + 2 * kMax + 2 * MMax +
      512 * piTot + 512 * kapN + kapD + delta + U + 1
    (dcCapsStage2Reg C_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost u ≤
      2 * RMax.log2 + 2 * d_ms + 2 * d_tr + 30 := by
  dsimp only [dcCapsStage2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, BlockFlow.MaxFlow.Public.Write.scalar_cost]
  set piTot := u.1.1; set R_S := u.1.2.1; set pTs := u.1.2.2.1; set pKs := u.1.2.2.2
  set x := u.2
  set n := x.1.1; set m := x.1.2.1; set U := x.1.2.2.1
  set delta := x.1.2.2.2.1; set kapN := x.1.2.2.2.2.1; set kapD := x.1.2.2.2.2.2
  set solveTapeCap := C_ts * 2187 * (n + m + 1) * pTs
  set kMax := (C_ks * 3 ^ d_ks) * pKs
  set MMax := C_ms * (30 * R_S * R_S + solveTapeCap + 4) ^ d_ms
  set RMax := 128 + 2 * (2 + n + m + U) + 2 * kMax + 2 * MMax +
    512 * piTot + 512 * kapN + kapD + delta + U + 1
  have hp1 := powNatRegion_cost_le d_ms (30 * R_S * R_S + solveTapeCap + 4)
  have hcl := dcCeilLogRegion_cost RMax
  have hp2 := powNatRegion_cost_le d_tr (Nat.clog 2 RMax + 1)
  change ((((((((((((((1 + 1) + 1) + 1) + 1) +
    (powNatRegion d_ms).plan.cost (30 * R_S * R_S + solveTapeCap + 4)) + 1) + 1) + 1) +
    ceilLogRegion.plan.cost RMax) + 1) +
    (powNatRegion d_tr).plan.cost (Nat.clog 2 RMax + 1)) + 1) + 1) + 1) ≤ _
  omega

/-- Compiled `O(n + log R_S + log RMax + d_ts + d_ks + d_ms + d_tr)` region computing
`(x, dcComputeCaps ... x)`. -/
noncomputable def dcComputeCapsKeepRegion (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ) :
    VerifiedRegion (fun x : DirectedCutFlat =>
      (x, dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x)) :=
  ((dcCapsStage1Reg d_ts d_ks)
    |>.thenDo (dcCapsStage2Reg C_ts C_ms d_ms C_ks d_ks C_tr d_tr))
    |>.congr (fun _ => rfl)

theorem dcComputeCapsKeepRegion_cost (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (x : DirectedCutFlat) :
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
    let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
    let R_S := 2 * (2 + n + m + U * (2 * ((m + 1) * n * (n + 2) * U * U * U * U)))
    (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost x ≤
      4 * n + 2 * R_S.log2 + 2 * caps.2.2.1.log2 +
        2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 55 := by
  have h1 := dcCapsStage1Reg_cost d_ts d_ks x
  have h2 := dcCapsStage2Reg_cost C_ts C_ms d_ms C_ks d_ks C_tr d_tr (dcCapsStage1Fn d_ts d_ks x)
  dsimp only [dcComputeCapsKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  have hRMax_eq :
      (let u := dcCapsStage1Fn d_ts d_ks x
       let piTot := u.1.1; let R_S := u.1.2.1; let pTs := u.1.2.2.1; let pKs := u.1.2.2.2
       let x' := u.2; let n := x'.1.1; let m := x'.1.2.1; let U := x'.1.2.2.1
       let delta := x'.1.2.2.2.1; let kapN := x'.1.2.2.2.2.1; let kapD := x'.1.2.2.2.2.2
       let solveTapeCap := C_ts * 2187 * (n + m + 1) * pTs
       let kMax := (C_ks * 3 ^ d_ks) * pKs
       let MMax := C_ms * (30 * R_S * R_S + solveTapeCap + 4) ^ d_ms
       128 + 2 * (2 + n + m + U) + 2 * kMax + 2 * MMax +
         512 * piTot + 512 * kapN + kapD + delta + U + 1) =
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x).2.2.1 := rfl
  dsimp only at h2
  rw [hRMax_eq] at h2
  omega

/-- Extract a `0/1` slice of length `len` starting at `off` from `xs : List ℕ`. -/
def dcSliceBits (off len : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range len).map fun i => if xs.getD (off + i) 0 = 0 then 0 else 1

private def dcSliceBitWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1

private def dcSliceBitWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth dcSliceBitWork := by unfold dcSliceBitWork; infer_instance

private noncomputable def dcSliceBitWinReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, dcSliceBits z.1.1 z.1.2 z.2)) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dcSliceBitWord,
    dcSliceBitWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) dcSliceBitWord)

private theorem dcSliceBits_length (off len : ℕ) (xs : List ℕ) :
    (dcSliceBits off len xs).length = len := by simp [dcSliceBits]

private theorem dcSliceBits_metric_le (off len : ℕ) (xs : List ℕ) :
    inputMetric (dcSliceBits off len xs) ≤ len + 2 := by
  have h := inputMetric_list_nat_le (dcSliceBits off len xs) 1 fun a ha => by
    simp only [dcSliceBits, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, _, rfl⟩
    split_ifs <;> omega
  rw [dcSliceBits_length] at h; omega

private theorem dcSliceBits_of_bools (off len : ℕ) (bs : List Bool) (h : off + len ≤ bs.length) :
    dcSliceBits off len (bs.map fun b => if b then 1 else 0) =
      ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem (by simp [dcSliceBits]; omega)
  intro i hi1 hi2
  have hi : i < len := by simpa [dcSliceBits] using hi1
  simp only [dcSliceBits, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  cases bs[off + i] <;> simp

/-! ## 4. `O(n · k)` Exact Integer Embedding Verifier + `RoundCoreFlat` Builder -/

private def dcZeroPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def dcZeroPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth dcZeroPairWork := by unfold dcZeroPairWork; infer_instance

private noncomputable def dcZeroPairFillReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (dcZeroPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) dcZeroPairWord,
    dcZeroPairWork, fill_cost (fun n : ℕ => n) dcZeroPairWord)

private noncomputable def dcFailOutFromZeroReg :
    VerifiedRegion (fun _ : ℕ => (((0, 1, [], []) : Output))) :=
  ((verified_moving_action (fun _ : ℕ => (0 : ℕ)))
    |>.thenDo dcZeroPairFillReg
    |>.thenDo (verified_moving_action (fun z : ℕ × List (ℕ × ℕ) => ((0 : ℕ), z.2)))
    |>.thenDo (dcZeroPairFillReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) => (((0, 1, z.2, z.1.2) : Output)))))
    |>.congr (fun _ => rfl)

private theorem dcFailOutFromZeroReg_cost (n : ℕ) : dcFailOutFromZeroReg.plan.cost n ≤ 15 := by
  dsimp only [dcFailOutFromZeroReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * 0 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ 15
  omega

/-- Input to the post-solver verification + rounding stage. -/
private abbrev DcVerifyIn := Output × (DirectedCutFlat × DcCaps × List ℕ)

/-- Scalar pre-check tuple `(flag, den, len1, k, len2)` attached to `DcVerifyIn`. -/
private abbrev DcPreState := (ℕ × ℕ × ℕ × ℕ × ℕ) × DcVerifyIn

private def dcPreCheckPred (s : DcPreState) : Prop :=
  let flag := s.1.1; let den := s.1.2.1; let len1 := s.1.2.2.1
  let k := s.1.2.2.2.1; let len2 := s.1.2.2.2.2
  let n := s.2.2.1.1.1; let kMax := s.2.2.2.1.1.2.2; let MMax := s.2.2.2.1.2.1
  flag = 1 ∧ 1 ≤ den ∧ den ≤ MMax ∧ 2 ≤ len1 ∧ 1 ≤ k ∧ k ≤ kMax ∧ len2 = n * k

private instance : DecidablePred dcPreCheckPred := fun s =>
  inferInstanceAs (Decidable (
    s.1.1 = 1 ∧ 1 ≤ s.1.2.1 ∧ s.1.2.1 ≤ s.2.2.2.1.2.1 ∧ 2 ≤ s.1.2.2.1 ∧
    1 ≤ s.1.2.2.2.1 ∧ s.1.2.2.2.1 ≤ s.2.2.2.1.1.2.2 ∧
    s.1.2.2.2.2 = s.2.2.1.1.1 * s.1.2.2.2.1))

private noncomputable def dcPreCheckProbe : CheckedProbe dcPreCheckPred :=
  compile_checked_probe(dcPreCheckPred)

private def dcExtractEPosWord (z : ℕ × List (ℕ × ℕ)) (i : ℕ) : ℕ := (z.2.getD i (0, 0)).1
private def dcExtractENegWord (z : ℕ × List (ℕ × ℕ)) (i : ℕ) : ℕ := (z.2.getD i (0, 0)).2
private def dcExtractWork (z : ℕ × List (ℕ × ℕ)) : ℕ := 3 * z.1 + 4
private instance : Growth dcExtractWork := by unfold dcExtractWork; infer_instance

private noncomputable def dcExtractEPosReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (dcExtractEPosWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) dcExtractEPosWord,
    dcExtractWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) dcExtractEPosWord)

private noncomputable def dcExtractENegReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (dcExtractENegWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) dcExtractENegWord,
    dcExtractWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) dcExtractENegWord)

private def dcEMaxStep (z : ℕ × List ℕ × List ℕ) (acc i : ℕ) : ℕ :=
  dcMax acc (dcMax (z.2.1.getD i 0) (z.2.2.getD i 0))

private def dcEMaxWork (z : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth dcEMaxWork := by unfold dcEMaxWork; infer_instance

private noncomputable def dcEMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (dcEMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ × List ℕ => u.1) dcEMaxStep,
    dcEMaxWork, foldPlan_cost (fun u : ℕ × List ℕ × List ℕ => u.1) dcEMaxStep)

private theorem dcEMaxFold_eq (len : ℕ) (ePos eNeg : List ℕ) :
    (List.range len).foldl (dcEMaxStep (len, ePos, eNeg)) 0 =
      (List.range len).foldl (fun acc i => max acc (max (ePos.getD i 0) (eNeg.getD i 0))) 0 :=
  congrArg (fun f => (List.range len).foldl f 0)
    (funext fun acc => funext fun i => by unfold dcEMaxStep; rw [dcMax_eq, dcMax_eq])

/-- State for single-pass `O(n * k)` exact integer centering check:
`((rem, j, v, sumP, sumN, ok, n, k, cap), (piNum, ePos, eNeg))`. -/
private abbrev CentState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def centRem (s : CentState) : ℕ := s.1.1
private def centFlag (_s : CentState) : ℕ := 0

private def centStep (s : CentState) : CentState :=
  let rem := s.1.1; let j := s.1.2.1; let v := s.1.2.2.1
  let sumP := s.1.2.2.2.1; let sumN := s.1.2.2.2.2.1; let ok := s.1.2.2.2.2.2.1
  let n := s.1.2.2.2.2.2.2.1; let k := s.1.2.2.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2.2.2
  let piN := s.2.1; let ePos := s.2.2.1; let eNeg := s.2.2.2
  let w := piN.getD v 0
  let p := ePos.getD (v * k + j) 0
  let q := eNeg.getD (v * k + j) 0
  let sumP' := dcMin (sumP + w * p) cap
  let sumN' := dcMin (sumN + w * q) cap
  if v + 1 < n then
    ((rem - 1, j, v + 1, sumP', sumN', ok, n, k, cap), (piN, ePos, eNeg))
  else
    let ok' := if ok = 1 ∧ sumP' = sumN' then 1 else 0
    ((rem - 1, j + 1, 0, 0, 0, ok', n, k, cap), (piN, ePos, eNeg))

private noncomputable def centStepReg : VerifiedRegion centStep := verified_action(centStep)
private noncomputable def centProbe : CheckedProbe (Countdown.more centRem centFlag) :=
  compile_checked_probe(Countdown.more centRem centFlag)

private def centBound : IterationBound (Kernel.call centStep centStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK (max 2 m) s.1.2.2.2.2.2.1 ∧
      SizeOK m s.1.2.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2.2.1 ∧
      SizeOK m s.1.2.2.2.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h1222221, h1222222⟩ := SizeOK.pair_iff.mp h122222
    obtain ⟨h12222221, h12222222⟩ := SizeOK.pair_iff.mp h1222222
    obtain ⟨h122222221, h122222222⟩ := SizeOK.pair_iff.mp h12222222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221, h122221, h1222221.widen (le_max_right 2 m), h12222221, h122222221, h122222222,
      h21, h221, h222⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hj, hv, hsp, hsn, hok, hn, hk, hcap, hpi, hep, hen⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hjv := SizeOK.nat_iff.mp hj
    have hvv := SizeOK.nat_iff.mp hv
    have hcapv := SizeOK.nat_iff.mp hcap
    have hmin : ∀ a : ℕ, dcMin a s.1.2.2.2.2.2.2.2.2 < m := fun a => by
      rw [dcMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hcapv
    unfold centStep; dsimp only
    by_cases hv1 : s.1.2.2.1 + 1 < s.1.2.2.2.2.2.2.1
    · rw [if_pos hv1]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hj.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (hmin _), SizeOK.nat_iff.mpr (hmin _),
        hok, hn, hk, hcap, hpi, hep, hen⟩
    · rw [if_neg hv1]; dsimp only
      refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), ?_, hn, hk, hcap, hpi, hep, hen⟩
      apply SizeOK.nat_iff.mpr; split_ifs <;> omega
  fits := by
    intro m t s hm1 hst
    obtain ⟨_, hr, hj, hv, hsp, hsn, hok, hn, hk, hcap, hpi, hep, hen⟩ := hst
    change SizeOK (m + 2 * t) s
    refine SizeOK.pair_iff.mpr ⟨?_, ?_⟩
    · exact SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hsp.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hsn.widen (by omega),
                SizeOK.pair_iff.mpr ⟨hok.widen (by omega),
                  SizeOK.pair_iff.mpr ⟨hn.widen (by omega),
                    SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩⟩⟩⟩
    · exact SizeOK.pair_iff.mpr ⟨hpi.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hep.widen (by omega), hen.widen (by omega)⟩⟩

private instance : Growth centRem := by unfold centRem; infer_instance

private noncomputable def centLoopReg :
    VerifiedRegion (Countdown.output centRem centFlag centStep) :=
  VerifiedRegion.countdown centRem centFlag centStep centStepReg centProbe
    (fun s _ => by unfold centRem centStep; dsimp only; split_ifs <;> rfl) centBound

private theorem centLoopReg_cost (s : CentState) :
    centLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one centFlag centStep s.1.1 s

private theorem centLoop_eq (n k piTot MMax : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (piN ePos eNeg : List ℕ)
    (hpiTot : (List.range n).foldl (fun acc v => acc + piN.getD v 0) 0 = piTot)
    (heMax : ∀ idx < n * k, ePos.getD idx 0 ≤ MMax ∧ eNeg.getD idx 0 ≤ MMax) :
    let cap := piTot * MMax + 2
    let res := Countdown.run centFlag centStep (n * k)
      ((n * k, 0, 0, 0, 0, 1, n, k, cap), (piN, ePos, eNeg))
    res.2.1 = piN ∧ res.2.2.1 = ePos ∧ res.2.2.2 = eNeg ∧
      (res.1.2.2.2.2.2.1 = 1 ↔
        ∀ j < k,
          (List.range n).foldl (fun acc v => acc + piN.getD v 0 * ePos.getD (v * k + j) 0) 0 =
          (List.range n).foldl (fun acc v => acc + piN.getD v 0 * eNeg.getD (v * k + j) 0) 0) := by
  intro cap
  let colP (j m0 : ℕ) : ℕ :=
    (List.range m0).foldl (fun acc v => acc + piN.getD v 0 * ePos.getD (v * k + j) 0) 0
  let colN (j m0 : ℕ) : ℕ :=
    (List.range m0).foldl (fun acc v => acc + piN.getD v 0 * eNeg.getD (v * k + j) 0) 0
  have hcol_le : ∀ j < k, ∀ m0 ≤ n, colP j m0 ≤ piTot * MMax ∧ colN j m0 ≤ piTot * MMax := by
    intro j hj
    have hpre_le : ∀ m0 ≤ n, (List.range m0).foldl (fun acc v => acc + piN.getD v 0) 0 ≤ piTot := by
      intro m0 hm0
      rw [← hpiTot]
      have aux : ∀ r, m0 + r ≤ n →
          (List.range m0).foldl (fun acc v => acc + piN.getD v 0) 0 ≤
          (List.range (m0 + r)).foldl (fun acc v => acc + piN.getD v 0) 0 := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          rw [show m0 + (r + 1) = (m0 + r) + 1 by omega, List.range_succ, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
          exact (ih (by omega)).trans (Nat.le_add_right _ _)
      have := aux (n - m0) (by omega)
      rwa [show m0 + (n - m0) = n by omega] at this
    have hmul_bound : ∀ m0 ≤ n,
        colP j m0 ≤ (List.range m0).foldl (fun acc v => acc + piN.getD v 0) 0 * MMax ∧
        colN j m0 ≤ (List.range m0).foldl (fun acc v => acc + piN.getD v 0) 0 * MMax := by
      intro m0 hm0
      induction m0 with
      | zero => simp [colP, colN]
      | succ m0 ih =>
        have hprev := ih (by omega)
        have hidx : m0 * k + j < n * k := by
          calc m0 * k + j < m0 * k + k := by omega
            _ = (m0 + 1) * k := by ring
            _ ≤ n * k := Nat.mul_le_mul_right k hm0
        have he := heMax (m0 * k + j) hidx
        simp only [colP, colN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [Nat.add_mul]
        exact ⟨Nat.add_le_add hprev.1 (Nat.mul_le_mul_left _ he.1),
          Nat.add_le_add hprev.2 (Nat.mul_le_mul_left _ he.2)⟩
    intro m0 hm0
    have h1 := hmul_bound m0 hm0
    have h2 := Nat.mul_le_mul_right MMax (hpre_le m0 hm0)
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  have hinv : ∀ (rem j v ok : ℕ),
      j * n + v + rem = k * n → v < n → (ok = 0 ∨ ok = 1) →
      let res := Countdown.run centFlag centStep rem
        ((rem, j, v, colP j v, colN j v, ok, n, k, cap), (piN, ePos, eNeg))
      res.2.1 = piN ∧ res.2.2.1 = ePos ∧ res.2.2.2 = eNeg ∧
        (res.1.2.2.2.2.2.1 = 1 ↔ (ok = 1 ∧ ∀ j', j ≤ j' → j' < k → colP j' n = colN j' n)) := by
    intro rem
    induction rem with
    | zero =>
      intro j v ok hsum hv hok
      have hj_eq : j = k := by
        have h1 : j * n ≤ k * n := by omega
        have h2 : j ≤ k := Nat.le_of_mul_le_mul_right h1 hn
        by_contra hne
        have h3 : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n (by omega)
        have h4 : (j + 1) * n = j * n + n := by ring
        omega
      simp only [Countdown.run, true_and]
      constructor
      · intro h1; exact ⟨h1, fun j' h1' h2' => by omega⟩
      · intro ⟨h1, _⟩; exact h1
    | succ rem ih =>
      intro j v ok hsum hv hok
      have hjlt : j < k := by
        have h1 : j * n < k * n := by omega
        exact Nat.lt_of_mul_lt_mul_right h1
      simp only [Countdown.run, centFlag, ↓reduceIte, centStep, Nat.add_sub_cancel]
      have hp_step : colP j v + piN.getD v 0 * ePos.getD (v * k + j) 0 = colP j (v + 1) := by
        simp only [colP, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hn_step : colN j v + piN.getD v 0 * eNeg.getD (v * k + j) 0 = colN j (v + 1) := by
        simp only [colN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hp_step, hn_step]
      have hle := hcol_le j hjlt (v + 1) (by omega)
      rw [dcMin_eq, Nat.min_eq_left (by dsimp only [cap]; omega),
        dcMin_eq, Nat.min_eq_left (by dsimp only [cap]; omega)]
      by_cases hv1 : v + 1 < n
      · rw [if_pos hv1]
        exact ih j (v + 1) ok (by omega) hv1 hok
      · rw [if_neg hv1]
        have hv_eq : v + 1 = n := by omega
        rw [hv_eq]
        have hsum' : (j + 1) * n + 0 + rem = k * n := by
          have : (j + 1) * n = j * n + n := by ring
          omega
        set ok' := if ok = 1 ∧ colP j n = colN j n then 1 else 0
        have hok' : ok' = 0 ∨ ok' = 1 := by dsimp only [ok']; split_ifs <;> simp
        have hrec := ih (j + 1) 0 ok' hsum' hn hok'
        have hzeroP : colP (j + 1) 0 = 0 := rfl
        have hzeroN : colN (j + 1) 0 = 0 := rfl
        rw [hzeroP, hzeroN] at hrec
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2]
        have hok'_iff : ok' = 1 ↔ ok = 1 ∧ colP j n = colN j n := by
          dsimp only [ok']; split_ifs with h <;> simp [h]
        rw [hok'_iff]
        constructor
        · intro ⟨⟨h1, heq⟩, hall⟩
          refine ⟨h1, fun j' hj1 hj2 => ?_⟩
          rcases eq_or_lt_of_le hj1 with rfl | hlt
          · exact heq
          · exact hall j' hlt hj2
        · intro ⟨h1, hall⟩
          exact ⟨⟨h1, hall j le_rfl hjlt⟩, fun j' hj1 hj2 => hall j' (by omega) hj2⟩
  have hres := hinv (n * k) 0 0 1 (by ring) hn (Or.inr rfl)
  rw [show colP 0 0 = 0 from rfl, show colN 0 0 = 0 from rfl] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
  rw [hres.2.2.2]
  simp [colP, colN]

/-- State for single-pass `O(n * k)` vertex norm-squared computation:
`((rem, v, j, acc, k, cap), (ePos, eNeg, out))`. -/
private abbrev DcVSqState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def dcVSqRem (s : DcVSqState) : ℕ := s.1.1
private def dcVSqFlag (_s : DcVSqState) : ℕ := 0

private def dcVSqStep (s : DcVSqState) : DcVSqState :=
  let rem := s.1.1; let v := s.1.2.1; let j := s.1.2.2.1
  let acc := s.1.2.2.2.1; let k := s.1.2.2.2.2.1; let cap := s.1.2.2.2.2.2
  let ePos := s.2.1; let eNeg := s.2.2.1; let out := s.2.2.2
  let p := ePos.getD (v * k + j) 0
  let q := eNeg.getD (v * k + j) 0
  let d := if p ≤ q then q - p else p - q
  let acc' := dcMin (acc + d * d) cap
  if j + 1 < k then
    ((rem - 1, v, j + 1, acc', k, cap), (ePos, eNeg, out))
  else
    ((rem - 1, v + 1, 0, 0, k, cap), (ePos, eNeg, out.set v acc'))

private noncomputable def dcVSqStepReg : VerifiedRegion dcVSqStep := verified_action(dcVSqStep)
private noncomputable def dcVSqProbe : CheckedProbe (Countdown.more dcVSqRem dcVSqFlag) :=
  compile_checked_probe(Countdown.more dcVSqRem dcVSqFlag)

private def dcVSqBound : IterationBound (Kernel.call dcVSqStep dcVSqStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧ SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
      SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221, h122221, h122222, h21, h221, h222⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hv, hj, hacc, hk, hcap, hep, hen, hout⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hvv := SizeOK.nat_iff.mp hv
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    have hmin_lt : ∀ a : ℕ, dcMin a s.1.2.2.2.2.2 < m := fun a => by
      rw [dcMin_eq]; exact lt_of_le_of_lt (min_le_right _ _) hcapv
    unfold dcVSqStep; dsimp only
    by_cases hj1 : s.1.2.2.1 + 1 < s.1.2.2.2.2.1
    · rw [if_pos hj1]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hv.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (hmin_lt _), hk, hcap, hep, hen, hout⟩
    · rw [if_neg hj1]; dsimp only
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hk, hcap, hep, hen,
        SizeOK.rowSet hout (SizeOK.nat_iff.mpr (hmin_lt _))⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hv, hj, hacc, hk, hcap, hep, hen, hout⟩ := hst
    change SizeOK (m + 2 * t) s
    refine SizeOK.pair_iff.mpr ⟨?_, ?_⟩
    · exact SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hacc.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩
    · exact SizeOK.pair_iff.mpr ⟨hep.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hen.widen (by omega), hout.widen (by omega)⟩⟩

private instance : Growth dcVSqRem := by unfold dcVSqRem; infer_instance

private noncomputable def dcVSqLoopReg :
    VerifiedRegion (Countdown.output dcVSqRem dcVSqFlag dcVSqStep) :=
  VerifiedRegion.countdown dcVSqRem dcVSqFlag dcVSqStep dcVSqStepReg dcVSqProbe
    (fun s _ => by unfold dcVSqRem dcVSqStep; dsimp only; split_ifs <;> rfl) dcVSqBound

private theorem dcVSqLoopReg_cost (s : DcVSqState) :
    dcVSqLoopReg.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one dcVSqFlag dcVSqStep s.1.1 s

private theorem dcVSqLoop_eq (n k MMax : ℕ) (hk : 1 ≤ k) (ePos eNeg : List ℕ)
    (heMax : ∀ idx < n * k, ePos.getD idx 0 ≤ MMax ∧ eNeg.getD idx 0 ≤ MMax) :
    let cap := k * MMax * MMax + 2
    let res := Countdown.run dcVSqFlag dcVSqStep (n * k)
      ((n * k, 0, 0, 0, k, cap), (ePos, eNeg, List.replicate n 0))
    res.2.1 = ePos ∧ res.2.2.1 = eNeg ∧
      res.2.2.2 = (List.range n).map fun v =>
        (List.range k).foldl (fun acc j =>
          let d := dcAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
          acc + d * d) 0 := by
  intro cap
  let rowSum (v m0 : ℕ) : ℕ :=
    (List.range m0).foldl (fun acc j =>
      let d := dcAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
      acc + d * d) 0
  have hrow_le : ∀ v < n, ∀ m0 ≤ k, rowSum v m0 ≤ m0 * (MMax * MMax) := by
    intro v hv m0 hm0
    induction m0 with
    | zero => simp [rowSum]
    | succ m0 ih =>
      have hidx : v * k + m0 < n * k := by
        calc v * k + m0 < v * k + k := by omega
          _ = (v + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k hv
      have h1 := heMax (v * k + m0) hidx
      have hd : dcAbsDiff (ePos.getD (v * k + m0) 0) (eNeg.getD (v * k + m0) 0) ≤ MMax := by
        unfold dcAbsDiff; split_ifs <;> omega
      have hsq : dcAbsDiff (ePos.getD (v * k + m0) 0) (eNeg.getD (v * k + m0) 0) *
          dcAbsDiff (ePos.getD (v * k + m0) 0) (eNeg.getD (v * k + m0) 0) ≤ MMax * MMax :=
        Nat.mul_le_mul hd hd
      simp only [rowSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (by omega)
      dsimp only [rowSum] at hprev
      rw [Nat.add_mul, one_mul]; omega
  have hinv : ∀ (rem v j : ℕ) (out : List ℕ),
      v * k + j + rem = n * k → j < k → out.length = n →
      (∀ u < v, out.getD u 0 = rowSum u k) →
      let res := Countdown.run dcVSqFlag dcVSqStep rem ((rem, v, j, rowSum v j, k, cap), (ePos, eNeg, out))
      res.2.1 = ePos ∧ res.2.2.1 = eNeg ∧ res.2.2.2 = (List.range n).map (fun u => rowSum u k) := by
    intro rem
    induction rem with
    | zero =>
      intro v j out hsum hj hlen hout
      have hv_eq : v = n := by
        have h1 : v * k ≤ n * k := by omega
        have h2 : v ≤ n := Nat.le_of_mul_le_mul_right h1 hk
        by_contra hne
        have h3 : (v + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
        have h4 : (v + 1) * k = v * k + k := by ring
        omega
      simp only [Countdown.run, true_and]
      apply List.ext_getElem (by simp [hlen])
      intro u hu1 _
      rw [List.getElem_map, List.getElem_range]
      have hgd := hout u (by omega)
      rwa [List.getD_eq_getElem _ _ (by omega)] at hgd
    | succ rem ih =>
      intro v j out hsum hj hlen hout
      have hvlt : v < n := by
        have : v * k < n * k := by omega
        exact Nat.lt_of_mul_lt_mul_right this
      simp only [Countdown.run, dcVSqFlag, ↓reduceIte, dcVSqStep]
      have hstep_val : rowSum v j +
          (if ePos.getD (v * k + j) 0 ≤ eNeg.getD (v * k + j) 0 then
            eNeg.getD (v * k + j) 0 - ePos.getD (v * k + j) 0
           else ePos.getD (v * k + j) 0 - eNeg.getD (v * k + j) 0) *
          (if ePos.getD (v * k + j) 0 ≤ eNeg.getD (v * k + j) 0 then
            eNeg.getD (v * k + j) 0 - ePos.getD (v * k + j) 0
           else ePos.getD (v * k + j) 0 - eNeg.getD (v * k + j) 0) = rowSum v (j + 1) := by
        simp only [rowSum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          dcAbsDiff]
      rw [hstep_val]
      have hle_cap : rowSum v (j + 1) ≤ cap := by
        have h1 := hrow_le v hvlt (j + 1) (by omega)
        have h2 : (j + 1) * (MMax * MMax) ≤ k * (MMax * MMax) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [cap]; rw [Nat.mul_assoc]; omega
      rw [dcMin_eq, Nat.min_eq_left hle_cap]
      by_cases hj1 : j + 1 < k
      · rw [if_pos hj1]
        exact ih v (j + 1) out (by omega) hj1 hlen hout
      · rw [if_neg hj1]
        have hj_eq : j + 1 = k := by omega
        rw [hj_eq]
        have hsum' : (v + 1) * k + 0 + rem = n * k := by
          have : (v + 1) * k = v * k + k := by ring
          omega
        have hres := ih (v + 1) 0 (out.set v (rowSum v k)) hsum' hk (by simp [hlen])
          (fun u hu => by
            rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl
            · rw [List.getElem_set_ne (by omega)]
              have hgd := hout u hult
              rwa [List.getD_eq_getElem _ _ (by omega)] at hgd
            · rw [List.getElem_set_self])
        simpa [rowSum] using hres
  exact hinv (n * k) 0 0 (List.replicate n 0) (by omega) hk (by simp) (fun u hu => by omega)

private def dcTotSqStep (z : ℕ × List ℕ × List ℕ) (acc v : ℕ) : ℕ :=
  acc + z.2.1.getD v 0 * z.2.2.getD v 0

private def dcTotSqWork (z : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth dcTotSqWork := by unfold dcTotSqWork; infer_instance

private noncomputable def dcTotSqFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (dcTotSqStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ × List ℕ => u.1) dcTotSqStep,
    dcTotSqWork, foldPlan_cost (fun u : ℕ × List ℕ × List ℕ => u.1) dcTotSqStep)

/-- Balance check fold: `((n, kapDenEff * piTot, kapNumEff * totSq), vSq)` → `ok ∈ {0, 1}`. -/
private abbrev BalCheckCtx := (ℕ × ℕ × ℕ) × List ℕ

private def dcBalCheckStep (c : BalCheckCtx) (ok v : ℕ) : ℕ :=
  if ok = 1 ∧ c.1.2.1 * c.2.getD v 0 ≤ c.1.2.2 then 1 else 0

private def dcBalCheckWork (z : BalCheckCtx × ℕ) : ℕ := 4 * z.1.1.1 + 3
private instance : Growth dcBalCheckWork := by unfold dcBalCheckWork; infer_instance

private noncomputable def dcBalCheckFoldReg :
    VerifiedRegion (fun z : BalCheckCtx × ℕ =>
      (z.1, (List.range z.1.1.1).foldl (dcBalCheckStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun c : BalCheckCtx => c.1.1) dcBalCheckStep,
    dcBalCheckWork, foldPlan_cost (fun c : BalCheckCtx => c.1.1) dcBalCheckStep)

private theorem dcBalCheckFold_eq (n lhsCoef rhsVal : ℕ) (vSq : List ℕ) (init : ℕ)
    (hinit : init = 0 ∨ init = 1) :
    (List.range n).foldl (dcBalCheckStep ((n, lhsCoef, rhsVal), vSq)) init = 1 ↔
      init = 1 ∧ ∀ v < n, lhsCoef * vSq.getD v 0 ≤ rhsVal := by
  have aux : ∀ m0,
      (List.range m0).foldl (dcBalCheckStep ((n, lhsCoef, rhsVal), vSq)) init = 1 ↔
        init = 1 ∧ ∀ v < m0, lhsCoef * vSq.getD v 0 ≤ rhsVal := by
    intro m0
    induction m0 with
    | zero => simp
    | succ m0 ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold dcBalCheckStep
      split_ifs with h
      · simp only [true_iff]
        have ⟨h1, hall⟩ := ih.mp h.1
        refine ⟨h1, fun v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
        · exact hall v hlt
        · exact h.2
      · simp only [zero_ne_one, false_iff]
        intro ⟨h1, hall⟩
        exact h ⟨ih.mpr ⟨h1, fun v hv => hall v (Nat.lt_succ_of_lt hv)⟩, hall m0 (Nat.lt_succ_self m0)⟩
  exact aux n

private theorem dcCountdown_charge_le_const_one {S : Type} (flag : S → ℕ) (step : S → S)
    (n : ℕ) (s : S) :
    Countdown.charge flag step (fun _ => 1) n s ≤ 3 * n + 1 :=
  countdown_charge_le_const_one flag step n s

/-- Intermediate state after extracting `(ePos, eNeg)` and computing `eMax`:
`((eMax, k, den), (ePos, eNeg), (x, caps, xs2))`. -/
private abbrev DcMidState :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (DirectedCutFlat × DcCaps × List ℕ)

private def dcExtractAndMaxFn (s : DcPreState) : DcMidState :=
  let den := s.1.2.1; let k := s.1.2.2.2.1
  let y := s.2.1; let x := s.2.2.1; let caps := s.2.2.2.1; let xs2 := s.2.2.2.2
  let nk := x.1.1 * k
  let ePos := (List.range nk).map fun i => (y.2.2.2.getD i (0, 0)).1
  let eNeg := (List.range nk).map fun i => (y.2.2.2.getD i (0, 0)).2
  let eMax := (List.range nk).foldl
    (fun acc i => max acc (max (ePos.getD i 0) (eNeg.getD i 0))) 0
  ((eMax, k, den), (ePos, eNeg), (x, caps, xs2))

private noncomputable def dcExtractAndMaxReg : VerifiedRegion dcExtractAndMaxFn :=
  ((verified_moving_action (fun s : DcPreState =>
      let den := s.1.2.1; let k := s.1.2.2.2.1
      let y := s.2.1; let x := s.2.2.1; let caps := s.2.2.2.1; let xs2 := s.2.2.2.2
      ((x.1.1 * k, y.2.2.2), (k, den, x, caps, xs2))))
    |>.thenDo (dcExtractEPosReg.first (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) × (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ) =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (dcExtractENegReg.first (List ℕ × ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) ×
          (List ℕ × ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ) =>
        (((z.1.1.1, z.2.1, z.1.2), (0 : ℕ)), z.2.2)))
    |>.thenDo (dcEMaxFoldReg.first (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × ℕ × DirectedCutFlat × DcCaps × List ℕ) =>
        (((z.1.2, z.2.1, z.2.2.1), (z.1.1.2.1, z.1.1.2.2),
          (z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2)) : DcMidState))))
    |>.congr (fun s => by
      unfold dcExtractAndMaxFn
      have hEP : ∀ z : ℕ × List (ℕ × ℕ), dcExtractEPosWord z = fun i => (z.2.getD i (0, 0)).1 :=
        fun _ => rfl
      have hEN : ∀ z : ℕ × List (ℕ × ℕ), dcExtractENegWord z = fun i => (z.2.getD i (0, 0)).2 :=
        fun _ => rfl
      dsimp only
      rw [dcEMaxFold_eq, hEP, hEN])

private theorem dcExtractAndMaxReg_cost (s : DcPreState) :
    dcExtractAndMaxReg.plan.cost s ≤ 10 * (s.2.2.1.1.1 * s.1.2.2.2.1) + 20 := by
  dsimp only [dcExtractAndMaxReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set nk := s.2.2.1.1.1 * s.1.2.2.2.1
  change ((((((1 + (3 * nk + 4)) + 1) + (3 * nk + 4)) + 1) + (4 * nk + 3)) + 1) ≤ _
  omega

private def dcEMaxPred (u : DcMidState) : Prop := u.1.1 ≤ u.2.2.2.1.2.1
private instance : DecidablePred dcEMaxPred := fun u =>
  inferInstanceAs (Decidable (u.1.1 ≤ u.2.2.2.1.2.1))
private noncomputable def dcEMaxProbe : CheckedProbe dcEMaxPred :=
  compile_checked_probe(dcEMaxPred)

/-- Pure functional specification of the exact integer centering + balance checks and
`RoundCoreFlat` assembly (invoked only when `dcPreCheckPred` and `dcEMaxPred` hold). -/
private def dcCheckAndAssembleFn (u : DcMidState) : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) :=
  let k := u.1.2.1; let den := u.1.2.2
  let ePos := u.2.1.1; let eNeg := u.2.1.2
  let x := u.2.2.1; let caps := u.2.2.2.1; let xs2 := u.2.2.2.2
  let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
  let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
  let tail := x.2.1; let head := x.2.2.1; let cENum := x.2.2.2.1
  let piNum := x.2.2.2.2.1; let cVNum := x.2.2.2.2.2
  let piTot := caps.1.1; let MMax := caps.2.1
  let centCap := piTot * MMax + 2
  let centRes := Countdown.run centFlag centStep (n * k)
    ((n * k, 0, 0, 0, 0, 1, n, k, centCap), (piNum, ePos, eNeg))
  let centOk := centRes.1.2.2.2.2.2.1
  let piNum1 := centRes.2.1; let ePos1 := centRes.2.2.1; let eNeg1 := centRes.2.2.2
  let vSqCap := k * MMax * MMax + 2
  let vSqRes := Countdown.run dcVSqFlag dcVSqStep (n * k)
    ((n * k, 0, 0, 0, k, vSqCap), (ePos1, eNeg1, List.replicate n 0))
  let ePos2 := vSqRes.2.1; let eNeg2 := vSqRes.2.2.1; let vSq := vSqRes.2.2.2
  let totSq := (List.range n).foldl (dcTotSqStep (n, piNum1, vSq)) 0
  let kapNumEff := if kapN = 0 then 512 * piTot else 512 * kapN
  let kapDenEff := if kapN = 0 then 1 else kapD
  let balInit := if 1 ≤ totSq then 1 else 0
  let balOk := (List.range n).foldl
    (dcBalCheckStep ((n, kapDenEff * piTot, kapNumEff * totSq), vSq)) balInit
  let roundFlat : RoundCoreFlat :=
    (((n, m, U, k, den), (kapNumEff, kapDenEff, delta, U)),
     (tail, head, piNum1, cVNum, cENum, ePos2, eNeg2))
  ((centOk, balOk), (roundFlat, xs2))

private abbrev CheckRest :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private noncomputable def dcCheckStage1Reg :
    VerifiedRegion (fun u : DcMidState =>
      let k := u.1.2.1; let den := u.1.2.2
      let ePos := u.2.1.1; let eNeg := u.2.1.2
      let x := u.2.2.1; let caps := u.2.2.2.1; let xs2 := u.2.2.2.2
      let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
      let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
      let tail := x.2.1; let head := x.2.2.1; let cENum := x.2.2.2.1
      let piNum := x.2.2.2.2.1; let cVNum := x.2.2.2.2.2
      let piTot := caps.1.1; let MMax := caps.2.1
      let centRes := Countdown.run centFlag centStep (n * k)
        ((n * k, 0, 0, 0, 0, 1, n, k, piTot * MMax + 2), (piNum, ePos, eNeg))
      let centOk := centRes.1.2.2.2.2.2.1
      let vSqRes := Countdown.run dcVSqFlag dcVSqStep (n * k)
        ((n * k, 0, 0, 0, k, k * MMax * MMax + 2), (centRes.2.2.1, centRes.2.2.2, List.replicate n 0))
      ((centOk, centRes.2.1, vSqRes.2.1, vSqRes.2.2.1, vSqRes.2.2.2),
       (((n, m, U, delta, kapN, kapD, k, den, piTot, MMax),
         (tail, head, cENum, cVNum, xs2)) : CheckRest))) :=
  ((verified_moving_action (fun u : DcMidState =>
      let k := u.1.2.1; let den := u.1.2.2
      let ePos := u.2.1.1; let eNeg := u.2.1.2
      let x := u.2.2.1; let caps := u.2.2.2.1; let xs2 := u.2.2.2.2
      let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
      let delta := x.1.2.2.2.1; let kapN := x.1.2.2.2.2.1; let kapD := x.1.2.2.2.2.2
      let tail := x.2.1; let head := x.2.2.1; let cENum := x.2.2.2.1
      let piNum := x.2.2.2.2.1; let cVNum := x.2.2.2.2.2
      let piTot := caps.1.1; let MMax := caps.2.1
      ((((n * k, 0, 0, 0, 0, 1, n, k, piTot * MMax + 2), (piNum, ePos, eNeg)) : CentState),
       (((n, m, U, delta, kapN, kapD, k, den, piTot, MMax),
         (tail, head, cENum, cVNum, xs2)) : CheckRest))))
    |>.thenDo (centLoopReg.first CheckRest)
    |>.thenDo (verified_moving_action (fun z : CentState × CheckRest =>
      let cr := z.1; let r := z.2
      let n := r.1.1
      (n, (cr.1.2.2.2.2.2.1, cr.2.1, cr.2.2.1, cr.2.2.2, r))))
    |>.thenDo (BlockFlow.Word.Applications.Multi.zerosRegion.first (ℕ × List ℕ × List ℕ × List ℕ × CheckRest))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (ℕ × List ℕ × List ℕ × List ℕ × CheckRest) =>
        let out0 := z.1; let centOk := z.2.1; let piN1 := z.2.2.1
        let ePos1 := z.2.2.2.1; let eNeg1 := z.2.2.2.2.1; let r := z.2.2.2.2.2
        let n := r.1.1; let k := r.1.2.2.2.2.2.2.1; let MMax := r.1.2.2.2.2.2.2.2.2.2
        ((((n * k, 0, 0, 0, k, k * MMax * MMax + 2), (ePos1, eNeg1, out0)) : DcVSqState),
         (centOk, piN1, r))))
    |>.thenDo (dcVSqLoopReg.first (ℕ × List ℕ × CheckRest))
    |>.thenDo (verified_moving_action (fun z : DcVSqState × (ℕ × List ℕ × CheckRest) =>
      ((z.2.1, z.2.2.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2), z.2.2.2))))
    |>.congr (fun _ => rfl)

private theorem dcCheckStage1Reg_cost (u : DcMidState) :
    dcCheckStage1Reg.plan.cost u ≤ 6 * (u.2.2.1.1.1 * u.1.2.1) + 6 * u.2.2.1.1.1 + 20 := by
  dsimp only [dcCheckStage1Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, BlockFlow.Word.Applications.Multi.zerosRegion_cost]
  refine (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (centLoopReg_cost _) 1) 1) _) 1)
    (dcVSqLoopReg_cost _)) 1).trans ?_
  dsimp only
  omega

private noncomputable def dcCheckStage2Reg :
    VerifiedRegion (fun w : (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × CheckRest =>
      let centOk := w.1.1; let piN1 := w.1.2.1
      let ePos2 := w.1.2.2.1; let eNeg2 := w.1.2.2.2.1; let vSq := w.1.2.2.2.2
      let r := w.2
      let n := r.1.1; let m := r.1.2.1; let U := r.1.2.2.1
      let delta := r.1.2.2.2.1; let kapN := r.1.2.2.2.2.1; let kapD := r.1.2.2.2.2.2.1
      let k := r.1.2.2.2.2.2.2.1; let den := r.1.2.2.2.2.2.2.2.1
      let piTot := r.1.2.2.2.2.2.2.2.2.1
      let tail := r.2.1; let head := r.2.2.1; let cENum := r.2.2.2.1
      let cVNum := r.2.2.2.2.1; let xs2 := r.2.2.2.2.2
      let totSq := (List.range n).foldl (dcTotSqStep (n, piN1, vSq)) 0
      let kapNumEff := if kapN = 0 then 512 * piTot else 512 * kapN
      let kapDenEff := if kapN = 0 then 1 else kapD
      let balInit := if 1 ≤ totSq then 1 else 0
      let balOk := (List.range n).foldl
        (dcBalCheckStep ((n, kapDenEff * piTot, kapNumEff * totSq), vSq)) balInit
      let roundFlat : RoundCoreFlat :=
        (((n, m, U, k, den), (kapNumEff, kapDenEff, delta, U)),
         (tail, head, piN1, cVNum, cENum, ePos2, eNeg2))
      ((centOk, balOk), (roundFlat, xs2))) :=
  ((verified_moving_action
      (fun w : (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × CheckRest =>
        (((w.2.1.1, w.1.2.1, w.1.2.2.2.2), (0 : ℕ)),
         (w.1.1, w.1.2.2.1, w.1.2.2.2.1, w.2))))
    |>.thenDo (dcTotSqFoldReg.first (ℕ × List ℕ × List ℕ × CheckRest))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) × (ℕ × List ℕ × List ℕ × CheckRest) =>
        let piN1 := z.1.1.2.1; let vSq := z.1.1.2.2; let totSq := z.1.2
        let centOk := z.2.1; let ePos2 := z.2.2.1; let eNeg2 := z.2.2.2.1; let r := z.2.2.2.2
        let n := r.1.1; let kapN := r.1.2.2.2.2.1; let kapD := r.1.2.2.2.2.2.1
        let piTot := r.1.2.2.2.2.2.2.2.2.1
        let kapNumEff := if kapN = 0 then 512 * piTot else 512 * kapN
        let kapDenEff := if kapN = 0 then 1 else kapD
        let balInit := if 1 ≤ totSq then 1 else 0
        (((((n, kapDenEff * piTot, kapNumEff * totSq), vSq) : BalCheckCtx), balInit),
         (centOk, kapNumEff, kapDenEff, piN1, ePos2, eNeg2, r))))
    |>.thenDo (dcBalCheckFoldReg.first
      (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × CheckRest))
    |>.thenDo (verified_moving_action
      (fun z : (BalCheckCtx × ℕ) × (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × CheckRest) =>
        let balOk := z.1.2
        let centOk := z.2.1; let kapNumEff := z.2.2.1; let kapDenEff := z.2.2.2.1
        let piN1 := z.2.2.2.2.1; let ePos2 := z.2.2.2.2.2.1; let eNeg2 := z.2.2.2.2.2.2.1
        let r := z.2.2.2.2.2.2.2
        let n := r.1.1; let m := r.1.2.1; let U := r.1.2.2.1
        let delta := r.1.2.2.2.1; let k := r.1.2.2.2.2.2.2.1; let den := r.1.2.2.2.2.2.2.2.1
        let tail := r.2.1; let head := r.2.2.1; let cENum := r.2.2.2.1
        let cVNum := r.2.2.2.2.1; let xs2 := r.2.2.2.2.2
        let roundFlat : RoundCoreFlat :=
          (((n, m, U, k, den), (kapNumEff, kapDenEff, delta, U)),
           (tail, head, piN1, cVNum, cENum, ePos2, eNeg2))
        ((centOk, balOk), (roundFlat, xs2)))))
    |>.congr (fun _ => rfl)

private theorem dcCheckStage2Reg_cost
    (w : (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × CheckRest) :
    dcCheckStage2Reg.plan.cost w ≤ 8 * w.2.1.1 + 15 := by
  dsimp only [dcCheckStage2Reg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (4 * w.2.1.1 + 3)) + 1) + (4 * w.2.1.1 + 3)) + 1) ≤ _
  omega

private noncomputable def dcCheckAndAssembleReg : VerifiedRegion dcCheckAndAssembleFn :=
  (dcCheckStage1Reg |>.thenDo dcCheckStage2Reg) |>.congr (fun _ => rfl)

private theorem dcCheckAndAssembleReg_cost (u : DcMidState) :
    dcCheckAndAssembleReg.plan.cost u ≤ 6 * (u.2.2.1.1.1 * u.1.2.1) + 14 * u.2.2.1.1.1 + 35 := by
  dsimp only [dcCheckAndAssembleReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  refine (Nat.add_le_add (dcCheckStage1Reg_cost u) (dcCheckStage2Reg_cost _)).trans ?_
  dsimp only
  omega

private def dcFinalOkPred (w : (ℕ × ℕ) × (RoundCoreFlat × List ℕ)) : Prop :=
  w.1.1 = 1 ∧ w.1.2 = 1

private instance : DecidablePred dcFinalOkPred := fun w =>
  inferInstanceAs (Decidable (w.1.1 = 1 ∧ w.1.2 = 1))

private noncomputable def dcFinalOkProbe : CheckedProbe dcFinalOkPred :=
  compile_checked_probe(dcFinalOkPred)

private noncomputable def dcFinalBranchReg {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (fun w : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) =>
      if w.1.1 = 1 ∧ w.1.2 = 1 then roundRun w.2 else ((0, 1, [], []) : Output)) :=
  let rOk : VerifiedRegion (fun w : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) => roundRun w.2) :=
    ((verified_moving_action (fun w : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) => w.2))
      |>.thenDo roundReg).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) =>
      ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : (ℕ × ℕ) × (RoundCoreFlat × List ℕ) => (0 : ℕ)))
      |>.thenDo dcFailOutFromZeroReg).congr (fun _ => rfl)
  (VerifiedRegion.branch dcFinalOkPred dcFinalOkProbe rOk rFail).congr (fun _ => rfl)

private theorem dcFinalBranchReg_cost {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) (w : (ℕ × ℕ) × (RoundCoreFlat × List ℕ)) :
    (dcFinalBranchReg roundReg).plan.cost w ≤
      1 + (if w.1.1 = 1 ∧ w.1.2 = 1 then 1 + roundReg.plan.cost w.2 else 16) := by
  dsimp only [dcFinalBranchReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  unfold dcFinalOkPred
  have hf := dcFailOutFromZeroReg_cost 0
  split_ifs <;> omega

private noncomputable def dcEMaxBranchReg {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (fun u : DcMidState =>
      if u.1.1 ≤ u.2.2.2.1.2.1 then
        let w := dcCheckAndAssembleFn u
        if w.1.1 = 1 ∧ w.1.2 = 1 then roundRun w.2 else ((0, 1, [], []) : Output)
      else ((0, 1, [], []) : Output)) :=
  let rOk := (dcCheckAndAssembleReg |>.thenDo (dcFinalBranchReg roundReg)).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : DcMidState => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : DcMidState => (0 : ℕ)))
      |>.thenDo dcFailOutFromZeroReg).congr (fun _ => rfl)
  (VerifiedRegion.branch dcEMaxPred dcEMaxProbe rOk rFail).congr (fun _ => rfl)

private theorem dcEMaxBranchReg_cost {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) (u : DcMidState) :
    (dcEMaxBranchReg roundReg).plan.cost u ≤
      1 + (if u.1.1 ≤ u.2.2.2.1.2.1 then
        let w := dcCheckAndAssembleFn u
        6 * (u.2.2.1.1.1 * u.1.2.1) + 14 * u.2.2.1.1.1 + 36 +
          (if w.1.1 = 1 ∧ w.1.2 = 1 then 1 + roundReg.plan.cost w.2 else 16)
      else 16) := by
  dsimp only [dcEMaxBranchReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.branch_cost, VerifiedRegion.thenDo_cost,
    VerifiedRegion.action_cost]
  unfold dcEMaxPred
  have hf := dcFailOutFromZeroReg_cost 0
  have hca := dcCheckAndAssembleReg_cost u
  have hfb := dcFinalBranchReg_cost roundReg (dcCheckAndAssembleFn u)
  split_ifs at hfb ⊢ <;> omega

/-- Full pure functional verifier + rounding dispatch on `DcVerifyIn`. -/
def dcVerifyAndRoundFn (roundRun : RoundCoreFlat × List ℕ → Output)
    (z : DcVerifyIn) : Output :=
  let y := z.1; let x := z.2.1; let caps := z.2.2.1; let xs2 := z.2.2.2
  let k := (y.2.2.1.getD 1 (0, 0)).1
  let s : DcPreState := ((y.1, y.2.1, y.2.2.1.length, k, y.2.2.2.length), z)
  if dcPreCheckPred s then
    let u := dcExtractAndMaxFn s
    if u.1.1 ≤ caps.2.1 then
      let w := dcCheckAndAssembleFn u
      if w.1.1 = 1 ∧ w.1.2 = 1 then roundRun w.2 else (0, 1, [], [])
    else (0, 1, [], [])
  else (0, 1, [], [])

/-- Compiled `VerifiedRegion` for `dcVerifyAndRoundFn`. -/
noncomputable def dcVerifyAndRoundRegion {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (dcVerifyAndRoundFn roundRun) :=
  let rUnpack : VerifiedRegion (fun z : DcVerifyIn =>
      (((z.1.1, z.1.2.1, z.1.2.2.1.length, (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z) :
        DcPreState)) :=
    verified_moving_action (fun z : DcVerifyIn =>
      (((z.1.1, z.1.2.1, z.1.2.2.1.length, (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z) :
        DcPreState))
  let rOk := (dcExtractAndMaxReg |>.thenDo (dcEMaxBranchReg roundReg)).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : DcPreState => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : DcPreState => (0 : ℕ)))
      |>.thenDo dcFailOutFromZeroReg).congr (fun _ => rfl)
  (rUnpack |>.thenDo (VerifiedRegion.branch dcPreCheckPred dcPreCheckProbe rOk rFail)).congr
    (fun _ => rfl)

private theorem dcVerifyAndRoundRegion_cost {roundRun : RoundCoreFlat × List ℕ → Output}
    (roundReg : VerifiedRegion roundRun) (z : DcVerifyIn) :
    let k := (z.1.2.2.1.getD 1 (0, 0)).1
    let s : DcPreState := ((z.1.1, z.1.2.1, z.1.2.2.1.length, k, z.1.2.2.2.length), z)
    (dcVerifyAndRoundRegion roundReg).plan.cost z ≤
      2 + (if dcPreCheckPred s then
        let u := dcExtractAndMaxFn s
        10 * (z.2.1.1.1 * k) + 21 +
          (if u.1.1 ≤ z.2.2.1.2.1 then
            let w := dcCheckAndAssembleFn u
            6 * (z.2.1.1.1 * k) + 14 * z.2.1.1.1 + 36 +
              (if w.1.1 = 1 ∧ w.1.2 = 1 then 1 + roundReg.plan.cost w.2 else 16)
          else 16)
      else 16) := by
  dsimp only [dcVerifyAndRoundRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.branch_cost,
    VerifiedRegion.action_cost]
  set k := (z.1.2.2.1.getD 1 (0, 0)).1
  set s : DcPreState := ((z.1.1, z.1.2.1, z.1.2.2.1.length, k, z.1.2.2.2.length), z)
  have hf := dcFailOutFromZeroReg_cost 0
  have hex := dcExtractAndMaxReg_cost s
  change dcExtractAndMaxReg.plan.cost s ≤ 10 * (z.2.1.1.1 * k) + 20 at hex
  have hem := dcEMaxBranchReg_cost roundReg (dcExtractAndMaxFn s)
  have h1 : (dcExtractAndMaxFn s).2.2.1.1.1 = z.2.1.1.1 := rfl
  have h2 : (dcExtractAndMaxFn s).1.2.1 = k := rfl
  have h3 : (dcExtractAndMaxFn s).2.2.2.1.2.1 = z.2.2.1.2.1 := rfl
  rw [h1, h2, h3] at hem
  dsimp only at hem
  split_ifs at hem ⊢ <;> omega

/-! ## 5. Full End-to-End Pipeline (`dcFullRunFn`, `dcFullRegionImpl`) -/

private def dcPrepStageFn (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (p : List ℕ × List ℕ) : (DirectedSpectralFlat × List ℕ) × (DirectedCutFlat × DcCaps × List ℕ) :=
  let x := parseDirectedCut p.1
  let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  let specFlat := cutToSpectralFlat x
  let xs1 := dcSliceBits 0 caps.1.2.1 p.2
  let xs2 := dcSliceBits caps.1.2.1 caps.2.2.2 p.2
  ((specFlat, xs1), (x, caps, xs2))

private noncomputable def dcPrepStageRegion (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ) :
    VerifiedRegion (dcPrepStageFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr) :=
  ((parseDirectedCutRegion.first (List ℕ))
    |>.thenDo ((dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).first (List ℕ))
    |>.thenDo (verified_moving_action (fun z : (DirectedCutFlat × DcCaps) × List ℕ =>
      (z.1.1, (z.1.2, z.2))))
    |>.thenDo (cutToSpectralFlatKeepRegion.first (DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × DirectedSpectralFlat) × (DcCaps × List ℕ) =>
        ((((0 : ℕ), z.2.1.1.2.1), z.2.2), (z.1.1, z.1.2, z.2.1))))
    |>.thenDo (dcSliceBitWinReg.first (DirectedCutFlat × DirectedSpectralFlat × DcCaps))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × (DirectedCutFlat × DirectedSpectralFlat × DcCaps) =>
        let xs := z.1.1.2; let xs1 := z.1.2
        let x := z.2.1; let specFlat := z.2.2.1; let caps := z.2.2.2
        (((caps.1.2.1, caps.2.2.2), xs), (x, specFlat, caps, xs1))))
    |>.thenDo (dcSliceBitWinReg.first
      (DirectedCutFlat × DirectedSpectralFlat × DcCaps × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (DirectedCutFlat × DirectedSpectralFlat × DcCaps × List ℕ) =>
        let xs2 := z.1.2
        let x := z.2.1; let specFlat := z.2.2.1; let caps := z.2.2.2.1; let xs1 := z.2.2.2.2
        ((specFlat, xs1), (x, caps, xs2)))))
    |>.congr (fun _ => rfl)

private theorem dcPrepStageRegion_cost (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (p : List ℕ × List ℕ) :
    let x := parseDirectedCut p.1
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
    let n := x.1.1; let m := x.1.2.1; let U := x.1.2.2.1
    let R_S := 2 * (2 + n + m + U * (2 * ((m + 1) * n * (n + 2) * U * U * U * U)))
    (dcPrepStageRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost p ≤
      16 * n + 18 * m + 2 * R_S.log2 + 2 * caps.2.2.1.log2 +
        3 * caps.1.2.1 + 3 * caps.2.2.2 +
        2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 135 := by
  have hp := parseDirectedCutRegion_cost p.1
  have hc := dcComputeCapsKeepRegion_cost C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (parseDirectedCut p.1)
  have hl := cutToSpectralFlatKeepRegion_cost (parseDirectedCut p.1)
  dsimp only [dcPrepStageRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set x := parseDirectedCut p.1
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hn_eq : p.1.getD 3 0 = x.1.1 := rfl
  have hm_eq : p.1.getD 4 0 = x.1.2.1 := rfl
  rw [hn_eq, hm_eq] at hp
  change ((((((((parseDirectedCutRegion.plan.cost p.1 +
    (dcComputeCapsKeepRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost x) + 1) +
    cutToSpectralFlatKeepRegion.plan.cost x) + 1) +
    (3 * caps.1.2.1 + 4)) + 1) + (3 * caps.2.2.2 + 4)) + 1) ≤ _
  omega

/-- Full pure functional Theorem 2 pipeline parameterized by `solveRun` and `roundRun`. -/
def dcFullRunFn (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (p : List ℕ × List ℕ) : Output :=
  let prep := dcPrepStageFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr p
  let ySolve := solveRun prep.1
  dcVerifyAndRoundFn roundRun (ySolve, prep.2)

/-- Compiled `VerifiedRegion` for `dcFullRunFn`. -/
noncomputable def dcFullRegionImpl (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun) :
    VerifiedRegion (dcFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun) :=
  ((dcPrepStageRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr)
    |>.thenDo (solveReg.first (DirectedCutFlat × DcCaps × List ℕ))
    |>.thenDo (dcVerifyAndRoundRegion roundReg))
    |>.congr (fun _ => rfl)

private theorem dcFullRegionImpl_cost_eq (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (p : List ℕ × List ℕ) :
    let prep := dcPrepStageFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr p
    let ySolve := solveRun prep.1
    (dcFullRegionImpl C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg).plan.cost p =
      (dcPrepStageRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost p +
      solveReg.plan.cost prep.1 +
      (dcVerifyAndRoundRegion roundReg).plan.cost (ySolve, prep.2) := by
  dsimp only [dcFullRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost]

/-! ## 6. Verifier Soundness & Completeness, Polylog Cap Bounds, Cost, Risk, and Theorem 2 -/

private theorem dcPiTot_eq (d : DirectedCutData) :
    (List.range d.n).foldl (fun acc v => acc + (List.ofFn d.piNum).getD v 0) 0 = d.piTotal := by
  rw [dcFoldl_range_sum_eq]
  unfold DirectedCutData.piTotal
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]

/-- Canonical `RoundCoreData` built from `d : DirectedCutData` and solver output `ySolve`. -/
private def dcBuildRoundCore (d : DirectedCutData) (ySolve : Output) : RoundCoreData where
  d := d
  k := Output.embedDim ySolve
  embedDen := ySolve.2.1
  embedPos v j := (ySolve.2.2.2.getD (v.val * Output.embedDim ySolve + j.val) (0, 0)).1
  embedNeg v j := (ySolve.2.2.2.getD (v.val * Output.embedDim ySolve + j.val) (0, 0)).2
  kapNum := if d.kappaNum = 0 then 512 * d.piTotal else 512 * d.kappaNum
  kapDen := if d.kappaNum = 0 then 1 else d.kappaDen
  deltaNum := d.delta
  deltaDen := d.U

private theorem dcBuildRoundCore_toEmbedding (d : DirectedCutData) (ySolve : Output) :
    (dcBuildRoundCore d ySolve).toEmbedding =
      Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve := by
  funext v j
  rfl

private theorem dcBuildRoundCore_kappaReal (d : DirectedCutData) (ySolve : Output) :
    (dcBuildRoundCore d ySolve).kappaReal = 512 * d.effKappa := by
  unfold RoundCoreData.kappaReal dcBuildRoundCore DirectedCutData.effKappa DirectedCutData.κ
  dsimp only
  split_ifs with h0
  · push_cast; ring
  · push_cast; ring

private theorem dcBuildRoundCore_deltaReal (d : DirectedCutData) (ySolve : Output) :
    (dcBuildRoundCore d ySolve).deltaReal = d.δ := rfl

private theorem dc_extract_ePos_eq (d : DirectedCutData) (ySolve : Output)
    (hk : 1 ≤ Output.embedDim ySolve) :
    (List.range (d.n * Output.embedDim ySolve)).map (fun i => (ySolve.2.2.2.getD i (0, 0)).1) =
      (dcBuildRoundCore d ySolve).embedPosFlat := by
  set k := Output.embedDim ySolve
  apply List.ext_getElem (by simp [RoundCoreData.embedPosFlat, dcBuildRoundCore, k])
  intro idx h1 _
  have hlt : idx < d.n * k := by simpa using h1
  have hdiv : idx / k < d.n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
  have hmod : idx % k < k := Nat.mod_lt idx (by omega)
  have hrec : idx / k * k + idx % k = idx := by
    have := Nat.div_add_mod idx k; rw [Nat.mul_comm] at this; exact this
  simp only [RoundCoreData.embedPosFlat, dcBuildRoundCore, List.getElem_map, List.getElem_range]
  rw [dif_pos ⟨hdiv, hmod⟩]
  simp only [k] at hrec ⊢
  rw [hrec]

private theorem dc_extract_eNeg_eq (d : DirectedCutData) (ySolve : Output)
    (hk : 1 ≤ Output.embedDim ySolve) :
    (List.range (d.n * Output.embedDim ySolve)).map (fun i => (ySolve.2.2.2.getD i (0, 0)).2) =
      (dcBuildRoundCore d ySolve).embedNegFlat := by
  set k := Output.embedDim ySolve
  apply List.ext_getElem (by simp [RoundCoreData.embedNegFlat, dcBuildRoundCore, k])
  intro idx h1 _
  have hlt : idx < d.n * k := by simpa using h1
  have hdiv : idx / k < d.n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
  have hmod : idx % k < k := Nat.mod_lt idx (by omega)
  have hrec : idx / k * k + idx % k = idx := by
    have := Nat.div_add_mod idx k; rw [Nat.mul_comm] at this; exact this
  simp only [RoundCoreData.embedNegFlat, dcBuildRoundCore, List.getElem_map, List.getElem_range]
  rw [dif_pos ⟨hdiv, hmod⟩]
  simp only [k] at hrec ⊢
  rw [hrec]

/-- Shared real-algebra bridge relating the integer `vSqList` / `totSq` folds to
`vecNormSq` and `normSq` of `I := dcBuildRoundCore d ySolve`. -/
private theorem dc_vSq_totSq_real (d : DirectedCutData) (h : d.Valid) (ySolve : Output)
    (hden_pos : 1 ≤ ySolve.2.1) :
    let k := Output.embedDim ySolve
    let I := dcBuildRoundCore d ySolve
    let ePos := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).1
    let eNeg := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).2
    let vSqList := (List.range d.n).map fun v =>
      (List.range k).foldl (fun acc j =>
        let diff := dcAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
        acc + diff * diff) 0
    let totSq := (List.range d.n).foldl (dcTotSqStep (d.n, List.ofFn d.piNum, vSqList)) 0
    (∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v)) ∧
    (totSq : ℝ) = (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding := by
  intro k I ePos eNeg vSqList totSq
  have hePos_get : ∀ v : Fin d.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos, I, dcBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  have heNeg_get : ∀ v : Fin d.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg, I, dcBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  have hpi_get : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hvSq_get : ∀ v : Fin d.n,
      vSqList.getD v.val 0 = ∑ j : Fin k, (dcAbsDiff (I.embedPos v j) (I.embedNeg v j)) ^ 2 := by
    intro v
    dsimp only [vSqList]
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
    rw [dcFoldl_range_sum_eq]
    refine Finset.sum_congr rfl fun j _ => by rw [hePos_get v j, heNeg_get v j]; ring
  have hden_ne : (I.embedDen : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hden_pos
  have hvSq_real : ∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) := by
    intro v
    rw [hvSq_get v]
    unfold vecNormSq RoundCoreData.toEmbedding
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dcAbsDiff_sq_real, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hden_ne)]
  have htotSq_eq : totSq = ∑ v : Fin d.n, d.piNum v * vSqList.getD v.val 0 := by
    have hstep : dcTotSqStep (d.n, List.ofFn d.piNum, vSqList) =
        fun acc v => acc + (List.ofFn d.piNum).getD v 0 * vSqList.getD v 0 := rfl
    dsimp only [totSq]
    rw [hstep, dcFoldl_range_sum_eq]
    exact Finset.sum_congr rfl fun v _ => by rw [hpi_get v]
  have hpiT_ne : (d.piTotal : ℝ) ≠ 0 := by
    have := (h.toSpectralData_valid h.U_pos le_rfl).piTotal_pos
    exact_mod_cast Nat.ne_of_gt this
  have htotSq_real : (totSq : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding := by
    rw [htotSq_eq]
    unfold normSq
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    change (d.piNum v : ℝ) * (vSqList.getD v.val 0 : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
        (((d.piNum v : ℝ) / (d.piTotal : ℝ)) * vecNormSq (I.toEmbedding v))
    rw [hvSq_real v]
    have hmul : (d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ)) = (d.piNum v : ℝ) :=
      mul_div_cancel₀ _ hpiT_ne
    calc (d.piNum v : ℝ) * ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v))
        = ((d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ))) *
            ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v)) := by rw [hmul]
      _ = (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
            (((d.piNum v : ℝ) / (d.piTotal : ℝ)) * vecNormSq (I.toEmbedding v)) := by ring
  exact ⟨hvSq_real, htotSq_real⟩

/-- **Verifier Soundness**: whenever all three integer checks pass on
`(ySolve, (DirectedCutData.toFlat d, caps, xs2))`, `I := dcBuildRoundCore d ySolve` is provably
`I.Valid` with `I.toFlat = w.2.1`, `I.k ≤ kMax`, and `I.R ≤ RMax` (on ANY `ySolve : Output`). -/
private theorem dc_verifier_sound (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (d : DirectedCutData) (h : d.Valid) (ySolve : Output) (xs2 : List ℕ) :
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let z : DcVerifyIn := (ySolve, (DirectedCutData.toFlat d, caps, xs2))
    let k := (ySolve.2.2.1.getD 1 (0, 0)).1
    let s : DcPreState := ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length), z)
    let u := dcExtractAndMaxFn s
    let w := dcCheckAndAssembleFn u
    dcPreCheckPred s → u.1.1 ≤ caps.2.1 → w.1.1 = 1 → w.1.2 = 1 →
      let I := dcBuildRoundCore d ySolve
      I.Valid ∧ I.toFlat = w.2.1 ∧ I.k ≤ caps.1.2.2 ∧ I.R ≤ caps.2.2.1 := by
  intro caps z k s u w hpre hemax hcent hbal
  set I := dcBuildRoundCore d ySolve
  have hn1 : 1 ≤ d.n := by have := h.n_ge_two; omega
  have hden_pos : 1 ≤ ySolve.2.1 := hpre.2.1
  have hden_le : ySolve.2.1 ≤ caps.2.1 := hpre.2.2.1
  have hk_pos : 1 ≤ k := hpre.2.2.2.2.1
  have hk_le : k ≤ caps.1.2.2 := hpre.2.2.2.2.2.1
  have hpiTot_eq : caps.1.1 = d.piTotal := dcPiTot_eq d
  set ePos := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).1
  set eNeg := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).2
  have heMax_all : ∀ idx < d.n * k, ePos.getD idx 0 ≤ caps.2.1 ∧ eNeg.getD idx 0 ≤ caps.2.1 := by
    have hfold : (List.range (d.n * k)).foldl
        (fun acc i => max acc (max (ePos.getD i 0) (eNeg.getD i 0))) 0 ≤ caps.2.1 := hemax
    rw [dcFoldl_range_max_le] at hfold
    intro idx hidx
    exact max_le_iff.mp (hfold idx hidx)
  have hePos_get : ∀ v : Fin d.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos, I, dcBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    rfl
  have heNeg_get : ∀ v : Fin d.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg, I, dcBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    rfl
  have hpi_get : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have hcent_loop := centLoop_eq d.n k caps.1.1 caps.2.1 hn1 hk_pos
    (List.ofFn d.piNum) ePos eNeg (by rw [hpiTot_eq]; exact dcPiTot_eq d) heMax_all
  have hvsq_loop := dcVSqLoop_eq d.n k caps.2.1 hk_pos ePos eNeg heMax_all
  have hcent_nat : ∀ j : Fin k,
      ∑ v : Fin d.n, d.piNum v * I.embedPos v j = ∑ v : Fin d.n, d.piNum v * I.embedNeg v j := by
    have hall := hcent_loop.2.2.2.mp hcent
    intro j
    have hj := hall j.val j.isLt
    rw [dcFoldl_range_sum_eq, dcFoldl_range_sum_eq] at hj
    refine (Finset.sum_congr rfl fun v _ => ?_).symm.trans (hj.trans (Finset.sum_congr rfl fun v _ => ?_))
    · rw [hpi_get v, hePos_get v j]
    · rw [hpi_get v, heNeg_get v j]
  have hcent_int : ∀ j : Fin I.k,
      ∑ v : Fin d.n, (d.piNum v : ℤ) * ((I.embedPos v j : ℤ) - (I.embedNeg v j : ℤ)) = 0 := by
    intro j
    have heqZ : (∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedPos v j : ℤ)) =
        ∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedNeg v j : ℤ) := by
      exact_mod_cast hcent_nat j
    calc ∑ v : Fin d.n, (d.piNum v : ℤ) * ((I.embedPos v j : ℤ) - (I.embedNeg v j : ℤ))
        = (∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedPos v j : ℤ)) -
          (∑ v : Fin d.n, (d.piNum v : ℤ) * (I.embedNeg v j : ℤ)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := sub_eq_zero.mpr heqZ
  set vSqList := (List.range d.n).map fun v =>
    (List.range k).foldl (fun acc j =>
      let diff := dcAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
      acc + diff * diff) 0
  set totSq := (List.range d.n).foldl (dcTotSqStep (d.n, List.ofFn d.piNum, vSqList)) 0
  have hvSq_real : ∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) :=
    (dc_vSq_totSq_real d h ySolve hden_pos).1
  have htotSq_real : (totSq : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding :=
    (dc_vSq_totSq_real d h ySolve hden_pos).2
  have hbal_eq : (List.range d.n).foldl
      (dcBalCheckStep ((d.n, I.kapDen * d.piTotal, I.kapNum * totSq), vSqList))
      (if 1 ≤ totSq then 1 else 0) = 1 := by
    have hres_eq : w.1.2 = (List.range d.n).foldl
        (dcBalCheckStep ((d.n, I.kapDen * d.piTotal, I.kapNum * totSq), vSqList))
        (if 1 ≤ totSq then 1 else 0) := by
      dsimp only [w, dcCheckAndAssembleFn, u, dcExtractAndMaxFn, s, z, DirectedCutData.toFlat]
      rw [hcent_loop.1, hcent_loop.2.1, hcent_loop.2.2.1, hvsq_loop.2.2, hpiTot_eq]
      rfl
    rwa [← hres_eq]
  have hbal_iff := (dcBalCheckFold_eq d.n (I.kapDen * d.piTotal) (I.kapNum * totSq) vSqList
    (if 1 ≤ totSq then 1 else 0) (by split_ifs <;> simp)).mp hbal_eq
  have htot_pos : 1 ≤ totSq := by
    by_contra h0
    have : (if 1 ≤ totSq then (1 : ℕ) else 0) = 0 := if_neg h0
    rw [this] at hbal_iff; omega
  have hpiT_pos : (0 : ℝ) < (d.piTotal : ℝ) := by exact_mod_cast h.piTotal_pos
  have hden_rpos : (0 : ℝ) < (I.embedDen : ℝ) := by exact_mod_cast hden_pos
  have hnorm_pos : 0 < normSq (d.toMeasure h) I.toEmbedding := by
    have h1 : (0 : ℝ) < (totSq : ℝ) := by exact_mod_cast htot_pos
    rw [htotSq_real] at h1
    have hmul : (0 : ℝ) < (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 := by positivity
    exact pos_of_mul_pos_right h1 (le_of_lt hmul)
  have hkapDen_pos : 1 ≤ I.kapDen := by
    dsimp only [I, dcBuildRoundCore]; split_ifs; exact le_rfl; exact h.kappaDen_pos
  have hkapDen_le : I.kapDen ≤ I.kapNum := by
    dsimp only [I, dcBuildRoundCore]
    split_ifs with h0
    · have := h.piTotal_pos; omega
    · have := h.kappa_ge_one h0; omega
  have hbal_real : ∀ v : Fin d.n,
      vecNormSq (I.toEmbedding v) / normSq (d.toMeasure h) I.toEmbedding ≤ I.kappaReal := by
    intro v
    have hnat := hbal_iff.2 v.val v.isLt
    have hR : ((I.kapDen * d.piTotal * vSqList.getD v.val 0 : ℕ) : ℝ) ≤
        ((I.kapNum * totSq : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    rw [hvSq_real v, htotSq_real] at hR
    unfold RoundCoreData.kappaReal
    have hkd_pos : (0 : ℝ) < (I.kapDen : ℝ) := by exact_mod_cast hkapDen_pos
    rw [div_le_div_iff₀ hnorm_pos hkd_pos]
    have hfac : (0 : ℝ) < (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 := by positivity
    have hR' : ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
        (vecNormSq (I.toEmbedding v) * (I.kapDen : ℝ)) ≤
        ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
        ((I.kapNum : ℝ) * normSq (d.toMeasure h) I.toEmbedding) := by
      have hL : ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
          (vecNormSq (I.toEmbedding v) * (I.kapDen : ℝ)) =
          (I.kapDen : ℝ) * (d.piTotal : ℝ) * ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v)) := by
        ring
      have hRr : ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
          ((I.kapNum : ℝ) * normSq (d.toMeasure h) I.toEmbedding) =
          (I.kapNum : ℝ) * ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
            normSq (d.toMeasure h) I.toEmbedding) := by ring
      rw [hL, hRr]; exact hR
    exact le_of_mul_le_mul_left hR' hfac
  have hValid : I.Valid :=
    { d_valid := h
      k_pos := hk_pos
      embedDen_pos := hden_pos
      kapDen_pos := hkapDen_pos
      kapDen_le_kapNum := hkapDen_le
      deltaNum_pos := h.delta_pos
      deltaDen_pos := h.U_pos
      centred_int := hcent_int
      nonzero := hnorm_pos
      balanced := hbal_real }
  have htoFlat : I.toFlat = w.2.1 := by
    have heP : ePos = I.embedPosFlat := dc_extract_ePos_eq d ySolve hk_pos
    have heN : eNeg = I.embedNegFlat := dc_extract_eNeg_eq d ySolve hk_pos
    dsimp only [w, dcCheckAndAssembleFn, u, dcExtractAndMaxFn, s, z, DirectedCutData.toFlat]
    rw [hcent_loop.1, hcent_loop.2.1, hcent_loop.2.2.1, hvsq_loop.1, hvsq_loop.2.1, hpiTot_eq,
      heP, heN]
    rfl
  have hembMax_le : I.embedMax ≤ caps.2.1 := by
    unfold RoundCoreData.embedMax
    refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
    have hjlt : j.val < k := j.isLt
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    have h1 := heMax_all (v.val * k + j.val) hidx
    rw [hePos_get v ⟨j.val, hjlt⟩, heNeg_get v ⟨j.val, hjlt⟩] at h1
    exact max_le h1.1 h1.2
  have hR_le : I.R ≤ caps.2.2.1 := by
    unfold RoundCoreData.R
    have hkn : I.kapNum ≤ 512 * d.piTotal + 512 * d.kappaNum := by
      dsimp only [I, dcBuildRoundCore]; split_ifs <;> omega
    have hkd : I.kapDen ≤ d.kappaDen + 1 := by
      dsimp only [I, dcBuildRoundCore]; split_ifs <;> omega
    change 128 + d.R + 2 * k + ySolve.2.1 + I.kapNum + I.kapDen + d.delta + d.U + I.embedMax ≤
      128 + d.R + 2 * caps.1.2.2 + 2 * caps.2.1 + 512 * caps.1.1 +
        512 * d.kappaNum + d.kappaDen + d.delta + d.U + 1
    rw [hpiTot_eq]
    omega
  exact ⟨hValid, htoFlat, hk_le, hR_le⟩

/-- **Verifier Completeness**: whenever `ySolve` is accepted by `SpectralSolveInput.accepts` on
`cutToSpectral d` and satisfies the `inputMetric` and `embedDim` caps, ALL three integer checks
in `dcVerifyAndRoundFn` pass! -/
private theorem dc_verifier_complete (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (d : DirectedCutData) (h : d.Valid) (ySolve : Output) (xs2 : List ℕ)
    (hflag : ySolve.1 = 1)
    (hacc : SpectralSolveInput.accepts ⟨cutToSpectral d, cutToSpectral_valid h⟩ ySolve)
    (hmet : inputMetric ySolve ≤
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)).2.1)
    (hdim : Output.embedDim ySolve ≤
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)).1.2.2) :
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let z : DcVerifyIn := (ySolve, (DirectedCutData.toFlat d, caps, xs2))
    let k := (ySolve.2.2.1.getD 1 (0, 0)).1
    let s : DcPreState := ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length), z)
    let u := dcExtractAndMaxFn s
    let w := dcCheckAndAssembleFn u
    dcPreCheckPred s ∧ u.1.1 ≤ caps.2.1 ∧ w.1.1 = 1 ∧ w.1.2 = 1 := by
  intro caps z k s u w
  obtain ⟨hden_pos, hlen1, hk_pos, hlen2, hcent, hnorm_pos, hbal, _, _⟩ := hacc
  have hom := output_mem_le_inputMetric ySolve
  have hden_le : ySolve.2.1 ≤ caps.2.1 := hom.1.trans hmet
  have hpre : dcPreCheckPred s :=
    ⟨hflag, hden_pos, hden_le, hlen1, hk_pos, hdim, hlen2⟩
  set ePos := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).1
  set eNeg := (List.range (d.n * k)).map fun i => (ySolve.2.2.2.getD i (0, 0)).2
  have heMax_all : ∀ idx < d.n * k, ePos.getD idx 0 ≤ caps.2.1 ∧ eNeg.getD idx 0 ≤ caps.2.1 := by
    intro idx hidx
    have hlt2 : idx < ySolve.2.2.2.length := by rw [hlen2]; exact hidx
    have hmem : ySolve.2.2.2[idx] ∈ ySolve.2.2.2 := List.getElem_mem hlt2
    have hm := hom.2 _ hmem
    have hp : ePos.getD idx 0 = (ySolve.2.2.2[idx]).1 := by
      dsimp only [ePos]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hlt2]
    have hq : eNeg.getD idx 0 = (ySolve.2.2.2[idx]).2 := by
      dsimp only [eNeg]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hlt2]
    rw [hp, hq]
    exact ⟨hm.1.trans hmet, hm.2.trans hmet⟩
  have hemax : u.1.1 ≤ caps.2.1 := by
    dsimp only [u, dcExtractAndMaxFn, s, z, DirectedCutData.toFlat]
    rw [dcFoldl_range_max_le]
    intro idx hidx
    have h1 := heMax_all idx hidx
    exact max_le h1.1 h1.2
  have hn1 : 1 ≤ d.n := by have := h.n_ge_two; omega
  have hpiTot_eq : caps.1.1 = d.piTotal := dcPiTot_eq d
  have hpi_get : ∀ v : Fin d.n, (List.ofFn d.piNum).getD v.val 0 = d.piNum v := fun v => by
    rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  set I := dcBuildRoundCore d ySolve
  have hePos_get : ∀ v : Fin d.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos, I, dcBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    rfl
  have heNeg_get : ∀ v : Fin d.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < d.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ d.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg, I, dcBuildRoundCore]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    rfl
  have hcent_loop := centLoop_eq d.n k caps.1.1 caps.2.1 hn1 hk_pos
    (List.ofFn d.piNum) ePos eNeg (by rw [hpiTot_eq]; exact dcPiTot_eq d) heMax_all
  have hvsq_loop := dcVSqLoop_eq d.n k caps.2.1 hk_pos ePos eNeg heMax_all
  have hpiT_pos : (0 : ℝ) < (d.piTotal : ℝ) := by
    have := (h.toSpectralData_valid h.U_pos le_rfl).piTotal_pos
    exact_mod_cast this
  have hden_rpos : (0 : ℝ) < (ySolve.2.1 : ℝ) := by exact_mod_cast hden_pos
  have hcent_ok : w.1.1 = 1 := by
    change (Countdown.run centFlag centStep (d.n * k)
      ((d.n * k, 0, 0, 0, 0, 1, d.n, k, caps.1.1 * caps.2.1 + 2),
        (List.ofFn d.piNum, ePos, eNeg))).1.2.2.2.2.2.1 = 1
    rw [hcent_loop.2.2.2]
    intro j hj
    rw [dcFoldl_range_sum_eq, dcFoldl_range_sum_eq]
    have hcj : ∑ v : Fin d.n, (d.toMeasure h) v * I.toEmbedding v ⟨j, hj⟩ = 0 := by
      have h0 : ∑ v : Fin d.n, (d.toMeasure h) v *
          Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve v ⟨j, hj⟩ = 0 :=
        hcent ⟨j, hj⟩
      dsimp only [I]
      rw [dcBuildRoundCore_toEmbedding]
      exact h0
    have hsub : (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedPos v ⟨j, hj⟩ : ℝ)) -
        (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedNeg v ⟨j, hj⟩ : ℝ)) = 0 := by
      have hmul : ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
          (∑ v : Fin d.n, (d.toMeasure h) v * I.toEmbedding v ⟨j, hj⟩) = 0 := by
        rw [hcj, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hrew : ∑ v : Fin d.n, ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
            ((d.toMeasure h) v * I.toEmbedding v ⟨j, hj⟩) =
          (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedPos v ⟨j, hj⟩ : ℝ)) -
          (∑ v : Fin d.n, (d.piNum v : ℝ) * (I.embedNeg v ⟨j, hj⟩ : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        change ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
          (((d.piNum v : ℝ) / (d.piTotal : ℝ)) *
            (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ))) = _
        have h1 : (d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ)) = (d.piNum v : ℝ) :=
          mul_div_cancel₀ _ (ne_of_gt hpiT_pos)
        have h2 : (ySolve.2.1 : ℝ) *
            (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ)) =
            (I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ) :=
          mul_div_cancel₀ _ (ne_of_gt hden_rpos)
        calc ((d.piTotal : ℝ) * (ySolve.2.1 : ℝ)) *
              (((d.piNum v : ℝ) / (d.piTotal : ℝ)) *
                (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ)))
            = ((d.piTotal : ℝ) * ((d.piNum v : ℝ) / (d.piTotal : ℝ))) *
              ((ySolve.2.1 : ℝ) *
                (((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) / (ySolve.2.1 : ℝ))) := by
              ring
          _ = (d.piNum v : ℝ) * ((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) := by
              rw [h1, h2]
          _ = (d.piNum v : ℝ) * (I.embedPos v ⟨j, hj⟩ : ℝ) -
              (d.piNum v : ℝ) * (I.embedNeg v ⟨j, hj⟩ : ℝ) := by ring
      rwa [hrew] at hmul
    have heqR : ((∑ v : Fin d.n, d.piNum v * I.embedPos v ⟨j, hj⟩ : ℕ) : ℝ) =
        ((∑ v : Fin d.n, d.piNum v * I.embedNeg v ⟨j, hj⟩ : ℕ) : ℝ) := by
      push_cast; exact sub_eq_zero.mp hsub
    have heqN : ∑ v : Fin d.n, d.piNum v * I.embedPos v ⟨j, hj⟩ =
        ∑ v : Fin d.n, d.piNum v * I.embedNeg v ⟨j, hj⟩ := Nat.cast_injective heqR
    refine (Finset.sum_congr rfl fun v _ => ?_).trans
      (heqN.trans (Finset.sum_congr rfl fun v _ => ?_))
    · rw [hpi_get v]; exact congrArg (d.piNum v * ·) (hePos_get v ⟨j, hj⟩)
    · rw [hpi_get v]; exact congrArg (d.piNum v * ·) (heNeg_get v ⟨j, hj⟩).symm
  set vSqList := (List.range d.n).map fun v =>
    (List.range k).foldl (fun acc j =>
      let diff := dcAbsDiff (ePos.getD (v * k + j) 0) (eNeg.getD (v * k + j) 0)
      acc + diff * diff) 0
  set totSq := (List.range d.n).foldl (dcTotSqStep (d.n, List.ofFn d.piNum, vSqList)) 0
  have hvSq_real : ∀ v : Fin d.n,
      (vSqList.getD v.val 0 : ℝ) = (I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) :=
    (dc_vSq_totSq_real d h ySolve hden_pos).1
  have htotSq_real : (totSq : ℝ) =
      (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 * normSq (d.toMeasure h) I.toEmbedding :=
    (dc_vSq_totSq_real d h ySolve hden_pos).2
  have hnorm_pos' : 0 < normSq (d.toMeasure h) I.toEmbedding := by
    have h0 : 0 < normSq (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve) := hnorm_pos
    dsimp only [I]
    rwa [dcBuildRoundCore_toEmbedding]
  have htot_pos : 1 ≤ totSq := by
    have hR : (0 : ℝ) < (totSq : ℝ) := by
      rw [htotSq_real]; positivity
    have hN : 0 < totSq := by exact_mod_cast hR
    omega
  have hbal_ok : w.1.2 = 1 := by
    have hres_eq : w.1.2 = (List.range d.n).foldl
        (dcBalCheckStep ((d.n, I.kapDen * d.piTotal, I.kapNum * totSq), vSqList))
        (if 1 ≤ totSq then 1 else 0) := by
      dsimp only [w, dcCheckAndAssembleFn, u, dcExtractAndMaxFn, s, z, DirectedCutData.toFlat]
      rw [hcent_loop.1, hcent_loop.2.1, hcent_loop.2.2.1, hvsq_loop.2.2, hpiTot_eq]
      rfl
    rw [hres_eq, dcBalCheckFold_eq d.n (I.kapDen * d.piTotal) (I.kapNum * totSq) vSqList
      (if 1 ≤ totSq then 1 else 0) (by split_ifs <;> simp)]
    refine ⟨if_pos htot_pos, fun v hv => ?_⟩
    have hv_bal := hbal.2 ⟨v, hv⟩
    rw [cutToSpectral_measure_eq h, cutToSpectral_eps_eq h, cutToSpectral_effKappa_eq] at hv_bal
    have hkap_eq : 8 * d.effKappa / ((1 / 2 : ℝ) / 32) = I.kappaReal := by
      rw [dcBuildRoundCore_kappaReal]; ring
    rw [hkap_eq] at hv_bal
    have hv_bal' : vecNormSq (normalizeEmbed (d.toMeasure h) I.toEmbedding ⟨v, hv⟩) ≤ I.kappaReal := by
      have h0 : vecNormSq (normalizeEmbed (d.toMeasure h)
          (Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve) ⟨v, hv⟩) ≤ I.kappaReal :=
        hv_bal
      dsimp only [I]
      rwa [dcBuildRoundCore_toEmbedding]
    have hvn : vecNormSq (normalizeEmbed (d.toMeasure h) I.toEmbedding ⟨v, hv⟩) =
        vecNormSq (I.toEmbedding ⟨v, hv⟩) / normSq (d.toMeasure h) I.toEmbedding :=
      vecNormSq_normalizeEmbed (d.toMeasure h) hnorm_pos' ⟨v, hv⟩
    rw [hvn] at hv_bal'
    have hkd_pos : (0 : ℝ) < (I.kapDen : ℝ) := by
      dsimp only [I, dcBuildRoundCore]; split_ifs
      · norm_num
      · exact_mod_cast h.kappaDen_pos
    unfold RoundCoreData.kappaReal at hv_bal'
    rw [div_le_div_iff₀ hnorm_pos' hkd_pos] at hv_bal'
    have hfac : (0 : ℝ) ≤ (d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 := by positivity
    have hR := mul_le_mul_of_nonneg_left hv_bal' hfac
    have hR' : ((I.kapDen * d.piTotal * vSqList.getD v 0 : ℕ) : ℝ) ≤
        ((I.kapNum * totSq : ℕ) : ℝ) := by
      push_cast
      rw [hvSq_real ⟨v, hv⟩, htotSq_real]
      calc (I.kapDen : ℝ) * (d.piTotal : ℝ) *
            ((I.embedDen : ℝ) ^ 2 * vecNormSq (I.toEmbedding ⟨v, hv⟩))
          = ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
            (vecNormSq (I.toEmbedding ⟨v, hv⟩) * (I.kapDen : ℝ)) := by ring
        _ ≤ ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2) *
            ((I.kapNum : ℝ) * normSq (d.toMeasure h) I.toEmbedding) := hR
        _ = (I.kapNum : ℝ) * ((d.piTotal : ℝ) * (I.embedDen : ℝ) ^ 2 *
            normSq (d.toMeasure h) I.toEmbedding) := by ring
    exact_mod_cast hR'
  exact ⟨hpre, hemax, hcent_ok, hbal_ok⟩

/-- Polynomial/polylog bounds on all fields of `dcComputeCaps` for a valid `DirectedCutInput`. -/
private theorem dc_caps_poly_bounds (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (x : DirectedCutInput) :
    let d := x.1
    let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    d.R ≤ xS.1.R ∧
      Nat.clog 2 xS.1.R + 1 ≤ 8 * logScale x ∧
      caps.1.2.1 = C_ts * PublicInput.size xS * (logScale xS) ^ d_ts ∧
      caps.1.2.1 ≤ C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts ∧
      caps.1.2.2 = C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks ∧
      caps.1.2.2 ≤ C_ks * 24 ^ d_ks * (logScale x) ^ d_ks ∧
      caps.2.2.1 ≤ C_RM * d.R ^ d_RM ∧
      Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x ∧
      caps.2.2.2 ≤ C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr *
        (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := by
  intro d xS caps C_M0 d_M0 C_RM d_RM C_logRM
  have h := x.2
  have hR4 : 4 ≤ d.R := by unfold DirectedCutData.R; omega
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hs2 : 2 ≤ cutToSpectralScale d := cutToSpectralScale_ge_two h
  have hR_le_RS : d.R ≤ xS.1.R := by
    dsimp only [xS]
    unfold DirectedCutData.R DirectedSpectralData.R cutToSpectral
    dsimp only
    have hU_le : d.U ≤ d.U * cutToSpectralScale d := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hRS_le : xS.1.R ≤ 6 * d.R ^ 8 := cutToSpectral_R_le h
  have hlogRS : Nat.clog 2 xS.1.R + 1 ≤ 8 * logScale x := by
    have h6 : (6 : ℕ).log2 = 2 := by decide
    have hc := dcClog_le_poly xS.1.R hRS_le
    rw [h6] at hc
    unfold logScale
    change Nat.clog 2 xS.1.R + 1 ≤ 8 * (Nat.clog 2 d.R + 1)
    omega
  have hRS_eq : 2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) *
      d.U * d.U * d.U * d.U))) = xS.1.R := by
    dsimp only [xS]
    unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale cutToSpectralHalfScale
    ring
  have hdiv2 : xS.1.U / xS.1.eps = 2 := by
    change (d.U * (2 * cutToSpectralHalfScale d)) / (d.U * cutToSpectralHalfScale d) = 2
    have hpos : 0 < d.U * cutToSpectralHalfScale d :=
      Nat.mul_pos h.U_pos (by unfold cutToSpectralScale at hs2; omega)
    rw [show d.U * (2 * cutToSpectralHalfScale d) = 2 * (d.U * cutToSpectralHalfScale d) by ring,
      Nat.mul_div_cancel _ hpos]
  have hst_eq : caps.1.2.1 = C_ts * PublicInput.size xS * (logScale xS) ^ d_ts := by
    dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat]
    rw [hRS_eq, cutToSpectral_size_eq h]
    change C_ts * 2187 * (d.n + d.m + 1) * (Nat.clog 2 xS.1.R + 1) ^ d_ts =
      C_ts * (2187 * (d.n + d.m + 1)) * (Nat.clog 2 xS.1.R + 1) ^ d_ts
    ring
  have hst_le : caps.1.2.1 ≤ C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts := by
    rw [hst_eq, cutToSpectral_size_eq h]
    have hp : (logScale xS) ^ d_ts ≤ 8 ^ d_ts * (logScale x) ^ d_ts := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRS d_ts
    calc C_ts * (2187 * (d.n + d.m + 1)) * (logScale xS) ^ d_ts
        ≤ C_ts * (2187 * (d.n + d.m + 1)) * (8 ^ d_ts * (logScale x) ^ d_ts) :=
          Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have hkM_eq : caps.1.2.2 = C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks := by
    dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat]
    rw [hRS_eq, hdiv2]; rfl
  have hkM_le : caps.1.2.2 ≤ C_ks * 24 ^ d_ks * (logScale x) ^ d_ks := by
    rw [hkM_eq, hdiv2]
    have hp : (logScale xS) ^ d_ks ≤ 8 ^ d_ks * (logScale x) ^ d_ks := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRS d_ks
    calc C_ks * 3 ^ d_ks * (logScale xS) ^ d_ks
        ≤ C_ks * 3 ^ d_ks * (8 ^ d_ks * (logScale x) ^ d_ks) := Nat.mul_le_mul_left _ hp
      _ = C_ks * (3 * 8) ^ d_ks * (logScale x) ^ d_ks := by rw [Nat.mul_pow]; ring
      _ = _ := by norm_num
  have hlog_le_R : logScale x ≤ d.R := by
    unfold logScale
    change Nat.clog 2 d.R + 1 ≤ d.R
    have hpow : d.R ≤ 2 ^ (d.R - 1) := by
      have aux : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hk with h4 | hgt
          · rw [← h4]; decide
          · have h1 := ih (by omega)
            have hk1 : k - 1 + 1 = k := by omega
            rw [Nat.add_sub_cancel, ← hk1, pow_succ]
            have h2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
            omega
      exact aux d.R hR4
    have hc := Nat.clog_le_of_le_pow hpow
    omega
  have hlog_le_2R : logScale x ≤ 2 * d.R := by omega
  have hbase_M : 30 * xS.1.R * xS.1.R + caps.1.2.1 + 4 ≤ C_M0 * d.R ^ d_M0 := by
    have h1 : 30 * xS.1.R * xS.1.R ≤ 1080 * d.R ^ 16 := by
      calc 30 * xS.1.R * xS.1.R ≤ 30 * (6 * d.R ^ 8) * (6 * d.R ^ 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 30 hRS_le) hRS_le
        _ = 1080 * d.R ^ 16 := by ring
    have h2 : 1080 * d.R ^ 16 ≤ 1080 * d.R ^ d_M0 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d_M0]; omega))
    have h3 : caps.1.2.1 ≤ C_ts * 2187 * 16 ^ d_ts * d.R ^ (1 + d_ts) := by
      have hnm : d.n + d.m + 1 ≤ d.R := by unfold DirectedCutData.R; omega
      have hlp : (logScale x) ^ d_ts ≤ 2 ^ d_ts * d.R ^ d_ts := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog_le_2R d_ts
      calc caps.1.2.1
          ≤ C_ts * 2187 * 8 ^ d_ts * (d.n + d.m + 1) * (logScale x) ^ d_ts := hst_le
        _ ≤ C_ts * 2187 * 8 ^ d_ts * d.R * (2 ^ d_ts * d.R ^ d_ts) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm) hlp
        _ = C_ts * 2187 * (8 * 2) ^ d_ts * d.R ^ (1 + d_ts) := by
            rw [Nat.mul_pow, pow_add, pow_one]; ring
        _ = _ := by norm_num
    have h4 : C_ts * 2187 * 16 ^ d_ts * d.R ^ (1 + d_ts) ≤ C_ts * 2187 * 16 ^ d_ts * d.R ^ d_M0 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d_M0]; omega))
    have h5 : 4 ≤ 20 * d.R ^ d_M0 := by
      have := Nat.one_le_pow d_M0 d.R (by omega); omega
    have hdist : C_M0 * d.R ^ d_M0 = 1080 * d.R ^ d_M0 + 20 * d.R ^ d_M0 +
        C_ts * 2187 * 16 ^ d_ts * d.R ^ d_M0 := by dsimp only [C_M0]; ring
    omega
  have hMMax_le : caps.2.1 ≤ C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms) := by
    have hdef : caps.2.1 = C_ms * (30 * xS.1.R * xS.1.R + caps.1.2.1 + 4) ^ d_ms := by
      dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat]; rw [hRS_eq]
    rw [hdef]
    calc C_ms * (30 * xS.1.R * xS.1.R + caps.1.2.1 + 4) ^ d_ms
        ≤ C_ms * (C_M0 * d.R ^ d_M0) ^ d_ms := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_M _)
      _ = C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms) := by rw [Nat.mul_pow, ← pow_mul]; ring
  have hRMax_le : caps.2.2.1 ≤ C_RM * d.R ^ d_RM := by
    have hpiTot_le : caps.1.1 ≤ d.R ^ 3 := by
      rw [show caps.1.1 = d.piTotal from dcPiTot_eq d]
      have h1 := dsd_piTotal_le (h.toSpectralData_valid h.U_pos le_rfl)
      have hn : d.n ≤ d.R := by unfold DirectedCutData.R; omega
      have hU : d.U ≤ d.R := by unfold DirectedCutData.R; omega
      calc d.piTotal ≤ d.n * d.U ^ 2 := h1
        _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hU 2)
        _ = d.R ^ 3 := by ring
    have hkapN : d.kappaNum ≤ d.R ^ 3 := by
      have hU : d.U ≤ d.R := by unfold DirectedCutData.R; omega
      calc d.kappaNum ≤ d.U ^ 2 := h.kappaNum_le
        _ ≤ d.R ^ 2 := Nat.pow_le_pow_left hU 2
        _ ≤ d.R ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1_le : 1 ≤ d.R ^ d_RM := Nat.one_le_pow d_RM d.R (by omega)
    have hR1 : d.R ≤ d.R ^ d_RM := Nat.le_self_pow (by dsimp only [d_RM]; omega) d.R
    have hR3 : d.R ^ 3 ≤ d.R ^ d_RM :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_left 3 d_ks) (le_max_left _ _))
    have h2k : 2 * caps.1.2.2 ≤ 2 * C_ks * 24 ^ d_ks * d.R ^ d_RM := by
      have hp1 : (logScale x) ^ d_ks ≤ d.R ^ d_ks := Nat.pow_le_pow_left hlog_le_R d_ks
      have hp2 : d.R ^ d_ks ≤ d.R ^ d_RM :=
        Nat.pow_le_pow_right (by omega) (le_trans (le_max_right 3 d_ks) (le_max_left _ _))
      calc 2 * caps.1.2.2 ≤ 2 * (C_ks * 24 ^ d_ks * (logScale x) ^ d_ks) := Nat.mul_le_mul_left 2 hkM_le
        _ ≤ 2 * (C_ks * 24 ^ d_ks * d.R ^ d_RM) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (hp1.trans hp2))
        _ = _ := by ring
    have h2M : 2 * caps.2.1 ≤ 2 * C_ms * C_M0 ^ d_ms * d.R ^ d_RM := by
      have hp : d.R ^ (d_M0 * d_ms) ≤ d.R ^ d_RM :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      calc 2 * caps.2.1 ≤ 2 * (C_ms * C_M0 ^ d_ms * d.R ^ (d_M0 * d_ms)) := Nat.mul_le_mul_left 2 hMMax_le
        _ ≤ 2 * (C_ms * C_M0 ^ d_ms * d.R ^ d_RM) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hp)
        _ = _ := by ring
    have hkd : d.kappaDen ≤ d.R := by
      have h1 : d.kappaDen ≤ d.U := h.kappaDen_le
      unfold DirectedCutData.R; omega
    have hdel : d.delta ≤ d.R := by
      have h1 : d.delta ≤ d.U := h.delta_le
      unfold DirectedCutData.R; omega
    have hU : d.U ≤ d.R := by unfold DirectedCutData.R; omega
    have hdef : caps.2.2.1 = 128 + d.R + 2 * caps.1.2.2 + 2 * caps.2.1 +
        512 * caps.1.1 + 512 * d.kappaNum + d.kappaDen + d.delta + d.U + 1 := rfl
    have hdist : C_RM * d.R ^ d_RM = 1500 * d.R ^ d_RM + 2 * C_ks * 24 ^ d_ks * d.R ^ d_RM +
        2 * C_ms * C_M0 ^ d_ms * d.R ^ d_RM := by dsimp only [C_RM]; ring
    omega
  have hlogRMax : Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x := by
    have hc := dcClog_le_poly caps.2.2.1 hRMax_le
    have h1 : C_RM.log2 + 2 ≤ (C_RM.log2 + 2) * logScale x := Nat.le_mul_of_pos_right _ hlog1
    have h2 : d_RM * Nat.clog 2 d.R ≤ d_RM * logScale x :=
      Nat.mul_le_mul_left _ (by unfold logScale; change Nat.clog 2 d.R ≤ Nat.clog 2 d.R + 1; omega)
    have hd : C_logRM * logScale x =
        (C_RM.log2 + 2) * logScale x + d_RM * logScale x + logScale x := by
      dsimp only [C_logRM]; ring
    omega
  have hrt_le : caps.2.2.2 ≤ C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr *
      (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := by
    have hk1 : caps.1.2.2 + 1 ≤ (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks := by
      have hp1 : 1 ≤ (logScale x) ^ d_ks := Nat.one_le_pow d_ks _ hlog1
      have hd : (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks =
          C_ks * 24 ^ d_ks * (logScale x) ^ d_ks + (logScale x) ^ d_ks := by ring
      omega
    have hlp : (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr ≤ C_logRM ^ d_tr * (logScale x) ^ d_tr := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRMax d_tr
    have hdef : caps.2.2.2 =
        C_tr * (d.n + d.m + 1) * (caps.1.2.2 + 1) * (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr := rfl
    rw [hdef]
    calc C_tr * (d.n + d.m + 1) * (caps.1.2.2 + 1) * (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr
        ≤ C_tr * (d.n + d.m + 1) * ((C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks) *
            (C_logRM ^ d_tr * (logScale x) ^ d_tr) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hlp
      _ = C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr *
            (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) := by rw [pow_add]; ring
  exact ⟨hR_le_RS, hlogRS, hst_eq, hst_le, hkM_eq, hkM_le, hRMax_le, hlogRMax, hrt_le⟩

/-- Prep-stage `Õ(n + m)` cost bound for `dcPrepStageRegion`. -/
private theorem dc_prep_cost_bound
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d_cost : ℕ)
    (x : DirectedCutInput) (xs : List ℕ)
    (hd_ts : d_ts ≤ d_cost) (hd_ktr : d_ks + d_tr ≤ d_cost) (hd1 : 1 ≤ d_cost) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    (dcPrepStageRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM + 3 * C_st + 3 * C_rt) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt
  set d := x.1
  have h := x.2
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid h⟩
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  have hparse : parseDirectedCut raw = DirectedCutData.toFlat d := parseDirectedCut_eq d
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hsz_le : d.n + d.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
    change d.n + d.m + 1 ≤ (d.n + d.m + 1) + xs.length + 1; omega
  have hsz1 : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
  have hpow_ge : ∀ e, e ≤ d_cost → (logScale x) ^ e ≤ (logScale x) ^ d_cost :=
    fun e he => Nat.pow_le_pow_right hlog1 he
  have hpow1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
  have hpow_log : logScale x ≤ (logScale x) ^ d_cost := by
    calc logScale x = (logScale x) ^ 1 := (pow_one _).symm
      _ ≤ (logScale x) ^ d_cost := hpow_ge 1 hd1
  obtain ⟨_, hlogRS, _, hst_le, _, _, _, hlogRMax, hrt_le⟩ :=
    dc_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  change Nat.clog 2 xS.1.R + 1 ≤ 8 * logScale x at hlogRS
  change caps.1.2.1 ≤ C_st * (d.n + d.m + 1) * (logScale x) ^ d_ts at hst_le
  change Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x at hlogRMax
  change caps.2.2.2 ≤ C_rt * (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr) at hrt_le
  have hp0 := dcPrepStageRegion_cost C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (raw, xs)
  dsimp only at hp0
  rw [hparse] at hp0
  have hRS_eq : 2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) *
      d.U * d.U * d.U * d.U))) = xS.1.R := by
    dsimp only [xS]
    unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale cutToSpectralHalfScale
    ring
  have hlog2_RS : xS.1.R.log2 ≤ 8 * logScale x := by
    have h1 : xS.1.R.log2 ≤ Nat.clog 2 xS.1.R := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 xS.1.R
    omega
  have hlog2_RM : caps.2.2.1.log2 ≤ C_logRM * logScale x := by
    have h1 : caps.2.2.1.log2 ≤ Nat.clog 2 caps.2.2.1 := by
      rw [Nat.log2_eq_log_two]; exact Nat.log_le_clog 2 caps.2.2.1
    omega
  have hp_st : 3 * caps.1.2.1 ≤
      3 * C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    calc 3 * caps.1.2.1
        ≤ 3 * (C_st * (d.n + d.m + 1) * (logScale x) ^ d_ts) := Nat.mul_le_mul_left 3 hst_le
      _ ≤ 3 * (C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) (hpow_ge d_ts hd_ts))
      _ = _ := by ring
  have hp_rt : 3 * caps.2.2.2 ≤
      3 * C_rt * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    calc 3 * caps.2.2.2
        ≤ 3 * (C_rt * (d.n + d.m + 1) * (logScale x) ^ (d_ks + d_tr)) := Nat.mul_le_mul_left 3 hrt_le
      _ ≤ 3 * (C_rt * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le)
            (hpow_ge (d_ks + d_tr) hd_ktr))
      _ = _ := by ring
  have hp_rem : 16 * d.n + 18 * d.m + 2 * xS.1.R.log2 + 2 * caps.2.2.1.log2 +
      2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 135 ≤
      (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    have h18 : 16 * d.n + 18 * d.m + 135 ≤
        184 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have ha : 16 * d.n + 18 * d.m + 135 ≤ 184 * (d.n + d.m + 1) := by omega
      calc 16 * d.n + 18 * d.m + 135 ≤ 184 * (d.n + d.m + 1) := ha
        _ ≤ 184 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
            (Nat.mul_le_mul_left 184 hsz_le).trans (Nat.le_mul_of_pos_right _ hpow1)
    have h16 : 2 * xS.1.R.log2 ≤ 16 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      calc 2 * xS.1.R.log2 ≤ 16 * logScale x := by omega
        _ ≤ 16 * (logScale x) ^ d_cost := Nat.mul_le_mul_left 16 hpow_log
        _ ≤ 16 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 16 (Nat.le_mul_of_pos_left _ hsz1)
    have h2rm : 2 * caps.2.2.1.log2 ≤
        2 * C_logRM * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      calc 2 * caps.2.2.1.log2 ≤ 2 * (C_logRM * logScale x) := Nat.mul_le_mul_left 2 hlog2_RM
        _ = 2 * C_logRM * logScale x := by ring
        _ ≤ 2 * C_logRM * (logScale x) ^ d_cost := Nat.mul_le_mul_left (2 * C_logRM) hpow_log
        _ ≤ 2 * C_logRM * ((PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) :=
            Nat.mul_le_mul_left (2 * C_logRM) (Nat.le_mul_of_pos_left _ hsz1)
        _ = 2 * C_logRM * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
    have hds : 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr ≤
        (2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) *
          (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have hmul1 : 1 ≤ (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
        Nat.mul_pos hsz1 hpow1
      calc _ = (2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) * 1 := (Nat.mul_one _).symm
        _ ≤ (2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) *
              ((PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) :=
            Nat.mul_le_mul_left _ hmul1
        _ = _ := by ring
    have hd : (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
        184 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
        16 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
        (2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr) *
          (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
        2 * C_logRM * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
    omega
  have hd : (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM + 3 * C_st + 3 * C_rt) *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
      (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      3 * C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      3 * C_rt * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
  have hn_f : (DirectedCutData.toFlat d).1.1 = d.n := rfl
  have hm_f : (DirectedCutData.toFlat d).1.2.1 = d.m := rfl
  have hU_f : (DirectedCutData.toFlat d).1.2.2.1 = d.U := rfl
  rw [hn_f, hm_f, hU_f, hRS_eq] at hp0
  change (dcPrepStageRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost (raw, xs) ≤
    16 * d.n + 18 * d.m + 2 * xS.1.R.log2 + 2 * caps.2.2.1.log2 +
      3 * caps.1.2.1 + 3 * caps.2.2.2 +
      2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 135 at hp0
  omega

/-- Solver-stage `Õ(n + m)` cost bound on the sliced tape `xs1`. -/
private theorem dc_solve_cost_bound
    (C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr d_cost : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    (hSolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (x : DirectedCutInput) (xs : List ℕ)
    (hd_tscs : d_ts + d_cs ≤ d_cost) :
    let d := x.1
    let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let C_st := C_ts * 2187 * 8 ^ d_ts
    solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs) ≤
      C_cs * (2188 + C_st) * 8 ^ d_cs *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro d xS caps C_st
  have h := x.2
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hsz_le : d.n + d.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
    change d.n + d.m + 1 ≤ (d.n + d.m + 1) + xs.length + 1; omega
  obtain ⟨_, hlogRS, _, hst_le, _, _, _, _, _⟩ :=
    dc_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hs0 := hSolve_cost xS (dcSliceBits 0 caps.1.2.1 xs)
  rw [cutToSpectral_size_eq h, dcSliceBits_length] at hs0
  have hlen_le : 2187 * (d.n + d.m + 1) + caps.1.2.1 + 1 ≤
      (2188 + C_st) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts := by
    have hp1 : 1 ≤ (logScale x) ^ d_ts := Nat.one_le_pow _ _ hlog1
    have h1 : 2187 * (d.n + d.m + 1) + 1 ≤ 2188 * (d.n + d.m + 1) := by omega
    have h2 : 2188 * (d.n + d.m + 1) ≤
        2188 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts :=
      (Nat.mul_le_mul_left 2188 hsz_le).trans (Nat.le_mul_of_pos_right _ hp1)
    have h3 : caps.1.2.1 ≤ C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts :=
      hst_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_st hsz_le))
    have hd : (2188 + C_st) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts =
        2188 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts +
        C_st * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts := by ring
    omega
  have hp_cs : (logScale xS) ^ d_cs ≤ 8 ^ d_cs * (logScale x) ^ d_cs := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRS d_cs
  calc solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs)
      ≤ C_cs * (2187 * (d.n + d.m + 1) + caps.1.2.1 + 1) * (logScale xS) ^ d_cs := hs0
    _ ≤ C_cs * ((2188 + C_st) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_ts) *
          (8 ^ d_cs * (logScale x) ^ d_cs) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_cs hlen_le) hp_cs
    _ = C_cs * (2188 + C_st) * 8 ^ d_cs * (PublicInput.size x + xs.length + 1) *
          (logScale x) ^ (d_ts + d_cs) := by rw [pow_add]; ring
    _ ≤ C_cs * (2188 + C_st) * 8 ^ d_cs * (PublicInput.size x + xs.length + 1) *
          (logScale x) ^ d_cost :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 hd_tscs)

/-- Post-solver verifier + rounding `Õ(n + m)` cost bound across all branches. -/
private theorem dc_verify_cost_bound
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr d_cost : ℕ)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (hRound_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundReg.plan.cost (I.toFlat, xs) ≤
        C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr)
    (x : DirectedCutInput) (xs : List ℕ) (ySolve : Output)
    (hd_kcr : d_ks + d_cr ≤ d_cost) :
    let d := x.1
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    (dcVerifyAndRoundRegion roundReg).plan.cost
        (ySolve, (DirectedCutData.toFlat d, caps, dcSliceBits caps.1.2.1 caps.2.2.2 xs)) ≤
      (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
        C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro d caps C_M0 d_M0 C_RM d_RM C_logRM
  have h := x.2
  set xs2 := dcSliceBits caps.1.2.1 caps.2.2.2 xs
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hsz_le : d.n + d.m + 1 ≤ PublicInput.size x + xs.length + 1 := by
    change d.n + d.m + 1 ≤ (d.n + d.m + 1) + xs.length + 1; omega
  have hsz1 : 1 ≤ PublicInput.size x + xs.length + 1 := by omega
  have hpow1 : 1 ≤ (logScale x) ^ d_cost := Nat.one_le_pow _ _ hlog1
  obtain ⟨_, _, _, _, _, hkM_le, _, hlogRMax, _⟩ :=
    dc_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  change caps.1.2.2 ≤ C_ks * 24 ^ d_ks * (logScale x) ^ d_ks at hkM_le
  change Nat.clog 2 caps.2.2.1 + 1 ≤ C_logRM * logScale x at hlogRMax
  have hv0 := dcVerifyAndRoundRegion_cost roundReg (ySolve, (DirectedCutData.toFlat d, caps, xs2))
  dsimp only at hv0
  rw [show (DirectedCutData.toFlat d).1.1 = d.n from rfl] at hv0
  set k := (ySolve.2.2.1.getD 1 (0, 0)).1
  set s : DcPreState :=
    ((ySolve.1, ySolve.2.1, ySolve.2.2.1.length, k, ySolve.2.2.2.length),
     (ySolve, (DirectedCutData.toFlat d, caps, xs2)))
  have hbase300 : 300 ≤ 300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    have hm := Nat.mul_pos hsz1 hpow1
    calc 300 = 300 * 1 := (Nat.mul_one 300).symm
      _ ≤ 300 * ((PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) :=
          Nat.mul_le_mul_left 300 hm
      _ = _ := by ring
  have hd_all : (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
        C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
      300 * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by ring
  by_cases hpre : dcPreCheckPred s
  · rw [if_pos hpre] at hv0
    have hk_le : k ≤ caps.1.2.2 := hpre.2.2.2.2.2.1
    have hnk_le : 16 * (d.n * k) + 14 * d.n ≤
        20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
      have hk1 : k + 1 ≤ (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks := by
        have hp1 : 1 ≤ (logScale x) ^ d_ks := Nat.one_le_pow _ _ hlog1
        have hd : (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks =
            C_ks * 24 ^ d_ks * (logScale x) ^ d_ks + (logScale x) ^ d_ks := by ring
        omega
      have hn_le : d.n ≤ PublicInput.size x + xs.length + 1 :=
        (show d.n ≤ d.n + d.m + 1 by omega).trans hsz_le
      calc 16 * (d.n * k) + 14 * d.n ≤ 20 * (d.n * (k + 1)) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
        _ ≤ 20 * ((PublicInput.size x + xs.length + 1) *
              ((C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks)) :=
            Nat.mul_le_mul_left 20 (Nat.mul_le_mul hn_le hk1)
        _ = 20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) *
              (logScale x) ^ d_ks := by ring
        _ ≤ 20 * (C_ks * 24 ^ d_ks + 1) * (PublicInput.size x + xs.length + 1) *
              (logScale x) ^ d_cost :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (by omega))
    set u := dcExtractAndMaxFn s
    by_cases hem : u.1.1 ≤ caps.2.1
    · rw [if_pos hem] at hv0
      set w := dcCheckAndAssembleFn u
      by_cases hfin : w.1.1 = 1 ∧ w.1.2 = 1
      · rw [if_pos hfin] at hv0
        obtain ⟨hI, htoFlat, hIk, hIR⟩ :=
          dc_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve xs2
            hpre hem hfin.1 hfin.2
        set I := dcBuildRoundCore d ySolve
        change I.k ≤ caps.1.2.2 at hIk
        change I.R ≤ caps.2.2.1 at hIR
        have hrc := hRound_cost I hI xs2
        have hround_le : roundReg.plan.cost w.2 ≤
            C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
              (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
          have hw2 : w.2 = (I.toFlat, xs2) := Prod.ext htoFlat.symm rfl
          rw [hw2]
          have hIk1 : I.k + 1 ≤ (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks := by
            have hp1 : 1 ≤ (logScale x) ^ d_ks := Nat.one_le_pow _ _ hlog1
            have hd : (C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks =
                C_ks * 24 ^ d_ks * (logScale x) ^ d_ks + (logScale x) ^ d_ks := by ring
            omega
          have hclogI : Nat.clog 2 I.R + 1 ≤ C_logRM * logScale x :=
            (Nat.add_le_add_right (Nat.clog_mono_right 2 hIR) 1).trans hlogRMax
          have hpowI : (Nat.clog 2 I.R + 1) ^ d_cr ≤ C_logRM ^ d_cr * (logScale x) ^ d_cr := by
            rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclogI d_cr
          calc roundReg.plan.cost (I.toFlat, xs2)
              ≤ C_cr * (d.n + d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr := hrc
            _ ≤ C_cr * (PublicInput.size x + xs.length + 1) *
                  ((C_ks * 24 ^ d_ks + 1) * (logScale x) ^ d_ks) *
                  (C_logRM ^ d_cr * (logScale x) ^ d_cr) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C_cr hsz_le) hIk1) hpowI
            _ = C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
                  (PublicInput.size x + xs.length + 1) * (logScale x) ^ (d_ks + d_cr) := by
                rw [pow_add]; ring
            _ ≤ C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr *
                  (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 hd_kcr)
        omega
      · rw [if_neg hfin] at hv0; omega
    · rw [if_neg hem] at hv0; omega
  · rw [if_neg hpre] at hv0; omega

/-- Unconditional `Õ(n + m)` cost bound for `dcFullRegionImpl` on ALL `(x, xs)`. -/
private theorem dc_full_cost_bound
    (C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {roundRun : RoundCoreFlat × List ℕ → Output} (roundReg : VerifiedRegion roundRun)
    (hSolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (hRound_cost : ∀ (I : RoundCoreData) (_ : I.Valid) (xs : List ℕ),
      roundReg.plan.cost (I.toFlat, xs) ≤
        C_cr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_cr)
    (x : DirectedCutInput) (xs : List ℕ) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    let d_cost := max (max (d_ts + d_cs) (d_ks + d_tr)) (d_ks + d_cr) + 1
    let C_cost := 500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
      3 * C_st + 3 * C_rt +
      C_cs * (2188 + C_st) * 8 ^ d_cs +
      20 * (C_ks * 24 ^ d_ks + 1) +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr
    (dcFullRegionImpl C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
      C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt d_cost C_cost
  set d := x.1
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  have hparse : parseDirectedCut raw = DirectedCutData.toFlat d := parseDirectedCut_eq d
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
  have hprep_eq : dcPrepStageFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (raw, xs) =
      ((DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs),
       (DirectedCutData.toFlat d, caps, dcSliceBits caps.1.2.1 caps.2.2.2 xs)) := by
    unfold dcPrepStageFn
    dsimp only [caps, xS]
    rw [hparse, cutToSpectralFlat_eq_toFlat d]
  rw [dcFullRegionImpl_cost_eq]
  rw [hprep_eq]
  dsimp only
  have hprep_c := dc_prep_cost_bound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d_cost x xs
    (by dsimp only [d_cost]; omega) (by dsimp only [d_cost]; omega) (by dsimp only [d_cost]; omega)
  have hsolve_c := dc_solve_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr d_cost
    solveReg hSolve_cost x xs (by dsimp only [d_cost]; omega)
  have hver_c := dc_verify_cost_bound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr d_cost
    roundReg hRound_cost x xs (solveRun (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs))
    (by dsimp only [d_cost]; omega)
  change (dcPrepStageRegion C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr).plan.cost (raw, xs) ≤
    (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM + 3 * C_st + 3 * C_rt) *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost at hprep_c
  change solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs) ≤
    C_cs * (2188 + C_st) * 8 ^ d_cs *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost at hsolve_c
  change (dcVerifyAndRoundRegion roundReg).plan.cost
      (solveRun (DirectedSpectralData.toFlat xS.1, dcSliceBits 0 caps.1.2.1 xs),
       (DirectedCutData.toFlat d, caps, dcSliceBits caps.1.2.1 caps.2.2.2 xs)) ≤
    (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
      C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
      (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost at hver_c
  have hd_tot : (200 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
        3 * C_st + 3 * C_rt) * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      C_cs * (2188 + C_st) * 8 ^ d_cs * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost +
      (300 + 20 * (C_ks * 24 ^ d_ks + 1) +
        C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr) *
        (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost =
      C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
    dsimp only [C_cost]; ring
  omega

/-- Stage-1 `inputMetric` and `embedDim` cap compliance on any length-`L1` boolean slice. -/
private theorem dc_stage1_caps_of_bools
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks)
    (x : DirectedCutInput) (bs1 : List Bool)
    (hbs1 : bs1.length =
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1)).1.2.1) :
    let d := x.1
    let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid x.2⟩
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let ySolve := solveRun (DirectedSpectralData.toFlat xS.1, bs1.map fun b => if b then 1 else 0)
    inputMetric ySolve ≤ caps.2.1 ∧ Output.embedDim ySolve ≤ caps.1.2.2 := by
  intro d xS caps ySolve
  have h := x.2
  set L1 := caps.1.2.1
  set xs1 := bs1.map fun b => if b then 1 else 0
  obtain ⟨_, _, _, _, hkM_eq, _, _, _, _⟩ :=
    dc_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hxs1_met : inputMetric xs1 ≤ L1 + 2 := by
    have hm := inputMetric_list_nat_le xs1 1 fun a ha => by
      simp only [xs1, List.mem_map] at ha
      rcases ha with ⟨b, _, rfl⟩
      cases b <;> simp
    have hl : xs1.length = L1 := by simp [xs1, hbs1, L1, caps, d]
    rw [hl] at hm; omega
  have hmet_y : inputMetric ySolve ≤ caps.2.1 := by
    have h1 := hSolve_met xS xs1
    have h2 := inputMetric_cutToSpectral_toFlat_le d h
    have hRS_eq : 2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) *
        d.U * d.U * d.U * d.U))) = xS.1.R := by
      dsimp only [xS]
      unfold DirectedSpectralData.R cutToSpectral cutToSpectralScale cutToSpectralHalfScale
      ring
    have hbase : inputMetric (DirectedSpectralData.toFlat xS.1) + inputMetric xs1 +
        PublicInput.R xS + 2 ≤ 30 * xS.1.R * xS.1.R + L1 + 4 := by
      have hRsq : xS.1.R ≤ xS.1.R * xS.1.R := by
        have : 1 ≤ xS.1.R := by unfold DirectedSpectralData.R; omega
        exact Nat.le_mul_of_pos_left _ this
      have hsq : xS.1.R ^ 2 = xS.1.R * xS.1.R := by ring
      have h2' : inputMetric (DirectedSpectralData.toFlat xS.1) ≤ 25 * (xS.1.R * xS.1.R) := by
        rw [← hsq]; exact h2
      have h30 : 30 * xS.1.R * xS.1.R = 30 * (xS.1.R * xS.1.R) := by ring
      change inputMetric (DirectedSpectralData.toFlat xS.1) + inputMetric xs1 + xS.1.R + 2 ≤ _
      rw [h30]
      omega
    have hcap_def : caps.2.1 = C_ms * (30 * xS.1.R * xS.1.R + L1 + 4) ^ d_ms := by
      dsimp only [caps, dcComputeCaps, DirectedCutData.toFlat, L1]; rw [hRS_eq]
    rw [hcap_def]
    exact h1.trans (Nat.mul_le_mul_left C_ms (Nat.pow_le_pow_left hbase d_ms))
  have hdim_y : Output.embedDim ySolve ≤ caps.1.2.2 := by
    rw [hkM_eq]; exact hSolve_dim xS xs1
  exact ⟨hmet_y, hdim_y⟩

/-- Given a good Stage-1 tape `bs1`, produces the Stage-2 valid `RoundCoreData` proof and
Stage-2 bad event on length `L2` with failure probability `≤ 1 / d.R^(a + 1)`. -/
private theorem dc_stage2_good_exists (a : ℕ)
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks)
    (hRound_risk : ∀ (I : RoundCoreData) (hI : I.Valid) (N : ℕ),
      C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := roundRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1)
    (x : DirectedCutInput) (bs1 : List Bool)
    (hbs1 : bs1.length =
      (dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1)).1.2.1)
    (hf1 : (solveRun (DirectedSpectralData.toFlat (cutToSpectral x.1),
        bs1.map fun b => if b then 1 else 0)).1 = 1)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩
        (solveRun (DirectedSpectralData.toFlat (cutToSpectral x.1),
          bs1.map fun b => if b then 1 else 0))) :
    let d := x.1
    let caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
    let ySolve := solveRun (DirectedSpectralData.toFlat (cutToSpectral d),
      bs1.map fun b => if b then 1 else 0)
    let I := dcBuildRoundCore d ySolve
    ∃ (hI : I.Valid) (bad2 : List Bool → Prop),
      (tapeFraction caps.2.2.2 bad2 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) ∧
      ∀ bs2 : List Bool, bs2.length = caps.2.2.2 → ¬ bad2 bs2 →
        let y := roundRun (I.toFlat, bs2.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1 := by
  intro d caps ySolve I
  have h := x.2
  obtain ⟨hmet1, hdim1⟩ := dc_stage1_caps_of_bools C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
    solveRun hSolve_met hSolve_dim x bs1 hbs1
  obtain ⟨hpre, hem, hcent, hbal⟩ :=
    dc_verifier_complete C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve []
      hf1 hacc1 hmet1 hdim1
  obtain ⟨hI, _, hIk, hIR⟩ :=
    dc_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve []
      hpre hem hcent hbal
  change I.k ≤ caps.1.2.2 at hIk
  change I.R ≤ caps.2.2.1 at hIR
  have hneed2 : C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤
      caps.2.2.2 := by
    have hclog := Nat.add_le_add_right (Nat.clog_mono_right 2 hIR) 1
    change C_tr * (d.n + d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤
      C_tr * (d.n + d.m + 1) * (caps.1.2.2 + 1) * (Nat.clog 2 caps.2.2.1 + 1) ^ d_tr
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hclog d_tr)
  obtain ⟨bad2, hfrac2, hok2⟩ := hRound_risk I hI caps.2.2.2 hneed2
  have hR_le_IR : (d.R : ℝ) ≤ (I.R : ℝ) := by
    have : d.R ≤ I.R := by dsimp only [I, dcBuildRoundCore, RoundCoreData.R]; omega
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (d.R : ℝ) := by
    have : 4 ≤ d.R := by unfold DirectedCutData.R; omega
    exact_mod_cast (by omega : 0 < d.R)
  have hfrac2' : (tapeFraction caps.2.2.2 bad2 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) :=
    hfrac2.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
      (pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_IR _))
  exact ⟨hI, bad2, hfrac2', hok2⟩

private theorem dcCheckAndAssembleFn_snd_snd (u : DcMidState) :
    (dcCheckAndAssembleFn u).2.2 = u.2.2.2.2 := rfl

private theorem dcExtractAndMaxFn_snd_snd (s : DcPreState) :
    (dcExtractAndMaxFn s).2.2.2.2 = s.2.2.2.2 := rfl

/-- Opaque reduction of `dcVerifyAndRoundFn` when all three verifier checks pass. -/
private theorem dcVerifyAndRoundFn_eq_of_ok
    (roundRun : RoundCoreFlat × List ℕ → Output) (z : DcVerifyIn) (rf : RoundCoreFlat)
    (hpre : dcPreCheckPred (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))
    (hem : (dcExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z))).1.1 ≤ z.2.2.1.2.1)
    (hcent : (dcCheckAndAssembleFn (dcExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))).1.1 = 1)
    (hbal : (dcCheckAndAssembleFn (dcExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))).1.2 = 1)
    (hrf : rf = (dcCheckAndAssembleFn (dcExtractAndMaxFn (((z.1.1, z.1.2.1, z.1.2.2.1.length,
      (z.1.2.2.1.getD 1 (0, 0)).1, z.1.2.2.2.length), z)))).2.1) :
    dcVerifyAndRoundFn roundRun z = roundRun (rf, z.2.2.2) := by
  unfold dcVerifyAndRoundFn
  dsimp only
  rw [if_pos hpre, if_pos hem, if_pos ⟨hcent, hbal⟩]
  refine congrArg roundRun (Prod.ext hrf.symm ?_)
  rw [dcCheckAndAssembleFn_snd_snd, dcExtractAndMaxFn_snd_snd]

/-- When `ySolve` is accepted by the spectral solver and within the verifier caps,
`dcVerifyAndRoundFn` reduces directly to `roundRun ((dcBuildRoundCore d ySolve).toFlat, xs2)`. -/
private theorem dcVerifyAndRoundFn_of_accepts
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (d : DirectedCutData) (h : d.Valid) (ySolve : Output) (caps : DcCaps) (xs2 : List ℕ)
    (hcaps : caps = dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d))
    (hf1 : ySolve.1 = 1)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral d, cutToSpectral_valid h⟩ ySolve)
    (hmet1 : inputMetric ySolve ≤ caps.2.1)
    (hdim1 : Output.embedDim ySolve ≤ caps.1.2.2) :
    dcVerifyAndRoundFn roundRun (ySolve, (DirectedCutData.toFlat d, caps, xs2)) =
      roundRun ((dcBuildRoundCore d ySolve).toFlat, xs2) := by
  subst hcaps
  have hc := dc_verifier_complete C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve xs2
    hf1 hacc1 hmet1 hdim1
  have hs := dc_verifier_sound C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr d h ySolve xs2
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  exact dcVerifyAndRoundFn_eq_of_ok roundRun _ (dcBuildRoundCore d ySolve).toFlat
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hs.2.1

/-- End-to-end soundness on a single full tape `bs` when both stages succeed. -/
private theorem dc_full_sound_of_good
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (x : DirectedCutInput) (bs : List Bool)
    (caps : DcCaps)
    (hcaps : caps = dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat x.1))
    (ySolve : Output)
    (hySolve : ySolve = solveRun (DirectedSpectralData.toFlat (cutToSpectral x.1),
      (bs.take caps.1.2.1).map fun b => if b then 1 else 0))
    (hL12 : caps.1.2.1 + caps.2.2.2 ≤ bs.length)
    (hf1 : ySolve.1 = 1)
    (hacc1 : SpectralSolveInput.accepts ⟨cutToSpectral x.1, cutToSpectral_valid x.2⟩ ySolve)
    (hmet1 : inputMetric ySolve ≤ caps.2.1)
    (hdim1 : Output.embedDim ySolve ≤ caps.1.2.2)
    (hI : (dcBuildRoundCore x.1 ySolve).Valid)
    (hok2 :
      let I := dcBuildRoundCore x.1 ySolve
      let y := roundRun (I.toFlat,
        ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0)
      y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1) :
    let y := dcFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
        bs.map fun b => if b then 1 else 0)
    y.1 = 1 ∧ DirectedCutInput.accepts x y := by
  rcases x with ⟨d, h⟩
  have hparse : parseDirectedCut (Formalgo.Code.encode (Value := ℕ)
      (PublicInput.encode (⟨d, h⟩ : DirectedCutInput))) = DirectedCutData.toFlat d :=
    parseDirectedCut_eq d
  have hxs1 : dcSliceBits 0 caps.1.2.1 (bs.map fun b => if b then 1 else 0) =
      (bs.take caps.1.2.1).map fun b => if b then 1 else 0 := by
    simpa using dcSliceBits_of_bools 0 caps.1.2.1 bs (by omega)
  have hxs2 : dcSliceBits caps.1.2.1 caps.2.2.2 (bs.map fun b => if b then 1 else 0) =
      ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0 :=
    dcSliceBits_of_bools caps.1.2.1 caps.2.2.2 bs (by omega)
  have hprep : dcPrepStageFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨d, h⟩ : DirectedCutInput)),
        bs.map fun b => if b then 1 else 0) =
      ((DirectedSpectralData.toFlat (cutToSpectral d),
          (bs.take caps.1.2.1).map fun b => if b then 1 else 0),
       (DirectedCutData.toFlat d, caps,
          ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0)) := by
    unfold dcPrepStageFn
    dsimp only
    rw [hparse, cutToSpectralFlat_eq_toFlat d, ← hcaps]
    exact Prod.ext (Prod.ext rfl hxs1) (Prod.ext rfl (Prod.ext rfl hxs2))
  have hout_eq : dcFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨d, h⟩ : DirectedCutInput)),
        bs.map fun b => if b then 1 else 0) =
      roundRun ((dcBuildRoundCore d ySolve).toFlat,
        ((bs.drop caps.1.2.1).take caps.2.2.2).map fun b => if b then 1 else 0) := by
    unfold dcFullRunFn
    dsimp only
    rw [hprep]
    dsimp only
    rw [← hySolve]
    exact dcVerifyAndRoundFn_of_accepts C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr roundRun
      d h ySolve caps _ hcaps hf1 hacc1 hmet1 hdim1
  dsimp only
  rw [hout_eq]
  refine ⟨hok2.1, ?_⟩
  obtain ⟨hlen_c, hbal_c, hexp_c⟩ := hok2.2
  rw [dcBuildRoundCore_kappaReal] at hbal_c
  rw [dcBuildRoundCore_deltaReal, dcBuildRoundCore_toEmbedding] at hexp_c
  exact cutToSpectral_round_accepts ⟨d, h⟩ hacc1 hlen_c hbal_c hexp_c

/-- Two-stage independent Monte Carlo risk and acceptance bound for `dcFullRunFn`. -/
private theorem dc_full_risk_bound (a : ℕ)
    (C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr : ℕ)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (roundRun : RoundCoreFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        C_ks * (xS.1.U / xS.1.eps + 1) ^ d_ks * (logScale xS) ^ d_ks)
    (hSolve_risk : ∀ (xS : SpectralSolveInput) (N : ℕ),
      C_ts * PublicInput.size xS * (logScale xS) ^ d_ts ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R xS : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := solveRun (DirectedSpectralData.toFlat xS.1, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ SpectralSolveInput.accepts xS y)
    (hRound_risk : ∀ (I : RoundCoreData) (hI : I.Valid) (N : ℕ),
      C_tr * (I.d.n + I.d.m + 1) * (I.k + 1) * (Nat.clog 2 I.R + 1) ^ d_tr ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (I.R : ℝ) ^ (a + 1) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := roundRun (I.toFlat, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1)
    (x : DirectedCutInput) (N : ℕ) :
    let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
    let d_M0 := 16 + d_ts
    let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
    let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
    let C_logRM := C_RM.log2 + d_RM + 3
    let C_st := C_ts * 2187 * 8 ^ d_ts
    let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
    let d_tape := max d_ts (d_ks + d_tr)
    let C_tape := C_st + C_rt
    C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
      ∃ bad : List Bool → Prop,
        (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
        ∀ bs : List Bool, bs.length = N → ¬ bad bs →
          let y := dcFullRunFn C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
            (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
              bs.map fun b => if b then 1 else 0)
          y.1 = 1 ∧ DirectedCutInput.accepts x y := by
  classical
  intro C_M0 d_M0 C_RM d_RM C_logRM C_st C_rt d_tape C_tape hN
  set d := x.1
  have h := x.2
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid h⟩
  set caps := dcComputeCaps C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr (DirectedCutData.toFlat d)
  set L1 := caps.1.2.1
  set L2 := caps.2.2.2
  obtain ⟨hR_le_RS, _, hL1_eq, hL1_le, _, _, _, _, hL2_le⟩ :=
    dc_caps_poly_bounds C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr x
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL12_le : L1 + L2 ≤ N := by
    have h1 : L1 ≤ C_st * PublicInput.size x * (logScale x) ^ d_tape :=
      hL1_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
    have h2 : L2 ≤ C_rt * PublicInput.size x * (logScale x) ^ d_tape :=
      hL2_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_right _ _)))
    have hd : C_tape * PublicInput.size x * (logScale x) ^ d_tape =
        C_st * PublicInput.size x * (logScale x) ^ d_tape +
        C_rt * PublicInput.size x * (logScale x) ^ d_tape := by dsimp only [C_tape]; ring
    omega
  obtain ⟨bad1, hbad1_frac, hbad1_ok⟩ := hSolve_risk xS L1 (le_of_eq hL1_eq.symm)
  have hstage2 : ∀ bs1 : List Bool, (h1 : bs1.length = L1) → (h2 : ¬ bad1 bs1) →
      ∃ (hI : (dcBuildRoundCore d (solveRun (DirectedSpectralData.toFlat (cutToSpectral d),
          bs1.map fun b => if b then 1 else 0))).Valid) (bad2 : List Bool → Prop),
        (tapeFraction L2 bad2 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) ∧
        ∀ bs2 : List Bool, bs2.length = L2 → ¬ bad2 bs2 →
          let I := dcBuildRoundCore d (solveRun (DirectedSpectralData.toFlat (cutToSpectral d),
            bs1.map fun b => if b then 1 else 0))
          let y := roundRun (I.toFlat, bs2.map fun b => if b then 1 else 0)
          y.1 = 1 ∧ I.AcceptsCut hI y.2.2.1 := fun bs1 h1 h2 =>
    dc_stage2_good_exists a C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      hSolve_met hSolve_dim hRound_risk x bs1 h1 (hbad1_ok bs1 h1 h2).1 (hbad1_ok bs1 h1 h2).2
  let bad2 (bs1 : List Bool) (bs2 : List Bool) : Prop :=
    if h1 : bs1.length = L1 ∧ ¬ bad1 bs1 then
      Classical.choose (Classical.choose_spec (hstage2 bs1 h1.1 h1.2)) bs2
    else False
  have hbad2_eq : ∀ (bs1 : List Bool) (h1 : bs1.length = L1) (h2 : ¬ bad1 bs1),
      bad2 bs1 = Classical.choose (Classical.choose_spec (hstage2 bs1 h1 h2)) :=
    fun bs1 h1 h2 => funext fun bs2 => dif_pos ⟨h1, h2⟩
  let badAll (bs : List Bool) : Prop :=
    bad1 (bs.take L1) ∨ bad2 (bs.take L1) ((bs.drop L1).take L2)
  refine ⟨badAll, ?_, ?_⟩
  · have hR4 : 4 ≤ d.R := by unfold DirectedCutData.R; omega
    have hR_pos : (0 : ℝ) < (d.R : ℝ) := by exact_mod_cast (by omega : 0 < d.R)
    have hp1 : (tapeFraction L1 bad1 : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) := by
      have hR_le_RS' : (d.R : ℝ) ≤ (PublicInput.R xS : ℝ) := by exact_mod_cast hR_le_RS
      exact hbad1_frac.trans
        (one_div_le_one_div_of_le (pow_pos hR_pos _) (pow_le_pow_left₀ (le_of_lt hR_pos) hR_le_RS' _))
    have hp2 : ∀ bs1 : List Bool, bs1.length = L1 → ¬ bad1 bs1 →
        (tapeFraction L2 (bad2 bs1) : ℝ) ≤ 1 / (d.R : ℝ) ^ (a + 1) := by
      intro bs1 hbs1 hnb1
      rw [hbad2_eq bs1 hbs1 hnb1]
      exact (Classical.choose_spec (Classical.choose_spec (hstage2 bs1 hbs1 hnb1))).1
    have htot := tapeFraction_two_stage_le L1 L2 N hL12_le bad1 bad2 (by positivity) hp1 hp2
    have h2div : 1 / (d.R : ℝ) ^ (a + 1) + 1 / (d.R : ℝ) ^ (a + 1) ≤ 1 / (d.R : ℝ) ^ a := by
      rw [← add_div, pow_succ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2R : (2 : ℝ) ≤ (d.R : ℝ) := by exact_mod_cast (by omega : 2 ≤ d.R)
      have hpa : (0 : ℝ) ≤ (d.R : ℝ) ^ a := by positivity
      nlinarith only [h2R, hpa]
    exact htot.trans h2div
  · intro bs hbs hnb
    have hnb1 : ¬ bad1 (bs.take L1) := fun h1 => hnb (Or.inl h1)
    have hnb2 : ¬ bad2 (bs.take L1) ((bs.drop L1).take L2) := fun h2 => hnb (Or.inr h2)
    have hbs1 : (bs.take L1).length = L1 := by simp [hbs]; omega
    have hbs2 : ((bs.drop L1).take L2).length = L2 := by simp [hbs]; omega
    rw [hbad2_eq (bs.take L1) hbs1 hnb1] at hnb2
    obtain ⟨hf1, hacc1⟩ := hbad1_ok (bs.take L1) hbs1 hnb1
    obtain ⟨hmet1, hdim1⟩ := dc_stage1_caps_of_bools C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr
      solveRun hSolve_met hSolve_dim x (bs.take L1) hbs1
    have hok2 := (Classical.choose_spec (Classical.choose_spec (hstage2 (bs.take L1) hbs1 hnb1))).2
      ((bs.drop L1).take L2) hbs2 hnb2
    exact dc_full_sound_of_good C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
      x bs caps rfl _ rfl (by change L1 + L2 ≤ bs.length; omega) hf1 hacc1 hmet1 hdim1
      (Classical.choose (hstage2 (bs.take L1) hbs1 hnb1)) hok2

/-- **Theorem 2 (`tDirectedSpectralCut`)**: genuine near-linear `Õ(n + m)` Monte Carlo Word-RAM
algorithm for Directed Spectral Cuts with failure probability `≤ R⁻ᵃ`. -/
theorem tDirectedSpectralCut (a : ℕ) : TDirectedSpectralCut a := by
  obtain ⟨solveRun, solveReg, C_ts, d_ts, C_cs, d_cs, C_ms, d_ms, C_ks, d_ks, hSolve⟩ :=
    spectralSolveCoreRegion (a + 1)
  obtain ⟨roundRun, roundReg, C_tr, d_tr, C_cr, d_cr, hRound⟩ :=
    roundCoreRegion (a + 1)
  let C_M0 := 1100 + C_ts * 2187 * 16 ^ d_ts
  let d_M0 := 16 + d_ts
  let C_RM := 1500 + 2 * C_ks * 24 ^ d_ks + 2 * C_ms * C_M0 ^ d_ms
  let d_RM := max (max 3 d_ks) (d_M0 * d_ms)
  let C_logRM := C_RM.log2 + d_RM + 3
  let C_st := C_ts * 2187 * 8 ^ d_ts
  let C_rt := C_tr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_tr
  let d_tape := max d_ts (d_ks + d_tr)
  let C_tape := C_st + C_rt
  let d_cost := max (max (d_ts + d_cs) (d_ks + d_tr)) (d_ks + d_cr) + 1
  let C_cost := 500 + 2 * d_ts + 2 * d_ks + 2 * d_ms + 2 * d_tr + 2 * C_logRM +
    3 * C_st + 3 * C_rt +
    C_cs * (2188 + C_st) * 8 ^ d_cs +
    20 * (C_ks * 24 ^ d_ks + 1) +
    C_cr * (C_ks * 24 ^ d_ks + 1) * C_logRM ^ d_cr
  refine solvesNearLinearMC_of_region
    (dcFullRegionImpl C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveReg roundReg)
    C_tape d_tape C_cost d_cost 20 2 1
    (fun x => by change 1 ≤ x.1.n + x.1.m + 1; omega)
    (fun x => by change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega)
    (fun x => by
      change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
      rw [pow_one]; omega)
    (fun x => by
      have h1 := directedCut_encode_len_le x
      have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
      calc (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)).length
          ≤ 16 * (x.1.n + x.1.m + 1) := h1
        _ ≤ 20 * (PublicInput.size x + 1) * 1 := by
            change 16 * (x.1.n + x.1.m + 1) ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
        _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1)
    (fun x => by
      have h1 := directedCut_encode_metric_le x
      have h2 : PublicInput.R x + 2 ≤ PublicInput.R x + PublicInput.size x + 2 := by omega
      exact h1.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left h2 2)))
    (fun x xs =>
      dc_full_cost_bound C_ts d_ts C_cs d_cs C_ms d_ms C_ks d_ks C_tr d_tr C_cr d_cr
        solveReg roundReg
        (fun xS w => (hSolve xS).2.1 w)
        (fun I hI w => (hRound I hI).2.1 w)
        x xs)
    (fun x N hN =>
      dc_full_risk_bound a C_ts d_ts C_ms d_ms C_ks d_ks C_tr d_tr solveRun roundRun
        (fun xS w => (hSolve xS).2.2.1 w)
        (fun xS w => (hSolve xS).2.2.2.1 w)
        (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
        (fun I hI N' hN' => (hRound I hI).2.2 N' hN')
        x N hN)

end BlockFlow.Word.DirectedSpectral

