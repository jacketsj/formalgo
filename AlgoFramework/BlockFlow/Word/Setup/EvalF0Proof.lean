import BlockFlow.Word.Setup.EvalF0
import BlockFlow.Word.Setup.Words
import BlockFlow.Core.System

/-!
# Mathematical correctness of Setup Stage C (`EvalF0`)

Proves:
1. Exact floor equality for `flowF0Word` and `slackF0Word` against `c.saddle.F 0`.
2. Float decode accuracy (`decodeFloatMag / decodeFloatDen`) and lowered floor bounds
   (`decodeAndFloor_bounds`), yielding `(primal a : ℝ) / nG ≤ |F 0 a|` and
   `|F 0 a| - (primal a : ℝ) / nG ≤ 2 / nG`.
3. Loop specification (`evalF0_spec`): store invariance, exact `primal` values, exact
   `blockHeads` entries (block id, load flag, solver grid `grid (size + 2) B`, and exact
   block `primal` sum), and evaluator cost bound `≤ T W b` per nonempty cost block.
-/

set_option autoImplicit false

namespace BlockFlow.Word.Setup.EvalF0Proof

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Applications.Circuit.Precision.Physical.Width
open BlockFlow.Word.Eval BlockFlow.Word.BlockStep
open BlockFlow.Word.Setup.Arith BlockFlow.Word.Setup.Bucket
open BlockFlow.Word.Setup.Blocks BlockFlow.Word.Setup.EvalF0

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

/-! ## Pure arithmetic helpers -/

theorem maxLoadOf_spec (l : List ℕ) :
    1 ≤ maxLoadOf l ∧ ∀ i < l.length, Coordinates.read l i ≤ maxLoadOf l := by
  have aux : ∀ k ≤ l.length,
      let acc := (List.range k).foldl (maxListStep l) 1
      1 ≤ acc ∧ ∀ i < k, Coordinates.read l i ≤ acc := by
    intro k
    induction k with
    | zero => intro _; exact ⟨le_rfl, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, hi⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (maxListStep l) 1
      unfold maxListStep
      refine ⟨h1.trans (le_max_left _ _), fun i hit => ?_⟩
      by_cases hik : i = k
      · subst hik; exact le_max_right _ _
      · exact (hi i (by omega)).trans (le_max_left _ _)
  exact aux l.length le_rfl

private theorem nat_max_sub_min_cast (a b : ℕ) :
    ((max a b - min a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos (by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      linarith)]
    ring
  · have h' : b ≤ a := by omega
    rw [max_eq_left h', min_eq_right h', Nat.cast_sub h', abs_of_nonneg (by
      have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h'
      linarith)]

theorem nat_div_floor_bounds (nG mag den : ℕ) (hnG : 0 < nG) (hden : 0 < den)
    (v : ℝ) (hv : |v| = (mag : ℝ) / (den : ℝ)) :
    let p := (nG * mag) / den
    (p : ℝ) / nG ≤ |v| ∧ |v| - (p : ℝ) / nG ≤ 1 / (nG : ℝ) := by
  intro p
  have hnGr : (0 : ℝ) < nG := by exact_mod_cast hnG
  have hdenr : (0 : ℝ) < den := by exact_mod_cast hden
  have hle : p * den ≤ nG * mag := Nat.div_mul_le_self (nG * mag) den
  have hlt : nG * mag < (p + 1) * den := by
    have := Nat.lt_div_mul_add (a := nG * mag) hden
    have hmul : (p + 1) * den = nG * mag / den * den + den := by
      dsimp only [p]; rw [Nat.succ_mul]
    omega
  have hler : (p : ℝ) * den ≤ (nG : ℝ) * mag := by exact_mod_cast hle
  have hltr : (nG : ℝ) * mag < ((p : ℝ) + 1) * den := by exact_mod_cast hlt
  rw [hv]
  constructor
  · rw [div_le_div_iff₀ hnGr hdenr]
    linarith
  · rw [div_sub_div _ _ hdenr.ne' hnGr.ne', div_le_div_iff₀ (mul_pos hdenr hnGr) hnGr]
    nlinarith

/-- Lowered grid floor bounds: if `|approx - exact| ≤ δ + 1/(16*nG)` and `4*δ ≤ 1/nG`,
then the lowered floor `p` satisfies `p / nG ≤ |exact|` and `|exact| - p / nG ≤ 2 / nG`. -/
theorem lowered_floor_bounds (nG aMag aDen δ_mag δ_den : ℕ)
    (hnG : 0 < nG) (haDen : 0 < aDen) (hδDen : 0 < δ_den)
    (approx exact : ℝ)
    (hmag : |approx| = (aMag : ℝ) / (aDen : ℝ))
    (hδ_le : 4 * ((δ_mag : ℝ) / (δ_den : ℝ)) ≤ 1 / (nG : ℝ))
    (herr : |approx - exact| ≤ (δ_mag : ℝ) / (δ_den : ℝ) + 1 / (16 * (nG : ℝ))) :
    let p := (16 * nG * aMag * δ_den - (16 * nG * aDen * δ_mag + aDen * δ_den)) /
      (16 * aDen * δ_den)
    (p : ℝ) / nG ≤ |exact| ∧ |exact| - (p : ℝ) / nG ≤ 2 / (nG : ℝ) := by
  intro p
  have hnGr : (0 : ℝ) < nG := by exact_mod_cast hnG
  have haDenr : (0 : ℝ) < aDen := by exact_mod_cast haDen
  have hδDenr : (0 : ℝ) < δ_den := by exact_mod_cast hδDen
  set δ : ℝ := (δ_mag : ℝ) / (δ_den : ℝ) with hδ_def
  set r : ℝ := δ + 1 / (16 * (nG : ℝ)) with hr_def
  have hdiff : |(|approx| - |exact|)| ≤ r :=
    (abs_abs_sub_abs_le_abs_sub approx exact).trans herr
  have hlo : |approx| - r ≤ |exact| := by
    have := (abs_le.mp hdiff).2; linarith
  have hhi : |exact| ≤ |approx| + r := by
    have := (abs_le.mp hdiff).1; linarith
  by_cases hsub : 16 * nG * aMag * δ_den ≤ 16 * nG * aDen * δ_mag + aDen * δ_den
  · have hp0 : p = 0 := by
      dsimp only [p]
      rw [Nat.sub_eq_zero_of_le hsub, Nat.zero_div]
    rw [hp0, Nat.cast_zero, zero_div, sub_zero]
    refine ⟨abs_nonneg exact, ?_⟩
    have hsubr : (16 : ℝ) * nG * aMag * δ_den ≤ 16 * nG * aDen * δ_mag + aDen * δ_den := by
      exact_mod_cast hsub
    have hu_le : |approx| ≤ r := by
      rw [hmag, hr_def, hδ_def]
      have hpos : (0 : ℝ) < 16 * nG * aDen * δ_den := by positivity
      have : (aMag : ℝ) / aDen ≤ (δ_mag : ℝ) / δ_den + 1 / (16 * nG) := by
        rw [div_add_div _ _ hδDenr.ne' (by positivity),
          div_le_div_iff₀ haDenr (by positivity)]
        linarith
      exact this
    have hr_le : r ≤ 5 / (16 * (nG : ℝ)) := by
      rw [hr_def]
      have : δ ≤ 1 / (4 * (nG : ℝ)) := by
        have h1 : 4 * δ ≤ 1 / (nG : ℝ) := hδ_le
        linarith [show (1 : ℝ) / (4 * nG) = (1 / (nG : ℝ)) / 4 by ring]
      linarith [show (5 : ℝ) / (16 * nG) = 1 / (4 * nG) + 1 / (16 * nG) by ring]
    have h2 : 2 * r ≤ 2 / (nG : ℝ) := by
      have : 2 * (5 / (16 * (nG : ℝ))) ≤ 2 / (nG : ℝ) := by
        rw [show (2 : ℝ) * (5 / (16 * nG)) = 10 / (16 * nG) by ring,
          show (2 : ℝ) / nG = 32 / (16 * nG) by field_simp [hnGr.ne']; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    linarith
  · have hlt_nat : 16 * nG * aDen * δ_mag + aDen * δ_den < 16 * nG * aMag * δ_den := by omega
    set N := 16 * nG * aMag * δ_den - (16 * nG * aDen * δ_mag + aDen * δ_den)
    set D := 16 * aDen * δ_den
    have hDpos : 0 < D := by positivity
    have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
    have hN_cast : (N : ℝ) = (16 : ℝ) * nG * aMag * δ_den -
        (16 * nG * aDen * δ_mag + aDen * δ_den) := by
      have := Nat.cast_sub (R := ℝ) hlt_nat.le
      push_cast at this
      exact this
    have hN_eq : (N : ℝ) / ((nG : ℝ) * D) = |approx| - r := by
      rw [hN_cast, hmag, hr_def, hδ_def]
      have hDdef : (D : ℝ) = 16 * (aDen : ℝ) * (δ_den : ℝ) := by push_cast [D]; ring
      rw [hDdef]
      field_simp [hnGr.ne', haDenr.ne', hδDenr.ne']
    have hp_le : p * D ≤ N := Nat.div_mul_le_self N D
    have hp_lt : N < (p + 1) * D := by
      have := Nat.lt_div_mul_add (a := N) hDpos
      have hmul : (p + 1) * D = N / D * D + D := by
        dsimp only [p]; rw [Nat.succ_mul]
      omega
    have hp_ler : (p : ℝ) * D ≤ (N : ℝ) := by exact_mod_cast hp_le
    have hp_ltr : (N : ℝ) < ((p : ℝ) + 1) * D := by exact_mod_cast hp_lt
    have hp_div_le : (p : ℝ) / nG ≤ (N : ℝ) / ((nG : ℝ) * D) := by
      rw [div_le_div_iff₀ hnGr (mul_pos hnGr hDr)]
      nlinarith
    have hp_div_ge : (N : ℝ) / ((nG : ℝ) * D) - 1 / (nG : ℝ) ≤ (p : ℝ) / nG := by
      rw [div_sub_div _ _ (mul_pos hnGr hDr).ne' hnGr.ne',
        div_le_div_iff₀ (mul_pos (mul_pos hnGr hDr) hnGr) hnGr]
      have hsq : (0 : ℝ) < (nG : ℝ) * (nG : ℝ) := mul_pos hnGr hnGr
      have hsubD : (N : ℝ) - (D : ℝ) ≤ (p : ℝ) * D := by linarith
      have := mul_le_mul_of_nonneg_right hsubD hsq.le
      linarith
    constructor
    · linarith [hN_eq ▸ hp_div_le]
    · have hr_le : 2 * r + 1 / (nG : ℝ) ≤ 2 / (nG : ℝ) := by
        rw [hr_def]
        have : 2 * δ ≤ 1 / (2 * (nG : ℝ)) := by
          have h1 : 4 * δ ≤ 1 / (nG : ℝ) := hδ_le
          linarith [show (1 : ℝ) / (2 * nG) = (1 / (nG : ℝ)) / 2 by ring]
        have hsum : (1 : ℝ) / (2 * nG) + 2 * (1 / (16 * nG)) + 1 / nG = 13 / (8 * nG) := by
          field_simp [hnGr.ne']; ring
        have h13 : (13 : ℝ) / (8 * nG) ≤ 2 / nG := by
          rw [show (2 : ℝ) / nG = 16 / (8 * nG) by field_simp [hnGr.ne']; ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      linarith [hN_eq ▸ hp_div_ge]

/-! ## Float decode accuracy (`decodeFloatMag / decodeFloatDen`) -/

private theorem zpow_nat_sub (a b : ℕ) (h : b ≤ a) :
    (2 : ℝ) ^ ((a : ℤ) - (b : ℤ)) = ((2 ^ (a - b) : ℕ) : ℝ) := by
  have heq : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := by omega
  rw [heq, zpow_natCast]
  norm_cast

private theorem zpow_nat_sub_neg (a b : ℕ) (h : a < b) :
    (2 : ℝ) ^ ((a : ℤ) - (b : ℤ)) = 1 / ((2 ^ (b - a) : ℕ) : ℝ) := by
  have heq : (a : ℤ) - (b : ℤ) = -((b - a : ℕ) : ℤ) := by omega
  rw [heq, zpow_neg, zpow_natCast, one_div]
  norm_cast

/-- Decoded float value matches `signedReal b fw` up to `1 / (16 * nG)` when multiplied by
`(ld/S_pt) * (τN/τD) / (α*h)`. -/
theorem decodeFloat_approx (b S_fine Z expCap nG maxLoad ld S_pt τN τD αN αD hN hD : ℕ)
    (fw : SignedWords)
    (hS_fine : S_fine = Applications.Circuit.Precision.scale b)
    (hZ1 : expCap ≤ Z) (hZ2 : 32 * nG * maxLoad * τN * αD * hD + 1 ≤ Z)
    (hnG : 0 < nG) (hld : ld ≤ maxLoad)
    (hSpt : 0 < S_pt) (hτD : 0 < τD) (hαN : 0 < αN) (hhN : 0 < hN)
    (hval : Valid b fw.2)
    (hcap : |signedReal b fw| * (S_fine : ℝ) ≤ (expCap : ℝ)) :
    0 < decodeFloatDen S_fine Z (powTable Z) fw ∧
    |(if fw.1 = 0 then (1 : ℝ) else -1) *
        ((decodeFloatMag S_fine Z (powTable Z) fw : ℝ) /
          (decodeFloatDen S_fine Z (powTable Z) fw : ℝ)) *
        ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) -
      signedReal b fw *
        ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD))| ≤
      1 / (16 * (nG : ℝ)) := by
  have hSf_pos : 0 < S_fine := by
    rw [hS_fine]; unfold Applications.Circuit.Precision.scale; positivity
  have hSfr : (0 : ℝ) < S_fine := by exact_mod_cast hSf_pos
  have hmant_le : fw.2.2 ≤ 2 * S_fine := by
    rcases hval with h0 | hpos
    · omega
    · rw [hS_fine]; exact hpos.2.le
  have hmant_eq : min fw.2.2 (2 * S_fine) = fw.2.2 := Nat.min_eq_left hmant_le
  have hsr : signedReal b fw =
      (if fw.1 = 0 then (1 : ℝ) else -1) * real b fw.2 := by
    unfold signedReal
    split_ifs <;> ring
  have hreal_eq : real b fw.2 =
      ((fw.2.2 : ℝ) / (S_fine : ℝ)) * (2 : ℝ) ^ ((fw.2.1.1 : ℤ) - (fw.2.1.2 : ℤ)) := by
    unfold real Applications.Circuit.Precision.decode FloatWords.model
    rw [← hS_fine]
    rfl
  have hreal_nonneg : 0 ≤ real b fw.2 := by
    rw [hreal_eq]; positivity
  have habs_sr : |signedReal b fw| = real b fw.2 := by
    rw [hsr, abs_mul, abs_of_nonneg hreal_nonneg]
    split_ifs <;> simp
  by_cases hm0 : fw.2.2 = 0
  · have hmag0 : decodeFloatMag S_fine Z (powTable Z) fw = 0 := by
      unfold decodeFloatMag; simp [hmant_eq, hm0]
    have hden1 : decodeFloatDen S_fine Z (powTable Z) fw = 1 := by
      unfold decodeFloatDen; simp [hmant_eq, hm0]
    have hsr0 : signedReal b fw = 0 := by
      rw [hsr, real_zero b hm0, mul_zero]
    rw [hmag0, hden1, hsr0]
    refine ⟨Nat.zero_lt_one, ?_⟩
    simp only [Nat.cast_zero, Nat.cast_one, div_one, mul_zero, zero_mul, zero_div, sub_self,
      abs_zero]
    positivity
  · have hpos : Positive b fw.2 := by
      rcases hval with h0 | hp
      · exact absurd h0 hm0
      · exact hp
    have hm_ge : S_fine ≤ fw.2.2 := hS_fine ▸ hpos.1
    by_cases he : fw.2.1.2 ≤ fw.2.1.1
    · -- Nonnegative exponent: `sh = epos - eneg` MUST fit in `powTable Z`!
      set sh := fw.2.1.1 - fw.2.1.2
      have h2sh_le : (2 ^ sh : ℕ) ≤ Z := by
        have h1 : ((2 ^ sh : ℕ) : ℝ) ≤ (Z : ℝ) := by
          have hge1 : (1 : ℝ) ≤ (fw.2.2 : ℝ) / S_fine := by
            rw [le_div_iff₀ hSfr, one_mul]; exact_mod_cast hm_ge
          have hreal_ge : ((2 ^ sh : ℕ) : ℝ) ≤ real b fw.2 := by
            rw [hreal_eq, zpow_nat_sub _ _ he]
            have : (0 : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by positivity
            nlinarith
          have hSf1 : (1 : ℝ) ≤ (S_fine : ℝ) := by exact_mod_cast hSf_pos
          have hcap' : real b fw.2 * S_fine ≤ Z := by
            rw [← habs_sr]
            exact hcap.trans (by exact_mod_cast hZ1)
          nlinarith
        exact_mod_cast h1
      have hsh_lt : sh < (powTable Z).length := by
        rw [powTable_length]
        by_contra hge
        have h1 : Nat.log2 Z + 1 ≤ sh := by omega
        have h2 := powTable_gt Z
        have h3 : 2 ^ (Nat.log2 Z + 1) ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) h1
        omega
      have hpt : Coordinates.read (powTable Z) sh = 2 ^ sh := by
        rw [powTable_length] at hsh_lt
        exact powTable_read Z sh (by omega)
      have hmin : min (Coordinates.read (powTable Z) sh) (2 * Z + 2) = 2 ^ sh := by
        rw [hpt]; exact Nat.min_eq_left (by omega)
      have hmag : decodeFloatMag S_fine Z (powTable Z) fw = fw.2.2 * 2 ^ sh := by
        unfold decodeFloatMag; dsimp only; rw [hmant_eq, if_neg hm0, if_pos he, if_pos hsh_lt, hmin]
      have hden : decodeFloatDen S_fine Z (powTable Z) fw = S_fine := by
        unfold decodeFloatDen; dsimp only; rw [hmant_eq, if_neg hm0, if_pos he, if_pos hsh_lt]
      rw [hmag, hden]
      refine ⟨hSf_pos, ?_⟩
      have heq : (if fw.1 = 0 then (1 : ℝ) else -1) *
          (((fw.2.2 * 2 ^ sh : ℕ) : ℝ) / (S_fine : ℝ)) = signedReal b fw := by
        rw [hsr, hreal_eq, zpow_nat_sub _ _ he]
        push_cast
        ring
      rw [heq, sub_self, abs_zero]
      positivity
    · -- Negative exponent: `sh = eneg - epos`
      have he' : fw.2.1.1 < fw.2.1.2 := by omega
      set sh := fw.2.1.2 - fw.2.1.1
      by_cases hsh_lt : sh < (powTable Z).length
      · have hsh_le : sh ≤ Nat.log2 Z + 1 := by rw [powTable_length] at hsh_lt; omega
        have hpt : Coordinates.read (powTable Z) sh = 2 ^ sh := powTable_read Z sh hsh_le
        have hpt_le : 2 ^ sh ≤ 2 * Z + 2 := by
          have := powTable_entry_le Z sh hsh_lt; rwa [hpt] at this
        have hmin : min (Coordinates.read (powTable Z) sh) (2 * Z + 2) = 2 ^ sh := by
          rw [hpt]; exact Nat.min_eq_left hpt_le
        have hmag : decodeFloatMag S_fine Z (powTable Z) fw = fw.2.2 := by
          unfold decodeFloatMag; dsimp only; rw [hmant_eq, if_neg hm0, if_neg he, if_pos hsh_lt]
        have hden : decodeFloatDen S_fine Z (powTable Z) fw = S_fine * 2 ^ sh := by
          unfold decodeFloatDen; dsimp only
          rw [hmant_eq, if_neg hm0, if_neg he, if_pos hsh_lt, hmin]
        rw [hmag, hden]
        refine ⟨Nat.mul_pos hSf_pos (by positivity), ?_⟩
        have heq : (if fw.1 = 0 then (1 : ℝ) else -1) *
            ((fw.2.2 : ℝ) / ((S_fine * 2 ^ sh : ℕ) : ℝ)) = signedReal b fw := by
          rw [hsr, hreal_eq, zpow_nat_sub_neg _ _ he']
          push_cast
          ring
        rw [heq, sub_self, abs_zero]
        positivity
      · -- Underflow: `ptab.length ≤ sh`, so `2 ^ sh > 2 * Z` and `|signedReal b fw| < 1 / Z`!
        have hmag : decodeFloatMag S_fine Z (powTable Z) fw = 0 := by
          unfold decodeFloatMag; dsimp only; rw [hmant_eq, if_neg hm0, if_neg he, if_neg hsh_lt]
        have hden : decodeFloatDen S_fine Z (powTable Z) fw = 1 := by
          unfold decodeFloatDen; dsimp only; rw [hmant_eq, if_neg hm0, if_neg he, if_neg hsh_lt]
        rw [hmag, hden]
        refine ⟨Nat.zero_lt_one, ?_⟩
        simp only [Nat.cast_zero, Nat.cast_one, div_one, mul_zero, zero_mul, zero_div, zero_sub,
          abs_neg]
        have hsh_ge : Nat.log2 Z + 2 ≤ sh := by rw [powTable_length] at hsh_lt; omega
        have h2sh_gt : 2 * Z < 2 ^ sh := by
          have h1 := powTable_gt Z
          have h2 : 2 * 2 ^ (Nat.log2 Z + 1) ≤ 2 ^ sh := by
            have : 2 * 2 ^ (Nat.log2 Z + 1) = 2 ^ (Nat.log2 Z + 2) := by
              ring
            rw [this]
            exact Nat.pow_le_pow_right (by decide) hsh_ge
          omega
        have hZpos : (0 : ℝ) < Z := by
          have : 0 < Z := by omega
          exact_mod_cast this
        have h2sh_pos : (0 : ℝ) < (2 ^ sh : ℕ) := by positivity
        have hreal_lt : real b fw.2 ≤ 1 / (Z : ℝ) := by
          rw [hreal_eq, zpow_nat_sub_neg _ _ he']
          have hm2 : (fw.2.2 : ℝ) / S_fine ≤ 2 := by
            rw [div_le_iff₀ hSfr]; exact_mod_cast hmant_le
          have h2Z : (2 : ℝ) * Z ≤ (2 ^ sh : ℕ) := by exact_mod_cast h2sh_gt.le
          have hinv : (1 : ℝ) / (2 ^ sh : ℕ) ≤ 1 / (2 * Z) :=
            one_div_le_one_div_of_le (by positivity) h2Z
          calc ((fw.2.2 : ℝ) / S_fine) * (1 / (2 ^ sh : ℕ))
              ≤ 2 * (1 / (2 * Z)) :=
                mul_le_mul hm2 hinv (by positivity) (by positivity)
            _ = 1 / Z := by field_simp [hZpos.ne']
        have hfac_le : ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) /
            (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) ≤
            (maxLoad : ℝ) * τN * αD * hD := by
          have h1 : (ld : ℝ) / S_pt ≤ maxLoad := by
            have hS1 : (1 : ℝ) ≤ S_pt := by exact_mod_cast hSpt
            exact (div_le_self (by positivity) hS1).trans (by exact_mod_cast hld)
          have h2 : (τN : ℝ) / τD ≤ τN :=
            div_le_self (by positivity) (by exact_mod_cast hτD)
          have h3 : (1 : ℝ) / (αN : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hαN) (by positivity)
          have h4 : (1 : ℝ) / (hN : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hhN) (by positivity)
          have hrew : ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) /
              (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) =
              ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) * ((αD : ℝ) * (1 / αN)) * ((hD : ℝ) * (1 / hN)) := by
            have hαNr : (αN : ℝ) ≠ 0 := by exact_mod_cast hαN.ne'
            have hhNr : (hN : ℝ) ≠ 0 := by exact_mod_cast hhN.ne'
            by_cases hαD0 : αD = 0
            · simp [hαD0]
            · by_cases hhD0 : hD = 0
              · simp [hhD0]
              · have hαDr : (αD : ℝ) ≠ 0 := by exact_mod_cast hαD0
                have hhDr : (hD : ℝ) ≠ 0 := by exact_mod_cast hhD0
                field_simp [hαNr, hhNr, hαDr, hhDr]
          rw [hrew]
          have ha : (αD : ℝ) * (1 / αN) ≤ αD := by nlinarith
          have hb : (hD : ℝ) * (1 / hN) ≤ hD := by nlinarith
          have hc : ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) ≤ (maxLoad : ℝ) * τN :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have hd : ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) * ((αD : ℝ) * (1 / αN)) ≤
              (maxLoad : ℝ) * τN * αD :=
            mul_le_mul hc ha (by positivity) (by positivity)
          exact mul_le_mul hd hb (by positivity) (by positivity)
        have hfac_nonneg : 0 ≤ ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) /
            (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) := by positivity
        rw [show signedReal b fw * ((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) /
            (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) =
            signedReal b fw * (((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) /
              (((αN : ℝ) / αD) * ((hN : ℝ) / hD))) by ring]
        rw [abs_mul, habs_sr, abs_of_nonneg hfac_nonneg]
        have hZge : (32 : ℝ) * nG * maxLoad * τN * αD * hD ≤ Z := by
          have : 32 * nG * maxLoad * τN * αD * hD ≤ Z := by omega
          exact_mod_cast this
        calc real b fw.2 * (((ld : ℝ) / S_pt) * ((τN : ℝ) / τD) /
              (((αN : ℝ) / αD) * ((hN : ℝ) / hD)))
            ≤ (1 / (Z : ℝ)) * ((maxLoad : ℝ) * τN * αD * hD) :=
              mul_le_mul hreal_lt hfac_le hfac_nonneg (by positivity)
          _ ≤ 1 / (16 * (nG : ℝ)) := by
              rw [one_div_mul_eq_div, div_le_div_iff₀ hZpos (by positivity)]
              nlinarith

/-! ## Loop invariant for `EvalF0.loopRun` and `updateBlock` -/

theorem updateBlockStep_spec (ctx : UpdCtx) (primal : List ℕ)
    (hlen : primal.length = ctx.2.2.1.1.1 + ctx.2.2.1.1.1 + ctx.2.2.2.1.1.length)
    (hJ : ∀ r < ctx.1.2, Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r) < ctx.2.2.2.1.1.length)
    (hinj : ∀ r₁ < ctx.1.2, ∀ r₂ < ctx.1.2,
      Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r₁) =
        Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r₂) → r₁ = r₂) :
    ∀ k ≤ ctx.1.2,
      let out := (List.range k).foldl (updateBlockStep ctx) (primal, 0)
      out.1.length = primal.length ∧
      (∀ r < k, Coordinates.read out.1
          (ctx.2.2.1.1.1 + ctx.2.2.1.1.1 +
            Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r)) =
        decodeAndFloor ctx.2.2
          (Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r))
          (Coordinates.read ctx.2.1 r)) ∧
      (∀ idx, (∀ r < k, idx ≠ ctx.2.2.1.1.1 + ctx.2.2.1.1.1 +
          Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r)) →
        Coordinates.read out.1 idx = Coordinates.read primal idx) ∧
      out.2 = ((List.range k).map fun r =>
        decodeAndFloor ctx.2.2
          (Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r))
          (Coordinates.read ctx.2.1 r)).sum := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, fun _ hr => by omega, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hl, hr, ho, hsum⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set cur := (List.range k).foldl (updateBlockStep ctx) (primal, 0)
    set m := ctx.2.2.1.1.1
    set jk := Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + k)
    set pval := decodeAndFloor ctx.2.2 jk (Coordinates.read ctx.2.1 k)
    have hjk_lt : m + m + jk < cur.1.length := by
      have := hJ k (by omega)
      omega
    unfold updateBlockStep
    dsimp only
    refine ⟨by simp [hl], ?_, ?_, ?_⟩
    · intro r hrk
      by_cases hr_eq : r = k
      · subst hr_eq
        change (cur.1.set (m + m + jk) pval)[m + m + jk]?.getD default = pval
        rw [List.getElem?_set_self hjk_lt, Option.getD_some]
      · have hne : m + m + jk ≠ m + m + Coordinates.read ctx.2.2.2.2.1.2.2 (ctx.1.1 + r) := by
          intro heq
          have := hinj k (by omega) r (by omega) (by omega)
          omega
        change (cur.1.set (m + m + jk) pval)[m + m + _]?.getD default = _
        rw [List.getElem?_set_ne hne]
        exact hr r (by omega)
    · intro idx hnot
      have hne : m + m + jk ≠ idx := (hnot k (by omega)).symm
      change (cur.1.set (m + m + jk) pval)[idx]?.getD default = _
      rw [List.getElem?_set_ne hne]
      exact ho idx (fun r hrk => hnot r (by omega))
    · rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      exact congrArg (· + pval) hsum

theorem loopRun_spec {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (K : ℕ) (s : S) (primal0 bsum0 : List ℕ) (stat : StaticC2)
    (hplen : primal0.length = stat.1.1.1 + stat.1.1.1 + stat.2.1.1.length)
    (hblen : bsum0.length = K)
    (hb0 : ∀ B < K, Coordinates.read bsum0 B = 0)
    (hJ : ∀ B < K, ∀ r < Coordinates.read stat.2.2.1.1 B,
      Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r) < stat.2.1.1.length)
    (hdisj : ∀ B₁ < K, ∀ r₁ < Coordinates.read stat.2.2.1.1 B₁,
      ∀ B₂ < K, ∀ r₂ < Coordinates.read stat.2.2.1.1 B₂,
      Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B₁ + r₁) =
        Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B₂ + r₂) →
      B₁ = B₂ ∧ r₁ = r₂) :
    ∀ k ≤ K,
      let out := loopRun E k ((K - k, K), s, (primal0, bsum0, stat))
      out.2.1 = s ∧
      out.2.2.1.length = primal0.length ∧
      out.2.2.2.1.length = K ∧
      out.2.2.2.2 = stat ∧
      (∀ i < stat.1.1.1 + stat.1.1.1,
        Coordinates.read out.2.2.1 i = Coordinates.read primal0 i) ∧
      (∀ B, K - k ≤ B → B < K →
        ∀ r < Coordinates.read stat.2.2.1.1 B,
          let j := Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)
          Coordinates.read out.2.2.1 (stat.1.1.1 + stat.1.1.1 + j) =
            decodeAndFloor stat j (Coordinates.read (E.run (s, reqOfBlock B stat)).2.2 r)) ∧
      (∀ B, K - k ≤ B → B < K →
        Coordinates.read out.2.2.2.1 B =
          ((List.range (Coordinates.read stat.2.2.1.1 B)).map fun r =>
            let j := Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)
            decodeAndFloor stat j (Coordinates.read (E.run (s, reqOfBlock B stat)).2.2 r)).sum) := by
  -- Induct on forward steps `t = 0 .. K` via a helper stating `loopRun E (K - t)` on state at `t`
  suffices aux : ∀ t ≤ K, ∀ (p bs : List ℕ),
      p.length = stat.1.1.1 + stat.1.1.1 + stat.2.1.1.length →
      bs.length = K →
      (∀ B, t ≤ B → B < K → Coordinates.read bs B = 0) →
      let out := loopRun E (K - t) ((t, K), s, (p, bs, stat))
      out.2.1 = s ∧
      out.2.2.1.length = p.length ∧
      out.2.2.2.1.length = K ∧
      out.2.2.2.2 = stat ∧
      (∀ i < stat.1.1.1 + stat.1.1.1, Coordinates.read out.2.2.1 i = Coordinates.read p i) ∧
      (∀ B, t ≤ B → B < K → ∀ r < Coordinates.read stat.2.2.1.1 B,
        let j := Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)
        Coordinates.read out.2.2.1 (stat.1.1.1 + stat.1.1.1 + j) =
          decodeAndFloor stat j (Coordinates.read (E.run (s, reqOfBlock B stat)).2.2 r)) ∧
      (∀ B, t ≤ B → B < K →
        Coordinates.read out.2.2.2.1 B =
          ((List.range (Coordinates.read stat.2.2.1.1 B)).map fun r =>
            let j := Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)
            decodeAndFloor stat j (Coordinates.read (E.run (s, reqOfBlock B stat)).2.2 r)).sum) ∧
      (∀ idx, (∀ B, t ≤ B → B < K → ∀ r < Coordinates.read stat.2.2.1.1 B,
          idx ≠ stat.1.1.1 + stat.1.1.1 +
            Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)) →
        Coordinates.read out.2.2.1 idx = Coordinates.read p idx) ∧
      (∀ B < t, Coordinates.read out.2.2.2.1 B = Coordinates.read bs B) by
    intro k hk
    have h := aux (K - k) (by omega) primal0 bsum0 hplen hblen (fun B _ hB => hb0 B hB)
    have hk' : K - (K - k) = k := by omega
    rw [hk'] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  intro t ht
  -- Induct on `rem = K - t`
  suffices aux2 : ∀ rem, ∀ t ≤ K, K - t = rem → ∀ (p bs : List ℕ),
      p.length = stat.1.1.1 + stat.1.1.1 + stat.2.1.1.length →
      bs.length = K →
      (∀ B, t ≤ B → B < K → Coordinates.read bs B = 0) →
      let out := loopRun E rem ((t, K), s, (p, bs, stat))
      out.2.1 = s ∧
      out.2.2.1.length = p.length ∧
      out.2.2.2.1.length = K ∧
      out.2.2.2.2 = stat ∧
      (∀ i < stat.1.1.1 + stat.1.1.1, Coordinates.read out.2.2.1 i = Coordinates.read p i) ∧
      (∀ B, t ≤ B → B < K → ∀ r < Coordinates.read stat.2.2.1.1 B,
        let j := Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)
        Coordinates.read out.2.2.1 (stat.1.1.1 + stat.1.1.1 + j) =
          decodeAndFloor stat j (Coordinates.read (E.run (s, reqOfBlock B stat)).2.2 r)) ∧
      (∀ B, t ≤ B → B < K →
        Coordinates.read out.2.2.2.1 B =
          ((List.range (Coordinates.read stat.2.2.1.1 B)).map fun r =>
            let j := Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)
            decodeAndFloor stat j (Coordinates.read (E.run (s, reqOfBlock B stat)).2.2 r)).sum) ∧
      (∀ idx, (∀ B, t ≤ B → B < K → ∀ r < Coordinates.read stat.2.2.1.1 B,
          idx ≠ stat.1.1.1 + stat.1.1.1 +
            Coordinates.read stat.2.2.1.2.2 (blockStart stat.2.2.1.2.1 B + r)) →
        Coordinates.read out.2.2.1 idx = Coordinates.read p idx) ∧
      (∀ B < t, Coordinates.read out.2.2.2.1 B = Coordinates.read bs B) from
    aux2 (K - t) t ht rfl
  intro rem
  induction rem with
  | zero =>
    intro t ht hrem p bs _ hbl _
    exact ⟨rfl, rfl, hbl, rfl, fun _ _ => rfl, fun _ _ _ => by omega,
      fun _ _ _ => by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ rem ih =>
    intro t ht hrem p bs hpl hbl hbs0
    have ht_lt : t < K := by omega
    unfold loopRun
    rw [if_pos ht_lt]
    unfold stepBlock
    dsimp only
    by_cases hpos : 0 < Coordinates.read stat.2.2.1.1 t
    · rw [if_pos hpos, E.keeps]
      set ans := (E.run (s, reqOfBlock t stat)).2
      set ctx : UpdCtx := ((blockStart stat.2.2.1.2.1 t, Coordinates.read stat.2.2.1.1 t), ans.2, stat)
      have hupd := updateBlockStep_spec ctx p hpl (hJ t ht_lt)
        (fun r₁ hr₁ r₂ hr₂ heq => (hdisj t ht_lt r₁ hr₁ t ht_lt r₂ hr₂ heq).2)
        (Coordinates.read stat.2.2.1.1 t) le_rfl
      dsimp only [ctx] at hupd
      obtain ⟨hu_len, hu_r, hu_o, hu_sum⟩ := hupd
      set p' := ((List.range (Coordinates.read stat.2.2.1.1 t)).foldl (updateBlockStep ctx) (p, 0)).1
      set s' := ((List.range (Coordinates.read stat.2.2.1.1 t)).foldl (updateBlockStep ctx) (p, 0)).2
      set bs' := bs.set t s'
      have hrec := ih (t + 1) (by omega) (by omega) p' bs' (hu_len.trans hpl)
        (by simp [bs', hbl])
        (fun B hB1 hB2 => by
          have hne : t ≠ B := by omega
          change (bs.set t s')[B]?.getD default = 0
          rw [List.getElem?_set_ne hne]
          exact hbs0 B (by omega) hB2)
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hrec
      dsimp only [updateBlock]
      refine ⟨r1, r2.trans hu_len, r3, r4, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [r5 i hi]
        exact hu_o i (fun r _ => by omega)
      · intro B hB1 hB2 r hr
        by_cases hBt : B = t
        · rcases hBt.symm with rfl
          rw [r8 _ (fun B' hB'1 hB'2 r' hr' heq => by
            have := (hdisj t ht_lt r hr B' hB'2 r' hr' (by omega)).1
            omega)]
          exact hu_r r hr
        · exact r6 B (by omega) hB2 r hr
      · intro B hB1 hB2
        by_cases hBt : B = t
        · rcases hBt.symm with rfl
          rw [r9 t (by omega)]
          have hlt_bs : t < bs.length := hbl.symm ▸ ht_lt
          change (bs.set t s')[t]?.getD default = _
          rw [List.getElem?_set_self hlt_bs, Option.getD_some]
          exact hu_sum
        · exact r7 B (by omega) hB2
      · intro idx hnot
        rw [r8 idx (fun B hB1 hB2 r hr => hnot B (by omega) hB2 r hr)]
        exact hu_o idx (fun r hr => hnot t le_rfl ht_lt r hr)
      · intro B hBt
        rw [r9 B (by omega)]
        have hne : t ≠ B := by omega
        change (bs.set t s')[B]?.getD default = _
        rw [List.getElem?_set_ne hne]
        rfl
    · rw [if_neg hpos]
      have hsz0 : Coordinates.read stat.2.2.1.1 t = 0 := by omega
      have hrec := ih (t + 1) (by omega) (by omega) p bs hpl hbl
        (fun B hB1 hB2 => hbs0 B (by omega) hB2)
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hrec
      refine ⟨r1, r2, r3, r4, r5, ?_, ?_, ?_, ?_⟩
      · intro B hB1 hB2 r hr
        by_cases hBt : B = t
        · rcases hBt.symm with rfl; omega
        · exact r6 B (by omega) hB2 r hr
      · intro B hB1 hB2
        by_cases hBt : B = t
        · rcases hBt.symm with rfl
          rw [r9 t (by omega), hsz0]
          simpa using hbs0 t le_rfl ht_lt
        · exact r7 B (by omega) hB2
      · intro idx hnot
        exact r8 idx (fun B hB1 hB2 r hr => hnot B (by omega) hB2 r hr)
      · intro B hBt
        exact r9 B (by omega)

/-! ## Flow and slack exact `|F 0|` floor bounds -/

/-- Exact real identity for `flowF0Word` under `Represents`. -/
theorem flowF0Word_bounds (x : PrimalInitIn) (e : ℕ)
    (X_e c_e yH yT yC yL cf h α F0 : ℝ)
    (hD : 0 < x.1.2.2.1) (hS : 0 < x.1.2.2.2.1) (hnG : 0 < x.1.2.2.2.2)
    (hhN : 0 < x.2.1.1.1) (hhD : 0 < x.2.1.1.2)
    (hαN : 0 < x.2.1.2.1) (hαD : 0 < x.2.1.2.2)
    (hlcD : 0 < (Coordinates.read x.2.2.2.2.2.2 e).2)
    (hXe : X_e = ((Coordinates.read x.2.2.2.2.1.1 e : ℕ) : ℝ) / x.1.2.2.2.1)
    (hXe_pos : 0 < X_e)
    (hce : c_e = ((Coordinates.read x.2.2.2.2.2.2 e).1 : ℝ) / (Coordinates.read x.2.2.2.2.2.2 e).2)
    (hyH : yH = value x.1.2.2.2.1 (Coordinates.read x.2.2.2.2.2.1.1 (Coordinates.read x.2.2.1 e).2.1))
    (hyT : yT = value x.1.2.2.2.1 (Coordinates.read x.2.2.2.2.2.1.1 (Coordinates.read x.2.2.1 e).1))
    (hyC : yC = value x.1.2.2.2.1 (Coordinates.read x.2.2.2.2.2.1.2.1 e))
    (hyL : yL = value x.1.2.2.2.1 (Coordinates.read x.2.2.2.2.2.1.2.2 (Coordinates.read x.2.2.1 e).2.2))
    (hcf : cf = value x.1.2.2.1 (Coordinates.read x.2.2.2.1 e))
    (hh : h = (x.2.1.1.1 : ℝ) / x.2.1.1.2)
    (hα : α = (x.2.1.2.1 : ℝ) / x.2.1.2.2)
    (hF0 : F0 = X_e / (α * h) * (c_e - 1 / X_e - ((yH - yT) + yC - cf * yL))) :
    (flowF0Word x e : ℝ) / x.1.2.2.2.2 ≤ |F0| ∧
      |F0| - (flowF0Word x e : ℝ) / x.1.2.2.2.2 ≤ 1 / (x.1.2.2.2.2 : ℝ) := by
  set D := x.1.2.2.1; set S := x.1.2.2.2.1; set nG := x.1.2.2.2.2
  set hN := x.2.1.1.1; set hD' := x.2.1.1.2; set αN := x.2.1.2.1; set αD := x.2.1.2.2
  set ed := Coordinates.read x.2.2.1 e
  set cfp := Coordinates.read x.2.2.2.1 e
  set fl := Coordinates.read x.2.2.2.2.1.1 e
  set ybH := Coordinates.read x.2.2.2.2.2.1.1 ed.2.1
  set ybT := Coordinates.read x.2.2.2.2.2.1.1 ed.1
  set yc := Coordinates.read x.2.2.2.2.2.1.2.1 e
  set yl := Coordinates.read x.2.2.2.2.2.1.2.2 ed.2.2
  set lc := Coordinates.read x.2.2.2.2.2.2 e
  set p1 := D * (ybH.1 + ybT.2 + yc.1) + (cfp.1 * yl.2 + cfp.2 * yl.1)
  set p2 := D * (ybH.2 + ybT.1 + yc.2) + (cfp.1 * yl.1 + cfp.2 * yl.2)
  set numPos := fl * lc.1 * S * D + fl * lc.2 * p2
  set numNeg := S * S * D * lc.2 + fl * lc.2 * p1
  set mag := max numPos numNeg - min numPos numNeg
  have hden_pos : 0 < S * S * D * lc.2 * αN * hN := by positivity
  have hF0_abs : |F0| = ((mag * αD * hD' : ℕ) : ℝ) / ((S * S * D * lc.2 * αN * hN : ℕ) : ℝ) := by
    have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    have hlcDr : (lc.2 : ℝ) ≠ 0 := by exact_mod_cast hlcD.ne'
    have hαNr : (αN : ℝ) ≠ 0 := by exact_mod_cast hαN.ne'
    have hhNr : (hN : ℝ) ≠ 0 := by exact_mod_cast hhN.ne'
    have hαDr : (αD : ℝ) ≠ 0 := by exact_mod_cast hαD.ne'
    have hhDr : (hD' : ℝ) ≠ 0 := by exact_mod_cast hhD.ne'
    have hX0 : X_e ≠ 0 := hXe_pos.ne'
    have hF0_eq : F0 = (((numPos : ℝ) - (numNeg : ℝ)) * αD * hD') /
        ((S : ℝ) * S * D * lc.2 * αN * hN) := by
      rw [hF0, hXe, hce, hyH, hyT, hyC, hyL, hcf, hh, hα]
      unfold FixedGrid.value raw
      have hfl0 : (fl : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hXe; linarith
      push_cast [numPos, numNeg, p1, p2]
      field_simp [hDr, hSr, hlcDr, hαNr, hhNr, hαDr, hhDr, hfl0]
      ring
    rw [hF0_eq, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (αD : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (hD' : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S : ℝ) * S * D * lc.2 * αN * hN)]
    rw [← nat_max_sub_min_cast numPos numNeg]
    push_cast [mag]
    ring
  have hflow_eq : flowF0Word x e = (nG * (mag * αD * hD')) / (S * S * D * lc.2 * αN * hN) := by
    unfold flowF0Word
    dsimp only
    rw [show nG * mag * αD * hD' = nG * (mag * αD * hD') by ring]
  rw [hflow_eq]
  exact nat_div_floor_bounds nG (mag * αD * hD') (S * S * D * lc.2 * αN * hN) hnG hden_pos F0 hF0_abs

/-- Exact real identity for `slackF0Word` under `Represents`. -/
theorem slackF0Word_bounds (x : PrimalInitIn) (e : ℕ)
    (X_s c_s yC h α F0 : ℝ)
    (hS : 0 < x.1.2.2.2.1) (hnG : 0 < x.1.2.2.2.2)
    (hhN : 0 < x.2.1.1.1) (hhD : 0 < x.2.1.1.2)
    (hαN : 0 < x.2.1.2.1) (hαD : 0 < x.2.1.2.2)
    (hlcD : 0 < (Coordinates.read x.2.2.2.2.2.2 (x.1.1 + e)).2)
    (hXs : X_s = ((Coordinates.read x.2.2.2.2.1.2 e : ℕ) : ℝ) / x.1.2.2.2.1)
    (hXs_pos : 0 < X_s)
    (hcs : c_s = ((Coordinates.read x.2.2.2.2.2.2 (x.1.1 + e)).1 : ℝ) /
      (Coordinates.read x.2.2.2.2.2.2 (x.1.1 + e)).2)
    (hyC : yC = value x.1.2.2.2.1 (Coordinates.read x.2.2.2.2.2.1.2.1 e))
    (hh : h = (x.2.1.1.1 : ℝ) / x.2.1.1.2)
    (hα : α = (x.2.1.2.1 : ℝ) / x.2.1.2.2)
    (hF0 : F0 = X_s / (α * h) * (c_s - 1 / X_s - yC)) :
    (slackF0Word x e : ℝ) / x.1.2.2.2.2 ≤ |F0| ∧
      |F0| - (slackF0Word x e : ℝ) / x.1.2.2.2.2 ≤ 1 / (x.1.2.2.2.2 : ℝ) := by
  set m := x.1.1; set S := x.1.2.2.2.1; set nG := x.1.2.2.2.2
  set hN := x.2.1.1.1; set hD' := x.2.1.1.2; set αN := x.2.1.2.1; set αD := x.2.1.2.2
  set sl := Coordinates.read x.2.2.2.2.1.2 e
  set yc := Coordinates.read x.2.2.2.2.2.1.2.1 e
  set lc := Coordinates.read x.2.2.2.2.2.2 (m + e)
  set numPos := sl * lc.1 * S + sl * lc.2 * yc.2
  set numNeg := S * S * lc.2 + sl * lc.2 * yc.1
  set mag := max numPos numNeg - min numPos numNeg
  have hden_pos : 0 < S * S * lc.2 * αN * hN := by positivity
  have hF0_abs : |F0| = ((mag * αD * hD' : ℕ) : ℝ) / ((S * S * lc.2 * αN * hN : ℕ) : ℝ) := by
    have hSr : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
    have hlcDr : (lc.2 : ℝ) ≠ 0 := by exact_mod_cast hlcD.ne'
    have hαNr : (αN : ℝ) ≠ 0 := by exact_mod_cast hαN.ne'
    have hhNr : (hN : ℝ) ≠ 0 := by exact_mod_cast hhN.ne'
    have hαDr : (αD : ℝ) ≠ 0 := by exact_mod_cast hαD.ne'
    have hhDr : (hD' : ℝ) ≠ 0 := by exact_mod_cast hhD.ne'
    have hF0_eq : F0 = (((numPos : ℝ) - (numNeg : ℝ)) * αD * hD') /
        ((S : ℝ) * S * lc.2 * αN * hN) := by
      rw [hF0, hXs, hcs, hyC, hh, hα]
      unfold FixedGrid.value raw
      have hsl0 : (sl : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_div] at hXs; linarith
      push_cast [numPos, numNeg]
      field_simp [hSr, hlcDr, hαNr, hhNr, hαDr, hhDr, hsl0]
      ring
    rw [hF0_eq, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (αD : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (hD' : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S : ℝ) * S * lc.2 * αN * hN)]
    rw [← nat_max_sub_min_cast numPos numNeg]
    push_cast [mag]
    ring
  have hslack_eq : slackF0Word x e = (nG * (mag * αD * hD')) / (S * S * lc.2 * αN * hN) := by
    unfold slackF0Word
    dsimp only
    rw [show nG * mag * αD * hD' = nG * (mag * αD * hD') by ring]
  rw [hslack_eq]
  exact nat_div_floor_bounds nG (mag * αD * hD') (S * S * lc.2 * αN * hN) hnG hden_pos F0 hF0_abs

/-- Load coordinate `decodeAndFloor` bounds under `Valid` and evaluator accuracy. -/
theorem decodeAndFloor_bounds (stat : StaticC2) (j : ℕ) (fw : SignedWords)
    (b expCap maxLoad : ℕ)
    (X_j c_j yL tau h α gC F0 : ℝ)
    (hS_pt : 0 < stat.1.1.2.1) (hnG : 0 < stat.1.1.2.2)
    (hτD : 0 < stat.1.2.1.2)
    (hhN : 0 < stat.1.2.2.1.1.1) (hhD : 0 < stat.1.2.2.1.1.2)
    (hαN : 0 < stat.1.2.2.1.2.1) (hαD : 0 < stat.1.2.2.1.2.2)
    (hSf : stat.1.2.2.2.1.2.1 = Applications.Circuit.Precision.scale b)
    (hδD : 0 < stat.1.2.2.2.2.1.2)
    (hptab : stat.2.1.2.2 = powTable stat.1.2.2.2.2.2)
    (hZ1 : expCap ≤ stat.1.2.2.2.2.2)
    (hZ2 : 32 * stat.1.1.2.2 * maxLoad * stat.1.2.1.1 * stat.1.2.2.1.2.2 *
        stat.1.2.2.1.1.2 + 1 ≤ stat.1.2.2.2.2.2)
    (hld_le : Coordinates.read stat.2.1.1 j ≤ maxLoad)
    (hlcD : 0 < (Coordinates.read stat.2.2.2.2 (stat.1.1.1 + stat.1.1.1 + j)).2)
    (hXj : X_j = ((Coordinates.read stat.2.1.1 j : ℕ) : ℝ) / stat.1.1.2.1)
    (hXj_pos : 0 < X_j)
    (hcj : c_j = ((Coordinates.read stat.2.2.2.2 (stat.1.1.1 + stat.1.1.1 + j)).1 : ℝ) /
      (Coordinates.read stat.2.2.2.2 (stat.1.1.1 + stat.1.1.1 + j)).2)
    (hyL : yL = FixedGrid.value stat.1.1.2.1 (Coordinates.read stat.2.2.2.1 j))
    (htau : tau = (stat.1.2.1.1 : ℝ) / stat.1.2.1.2)
    (hh : h = (stat.1.2.2.1.1.1 : ℝ) / stat.1.2.2.1.1.2)
    (hα : α = (stat.1.2.2.1.2.1 : ℝ) / stat.1.2.2.1.2.2)
    (hF0 : F0 = X_j / (α * h) *
      (tau * gC + c_j - ((Coordinates.read stat.2.1.2.1 j : ℕ) : ℝ) / X_j - yL))
    (hval : Valid b fw.2)
    (hcap : |signedReal b fw| * (stat.1.2.2.2.1.2.1 : ℝ) ≤ (expCap : ℝ))
    (hδ_le : 4 * ((stat.1.2.2.2.2.1.1 : ℝ) / stat.1.2.2.2.2.1.2) ≤ 1 / (stat.1.1.2.2 : ℝ))
    (hgrad_err : |signedReal b fw - gC| * X_j * tau / (α * h) ≤
      (stat.1.2.2.2.2.1.1 : ℝ) / stat.1.2.2.2.2.1.2) :
    (decodeAndFloor stat j fw : ℝ) / stat.1.1.2.2 ≤ |F0| ∧
      |F0| - (decodeAndFloor stat j fw : ℝ) / stat.1.1.2.2 ≤ 2 / (stat.1.1.2.2 : ℝ) := by
  set m := stat.1.1.1; set S_pt := stat.1.1.2.1; set nG := stat.1.1.2.2
  set tauN := stat.1.2.1.1; set tauD := stat.1.2.1.2
  set hN := stat.1.2.2.1.1.1; set hD := stat.1.2.2.1.1.2
  set αN := stat.1.2.2.1.2.1; set αD := stat.1.2.2.1.2.2
  set S_fine := stat.1.2.2.2.1.2.1
  set δ_mag := stat.1.2.2.2.2.1.1; set δ_den := stat.1.2.2.2.2.1.2
  set Z := stat.1.2.2.2.2.2
  set ld := Coordinates.read stat.2.1.1 j
  set gs := Coordinates.read stat.2.1.2.1 j
  set yl := Coordinates.read stat.2.2.2.1 j
  set lc := Coordinates.read stat.2.2.2.2 (m + m + j)
  obtain ⟨hgDen_pos, hfl_err⟩ := decodeFloat_approx b S_fine Z expCap nG maxLoad ld S_pt
    tauN tauD αN αD hN hD fw hSf hZ1 hZ2 hnG hld_le hS_pt hτD hαN hhN hval hcap
  set gMag := decodeFloatMag S_fine Z (powTable Z) fw
  set gDen := decodeFloatDen S_fine Z (powTable Z) fw
  set ncPos := (ld * lc.1 * S_pt + ld * lc.2 * yl.2) * αD * hD
  set ncNeg := (gs * S_pt * S_pt * lc.2 + ld * lc.2 * yl.1) * αD * hD
  set ncDen := S_pt * S_pt * lc.2 * αN * hN
  set ctMag := gMag * ld * tauN * αD * hD
  set ctPos := if fw.1 = 0 then ctMag else 0
  set ctNeg := if fw.1 = 0 then 0 else ctMag
  set ctDen := gDen * S_pt * tauD * αN * hN
  set aPos := ncPos * ctDen + ctPos * ncDen
  set aNeg := ncNeg * ctDen + ctNeg * ncDen
  set aDen := ncDen * ctDen
  set aMag := max aPos aNeg - min aPos aNeg
  have hncDen_pos : 0 < ncDen := by positivity
  have hctDen_pos : 0 < ctDen := by positivity
  have haDen_pos : 0 < aDen := Nat.mul_pos hncDen_pos hctDen_pos
  set approx : ℝ := ((aPos : ℝ) - (aNeg : ℝ)) / (aDen : ℝ)
  have hmag : |approx| = (aMag : ℝ) / (aDen : ℝ) := by
    rw [abs_div, abs_of_pos (by exact_mod_cast haDen_pos : (0 : ℝ) < aDen)]
    rw [← nat_max_sub_min_cast aPos aNeg]
  have hSr : (S_pt : ℝ) ≠ 0 := by exact_mod_cast hS_pt.ne'
  have hτDr : (tauD : ℝ) ≠ 0 := by exact_mod_cast hτD.ne'
  have hαNr : (αN : ℝ) ≠ 0 := by exact_mod_cast hαN.ne'
  have hhNr : (hN : ℝ) ≠ 0 := by exact_mod_cast hhN.ne'
  have hαDr : (αD : ℝ) ≠ 0 := by exact_mod_cast hαD.ne'
  have hhDr : (hD : ℝ) ≠ 0 := by exact_mod_cast hhD.ne'
  have hlcDr : (lc.2 : ℝ) ≠ 0 := by exact_mod_cast hlcD.ne'
  have hgDenr : (gDen : ℝ) ≠ 0 := by exact_mod_cast hgDen_pos.ne'
  have hncDenr : (ncDen : ℝ) ≠ 0 := by exact_mod_cast hncDen_pos.ne'
  have hctDenr : (ctDen : ℝ) ≠ 0 := by exact_mod_cast hctDen_pos.ne'
  have hld0 : (ld : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hXj; linarith
  have happrox_split : approx =
      X_j / (α * h) * (c_j - (gs : ℝ) / X_j - yL) +
      (if fw.1 = 0 then (1 : ℝ) else -1) * ((gMag : ℝ) / (gDen : ℝ)) *
        ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) := by
    have hsplit : approx = ((ncPos : ℝ) - ncNeg) / ncDen + ((ctPos : ℝ) - ctNeg) / ctDen := by
      unfold approx
      push_cast [aPos, aNeg, aDen]
      field_simp [hncDenr, hctDenr]
      ring
    rw [hsplit]
    congr 1
    · rw [hXj, hcj, hyL, hh, hα]
      unfold FixedGrid.value raw
      push_cast [ncPos, ncNeg, ncDen]
      field_simp [hSr, hlcDr, hαNr, hhNr, hαDr, hhDr, hld0]
      ring
    · by_cases hs : fw.1 = 0
      · simp only [hs, ↓reduceIte, ctPos, ctNeg, Nat.cast_zero, sub_zero, one_mul]
        push_cast [ctMag, ctDen]
        field_simp [hgDenr, hSr, hτDr, hαNr, hhNr, hαDr, hhDr]
      · simp only [hs, ↓reduceIte, ctPos, ctNeg, Nat.cast_zero, zero_sub, neg_mul, one_mul]
        push_cast [ctMag, ctDen]
        field_simp [hgDenr, hSr, hτDr, hαNr, hhNr, hαDr, hhDr]
  have hF0_split : F0 =
      X_j / (α * h) * (c_j - (gs : ℝ) / X_j - yL) +
      gC * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) := by
    rw [hF0, hXj, htau, hh, hα]
    field_simp [hSr, hτDr, hαNr, hhNr, hαDr, hhDr, hld0]
    ring
  have herr : |approx - F0| ≤ (δ_mag : ℝ) / (δ_den : ℝ) + 1 / (16 * (nG : ℝ)) := by
    rw [happrox_split, hF0_split]
    have hsub : (X_j / (α * h) * (c_j - (gs : ℝ) / X_j - yL) +
        (if fw.1 = 0 then (1 : ℝ) else -1) * ((gMag : ℝ) / (gDen : ℝ)) *
          ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD))) -
        (X_j / (α * h) * (c_j - (gs : ℝ) / X_j - yL) +
        gC * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD))) =
        ((if fw.1 = 0 then (1 : ℝ) else -1) * ((gMag : ℝ) / (gDen : ℝ)) *
          ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) -
         signedReal b fw * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) /
          (((αN : ℝ) / αD) * ((hN : ℝ) / hD))) +
        ((signedReal b fw - gC) * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) /
          (((αN : ℝ) / αD) * ((hN : ℝ) / hD))) := by ring
    rw [hsub]
    have htri := abs_add_le
      ((if fw.1 = 0 then (1 : ℝ) else -1) * ((gMag : ℝ) / (gDen : ℝ)) *
          ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) / (((αN : ℝ) / αD) * ((hN : ℝ) / hD)) -
       signedReal b fw * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) /
        (((αN : ℝ) / αD) * ((hN : ℝ) / hD)))
      ((signedReal b fw - gC) * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) /
        (((αN : ℝ) / αD) * ((hN : ℝ) / hD)))
    have hgrad_abs : |(signedReal b fw - gC) * ((ld : ℝ) / S_pt) * ((tauN : ℝ) / tauD) /
        (((αN : ℝ) / αD) * ((hN : ℝ) / hD))| =
        |signedReal b fw - gC| * X_j * tau / (α * h) := by
      rw [← hXj, ← htau, ← hα, ← hh]
      have hα_pos : 0 < α := by rw [hα]; positivity
      have hh_pos : 0 < h := by rw [hh]; positivity
      have htau_nonneg : 0 ≤ tau := by rw [htau]; positivity
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hXj_pos, abs_of_nonneg htau_nonneg,
        abs_of_pos (mul_pos hα_pos hh_pos)]
    rw [hgrad_abs] at htri
    linarith
  have hdaf : decodeAndFloor stat j fw =
      (16 * nG * aMag * δ_den - (16 * nG * aDen * δ_mag + aDen * δ_den)) /
        (16 * aDen * δ_den) := by
    unfold decodeAndFloor
    dsimp only
    rw [hptab]
  rw [hdaf]
  exact lowered_floor_bounds nG aMag aDen δ_mag δ_den hnG haDen_pos hδD approx F0 hmag hδ_le herr

end BlockFlow.Word.Setup.EvalF0Proof
