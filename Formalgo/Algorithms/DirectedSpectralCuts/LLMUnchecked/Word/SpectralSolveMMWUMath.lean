import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SpectralSolveMath
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SketchKernels
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.QOLOracleStream

set_option linter.all false

/-!
# Pure Mathematical Bridge for Compiled Word-RAM MMWU (`SpectralSolveMMWUMath.lean`)

Connects `SpectralSolveMath`, `SketchKernels`, and `QOLOracleStream` with zero `U`-dependence
in `√ε₀Den` and zero exponential denominator growth across MMWU rounds:
1. Effective integer accuracy `ε₀_run = 1 / ⌊32 U / eps⌋` (`d.ε / 32 ≤ ε₀_run ≤ (33/32)(d.ε / 32)`),
   so `Nat.sqrt (4 * ε₀Den) = O(√(U/eps))`, balance is strictly stronger, and `(1 + 11 ε₀_run) σ`
   still satisfies the exact `(1 + ε) · targetGamma + δ` binary-search guarantee.
2. Downward snapping of `(x_s, d_s) ∈ D(G, c)` to a single fixed polynomial grid `1 / D_hist`:
   proves `M'_s ⪯ M_s` and `0 ⪯ M_s - M'_s ⪯ (ε₀_run / 32) I` by elementary quadratic identities,
   giving `mmwu_snapped_infeasible` with constant `D_x = D_d = D_hist` across all `T` rounds.
3. Unconditional integer re-centering + `Nat.sqrt` normalization (`recenterNormQolQuery`):
   guarantees `I_qol.Valid` on EVERY tape, while preserving exact payoff transfer from
   `SketchInput.accepts` + `QOLQuery.Accepts`.
4. Bit-exact `SketchInstance` stream emitter (`emitSketchStream_eq`) and uniform polynomial
   bounds on `SketchInstance.R`, `SketchInstance.size`, and `QOLQuery.R`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Applications.Direct
open scoped Matrix

private abbrev MathDigraph := Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph

/-! ## 1. Effective Integer Solver Parameters (`ε₀_run`, `κ_eff`, `D_hist`, `γHat`) -/

/-- Effective integer denominator `ε₀Den = ⌊32 U / eps⌋` so `ε₀_run = 1 / ε₀Den`. -/
def solveEps0Den (U eps : ℕ) : ℕ := 32 * U / eps

/-- Effective real accuracy `ε₀_run = 1 / ⌊32 U / eps⌋`. -/
noncomputable def solveEps0Real (U eps : ℕ) : ℝ := 1 / (solveEps0Den U eps : ℝ)

/-- Effective integer numerator of `d.effKappa`. -/
def solveEffKappaNum (d : DirectedSpectralData) : ℕ :=
  if d.kappaNum = 0 then d.piTotal else d.kappaNum

/-- Effective integer denominator of `d.effKappa`. -/
def solveEffKappaDen (d : DirectedSpectralData) : ℕ :=
  if d.kappaNum = 0 then 1 else d.kappaDen

/-- Sketch accuracy denominator `D_ζ = 128 * ε₀Den` (so `4 ζ = ε₀_run / 32`). -/
def solveDZeta (U eps : ℕ) : ℕ := 128 * solveEps0Den U eps

/-- MMWU learning-rate denominator `ηDen = 4 * ε₀Den` (so `η = ε₀_run / 4`). -/
def solveEtaDen (U eps : ℕ) : ℕ := 4 * solveEps0Den U eps

/-- Fixed polynomial snapping denominator `D_hist` for all MMWU history rounds. -/
def solveDHist (n m piTotal sigDen eps0Den : ℕ) : ℕ :=
  64 * eps0Den * piTotal * (4 * m * sigDen + n)

/-- Numerator of `(1 + 11 ε₀_run) σ_j` over `solveGammaHatDen d`. -/
def solveGammaHatNum (d : DirectedSpectralData) (j : ℕ) : ℕ :=
  (solveEps0Den d.U d.eps + 11) * sigmaGridNum d j

/-- Denominator of `(1 + 11 ε₀_run) σ_j`. -/
def solveGammaHatDen (d : DirectedSpectralData) : ℕ :=
  solveEps0Den d.U d.eps * sigmaGridDen d

theorem solveEps0Den_ge32 {d : DirectedSpectralData} (h : d.Valid) :
    32 ≤ solveEps0Den d.U d.eps := by
  unfold solveEps0Den
  exact (Nat.le_div_iff_mul_le h.eps_pos).mpr (by have := h.eps_le; omega)

theorem solveEps0Den_pos {d : DirectedSpectralData} (h : d.Valid) :
    0 < solveEps0Den d.U d.eps :=
  lt_of_lt_of_le (by decide) (solveEps0Den_ge32 h)

theorem solveEps0Den_le {d : DirectedSpectralData} (h : d.Valid) :
    solveEps0Den d.U d.eps ≤ 32 * (d.U / d.eps + 1) := by
  unfold solveEps0Den
  have hlt : d.U < d.eps * (d.U / d.eps + 1) := by
    have hdm := Nat.div_add_mod d.U d.eps
    have hmd := Nat.mod_lt d.U h.eps_pos
    nlinarith
  have hmul : 32 * d.U ≤ 32 * (d.U / d.eps + 1) * d.eps := by nlinarith
  exact Nat.div_le_of_le_mul (by linarith)

theorem solveEps0Den_le_32R {d : DirectedSpectralData} (_h : d.Valid) :
    solveEps0Den d.U d.eps ≤ 32 * d.R := by
  unfold solveEps0Den DirectedSpectralData.R
  have : 32 * d.U / d.eps ≤ 32 * d.U := Nat.div_le_self _ _
  omega

theorem solveEps0Real_pos {d : DirectedSpectralData} (h : d.Valid) :
    0 < solveEps0Real d.U d.eps := by
  unfold solveEps0Real
  exact div_pos zero_lt_one (Nat.cast_pos.mpr (solveEps0Den_pos h))

theorem solveEps0Real_le_1_32 {d : DirectedSpectralData} (h : d.Valid) :
    solveEps0Real d.U d.eps ≤ 1 / 32 := by
  unfold solveEps0Real
  have h32 : (32 : ℝ) ≤ (solveEps0Den d.U d.eps : ℝ) := by exact_mod_cast solveEps0Den_ge32 h
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem dsd_eps_div32_le_solveEps0Real {d : DirectedSpectralData} (h : d.Valid) :
    d.ε / 32 ≤ solveEps0Real d.U d.eps := by
  unfold DirectedSpectralData.ε solveEps0Real solveEps0Den
  have hDpos : (0 : ℝ) < ((32 * d.U / d.eps : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (solveEps0Den_pos h)
  have hUpos : (0 : ℝ) < (d.U : ℝ) := h.U_pos_real
  have hmul : (32 * d.U / d.eps) * d.eps ≤ 32 * d.U := Nat.div_mul_le_self _ _
  have hmul_r : ((32 * d.U / d.eps : ℕ) : ℝ) * (d.eps : ℝ) ≤ 32 * (d.U : ℝ) := by
    exact_mod_cast hmul
  rw [div_div, div_le_div_iff₀ (by positivity) hDpos]
  linarith

theorem solveEps0Real_le_33_32 {d : DirectedSpectralData} (h : d.Valid) :
    solveEps0Real d.U d.eps ≤ (33 / 32 : ℝ) * (d.ε / 32) := by
  unfold DirectedSpectralData.ε solveEps0Real
  set D := solveEps0Den d.U d.eps
  have hD32 : 32 ≤ D := solveEps0Den_ge32 h
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUpos : (0 : ℝ) < (d.U : ℝ) := h.U_pos_real
  have hlt : 32 * d.U < d.eps * (D + 1) := by
    have hdm := Nat.div_add_mod (32 * d.U) d.eps
    have hmd := Nat.mod_lt (32 * d.U) h.eps_pos
    dsimp only [D, solveEps0Den]
    nlinarith
  have h33 : 32 * (D + 1) ≤ 33 * D := by omega
  have hnat : 32 * (32 * d.U) ≤ 33 * d.eps * D := by nlinarith
  have hr : (32 : ℝ) * (32 * (d.U : ℝ)) ≤ 33 * (d.eps : ℝ) * (D : ℝ) := by
    exact_mod_cast hnat
  have hrew : (33 / 32 : ℝ) * ((d.eps : ℝ) / (d.U : ℝ) / 32) =
      (33 * (d.eps : ℝ)) / (32 * (32 * (d.U : ℝ))) := by ring
  rw [hrew, div_le_div_iff₀ hDpos (by positivity)]
  linarith

theorem solveEps0Real_prod_bounds {d : DirectedSpectralData} (h : d.Valid) :
    (1 + 11 * solveEps0Real d.U d.eps) * (1 + d.ε / 16) ≤ 1 + d.ε ∧
    (1 + 11 * solveEps0Real d.U d.eps) * (1 + d.ε / 16) ≤ 4 := by
  have he0_pos : 0 < solveEps0Real d.U d.eps := solveEps0Real_pos h
  have he0_le : solveEps0Real d.U d.eps ≤ (33 / 32 : ℝ) * (d.ε / 32) := solveEps0Real_le_33_32 h
  have heps_pos : 0 < d.ε := h.eps_pos_real
  have heps_le : d.ε ≤ 1 := dsd_eps_le_one h
  constructor
  · nlinarith only [he0_pos, he0_le, heps_pos, heps_le]
  · nlinarith only [he0_pos, he0_le, heps_pos, heps_le]

theorem solveEps0Real_balance_le {d : DirectedSpectralData} (h : d.Valid) :
    8 * d.effKappa / solveEps0Real d.U d.eps ≤ 8 * d.effKappa / (d.ε / 32) := by
  have h1 : d.ε / 32 ≤ solveEps0Real d.U d.eps := dsd_eps_div32_le_solveEps0Real h
  have h2 : 0 < d.ε / 32 := by linarith [h.eps_pos_real]
  have h3 : 0 ≤ 8 * d.effKappa := by have := dsd_effKappa_pos h; linarith
  exact div_le_div_of_nonneg_left h3 h2 h1

theorem mmwuRoundCount_ge_solveEps0Real {d : DirectedSpectralData} (h : d.Valid) :
    32 * Real.log (d.n : ℝ) / (solveEps0Real d.U d.eps) ^ 2 ≤
      (mmwuRoundCount d.n d.U d.eps : ℝ) := by
  have h1 := mmwuRoundCount_ge h
  have h2 : d.ε / 32 ≤ solveEps0Real d.U d.eps := dsd_eps_div32_le_solveEps0Real h
  have h3 : 0 < d.ε / 32 := by linarith [h.eps_pos_real]
  have hsq : (d.ε / 32) ^ 2 ≤ (solveEps0Real d.U d.eps) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt h3) h2 2
  have hlog_nn : 0 ≤ 32 * Real.log (d.n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (d.n : ℝ) := by exact_mod_cast (by have := h.n_ge_two; omega : 1 ≤ d.n)
    exact mul_nonneg (by norm_num) (Real.log_nonneg hn1)
  exact (div_le_div_of_nonneg_left hlog_nn (sq_pos_of_pos h3) hsq).trans h1

theorem solveEffKappa_eq {d : DirectedSpectralData} :
    (solveEffKappaNum d : ℝ) / (solveEffKappaDen d : ℝ) = d.effKappa := by
  unfold solveEffKappaNum solveEffKappaDen DirectedSpectralData.effKappa DirectedSpectralData.κ
  split_ifs <;> simp

theorem solveEffKappa_bounds {d : DirectedSpectralData} (h : d.Valid) :
    1 ≤ solveEffKappaDen d ∧ solveEffKappaDen d ≤ solveEffKappaNum d ∧
    solveEffKappaNum d ≤ d.R ^ 3 ∧ solveEffKappaDen d ≤ d.R := by
  have hUR : d.U ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hnR : d.n ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hR1 : 1 ≤ d.R := by unfold DirectedSpectralData.R; omega
  unfold solveEffKappaNum solveEffKappaDen
  split_ifs with h0
  · refine ⟨le_rfl, h.piTotal_pos, ?_, hR1⟩
    have hpt : d.piTotal ≤ d.n * d.U ^ 2 := by
      unfold DirectedSpectralData.piTotal
      calc ∑ v : Fin d.n, d.piNum v ≤ ∑ _v : Fin d.n, d.U ^ 2 :=
            Finset.sum_le_sum fun v _ => h.pi_le v
        _ = d.n * d.U ^ 2 := by simp [Finset.sum_const]
    calc d.piTotal ≤ d.n * d.U ^ 2 := hpt
      _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul hnR (Nat.pow_le_pow_left hUR 2)
      _ = d.R ^ 3 := by ring
  · refine ⟨h.kappaDen_pos, h.kappa_ge_one h0, ?_, le_trans h.kappaDen_le hUR⟩
    have h1 : d.kappaNum ≤ d.R ^ 2 := (h.kappaNum_le).trans (Nat.pow_le_pow_left hUR 2)
    have h2 : d.R ^ 2 ≤ d.R ^ 3 := Nat.pow_le_pow_right hR1 (by decide)
    exact h1.trans h2

theorem solveGammaHatDen_pos {d : DirectedSpectralData} (h : d.Valid) :
    0 < solveGammaHatDen d :=
  Nat.mul_pos (solveEps0Den_pos h) (sigmaGridDen_pos h)

theorem solveGammaHat_eq {d : DirectedSpectralData} (h : d.Valid) (j : ℕ) :
    (solveGammaHatNum d j : ℝ) / (solveGammaHatDen d : ℝ) =
      (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d j := by
  unfold solveGammaHatNum solveGammaHatDen solveEps0Real sigmaGrid
  have hD : (solveEps0Den d.U d.eps : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (solveEps0Den_pos h)
  have hS : (sigmaGridDen d : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (sigmaGridDen_pos h)
  push_cast
  field_simp [hD, hS]

theorem solveDHist_pos {d : DirectedSpectralData} (h : d.Valid) :
    1 ≤ solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) := by
  unfold solveDHist
  have h1 := solveEps0Den_pos h
  have h2 := h.piTotal_pos
  have h3 : 1 ≤ 4 * d.m * sigmaGridDen d + d.n := by have := h.n_ge_two; omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) h2) h3

theorem solveDHist_le_poly {d : DirectedSpectralData} (h : d.Valid) :
    solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) ≤ 600000 * d.R ^ 8 := by
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hR1 : 1 ≤ d.R := by omega
  have hnR : d.n ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hmR : d.m ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hUR : d.U ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hpt : d.piTotal ≤ d.R ^ 3 := by
    unfold DirectedSpectralData.piTotal
    calc ∑ v : Fin d.n, d.piNum v ≤ ∑ _v : Fin d.n, d.U ^ 2 :=
          Finset.sum_le_sum fun v _ => h.pi_le v
      _ = d.n * d.U ^ 2 := by simp [Finset.sum_const]
      _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul hnR (Nat.pow_le_pow_left hUR 2)
      _ = d.R ^ 3 := by ring
  have hsig := (sigmaGrid_poly_bounds h (j := 0) (Nat.zero_le _)).2.1
  have heps := solveEps0Den_le_32R h
  have hterm : 4 * d.m * sigmaGridDen d + d.n ≤ 273 * d.R ^ 3 := by
    have h1 : 4 * d.m * sigmaGridDen d ≤ 4 * d.R * (68 * d.R ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hmR) hsig
    have h2 : d.n ≤ d.R ^ 3 := by
      have : d.R ≤ d.R ^ 3 := le_self_pow₀ hR1 (by decide)
      omega
    have h3 : 4 * d.R * (68 * d.R ^ 2) = 272 * d.R ^ 3 := by ring
    omega
  unfold solveDHist
  calc 64 * solveEps0Den d.U d.eps * d.piTotal * (4 * d.m * sigmaGridDen d + d.n)
      ≤ 64 * (32 * d.R) * d.R ^ 3 * (273 * d.R ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 heps) hpt) hterm
    _ = 559104 * d.R ^ 7 := by ring
    _ ≤ 600000 * d.R ^ 8 := by
        have h78 : d.R ^ 7 ≤ d.R ^ 8 := Nat.pow_le_pow_right hR1 (by decide)
        exact Nat.mul_le_mul (by decide) h78

/-! ## 2. Quadratic Identities & Snapped-History MMWU Infeasibility -/

/-- Exact quadratic identity for `B'⁻¹ - B⁻¹` when `B, B'` are symmetric positive definite:
`wᵀ (B'⁻¹ - B⁻¹) w = (v - u)ᵀ B' (v - u) + uᵀ (B - B') u` where `u = B⁻¹ w, v = B'⁻¹ w`. -/
private theorem posDef_inv_sub_inv_quad {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB' : B'.PosDef) (w : Fin n → ℝ) :
    let u := B⁻¹ *ᵥ w
    let v := B'⁻¹ *ᵥ w
    w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) =
      (v - u) ⬝ᵥ (B' *ᵥ (v - u)) + u ⬝ᵥ ((B - B') *ᵥ u) := by
  intro u v
  have hBu : B *ᵥ u = w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
      Matrix.one_mulVec]
  have hB'v : B' *ᵥ v = w := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB'.isUnit),
      Matrix.one_mulVec]
  have hB'sym : B'ᵀ = B' := Matrix.isHermitian_iff_isSymm.mp hB'.isHermitian
  have hcross : u ⬝ᵥ (B' *ᵥ v) = v ⬝ᵥ (B' *ᵥ u) := by
    calc u ⬝ᵥ (B' *ᵥ v) = (u ᵥ* B') ⬝ᵥ v := Matrix.dotProduct_mulVec u B' v
      _ = (B'ᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (B' *ᵥ u) ⬝ᵥ v := by rw [hB'sym]
      _ = v ⬝ᵥ (B' *ᵥ u) := dotProduct_comm _ _
  have hlhs : w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) = v ⬝ᵥ w - u ⬝ᵥ w := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm w v, dotProduct_comm w u]
  rw [hlhs]
  have h1 : (v - u) ⬝ᵥ (B' *ᵥ (v - u)) =
      v ⬝ᵥ (B' *ᵥ v) - v ⬝ᵥ (B' *ᵥ u) - u ⬝ᵥ (B' *ᵥ v) + u ⬝ᵥ (B' *ᵥ u) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
  have h2 : u ⬝ᵥ ((B - B') *ᵥ u) = u ⬝ᵥ (B *ᵥ u) - u ⬝ᵥ (B' *ᵥ u) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [h1, h2, ← hcross, hB'v, hBu]
  ring

/-- Upper quadratic identity for `B'⁻¹ - B⁻¹`:
`wᵀ (B'⁻¹ - B⁻¹) w = vᵀ (B - B') v - (v - u)ᵀ B (v - u)` where `u = B⁻¹ w, v = B'⁻¹ w`. -/
private theorem posDef_inv_sub_inv_quad_upper {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB' : B'.PosDef) (w : Fin n → ℝ) :
    let u := B⁻¹ *ᵥ w
    let v := B'⁻¹ *ᵥ w
    w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) =
      v ⬝ᵥ ((B - B') *ᵥ v) - (v - u) ⬝ᵥ (B *ᵥ (v - u)) := by
  intro u v
  have hBu : B *ᵥ u = w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
      Matrix.one_mulVec]
  have hB'v : B' *ᵥ v = w := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB'.isUnit),
      Matrix.one_mulVec]
  have hBsym : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
  have hcross : v ⬝ᵥ (B *ᵥ u) = u ⬝ᵥ (B *ᵥ v) := by
    calc v ⬝ᵥ (B *ᵥ u) = (v ᵥ* B) ⬝ᵥ u := Matrix.dotProduct_mulVec v B u
      _ = (Bᵀ *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = (B *ᵥ v) ⬝ᵥ u := by rw [hBsym]
      _ = u ⬝ᵥ (B *ᵥ v) := dotProduct_comm _ _
  have hlhs : w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) = v ⬝ᵥ w - u ⬝ᵥ w := by
    rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_comm w v, dotProduct_comm w u]
  rw [hlhs]
  have h1 : (v - u) ⬝ᵥ (B *ᵥ (v - u)) =
      v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (B *ᵥ u) - u ⬝ᵥ (B *ᵥ v) + u ⬝ᵥ (B *ᵥ u) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
  have h2 : v ⬝ᵥ ((B - B') *ᵥ v) = v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (B' *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [h1, h2, ← hcross, hB'v, hBu]
  ring

private theorem posDef_inv_sub_inv_psd {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB' : B'.PosDef) (hdiff : (B - B').PosSemidef) :
    (B'⁻¹ - B⁻¹).PosSemidef := by
  have hherm : (B'⁻¹ - B⁻¹).IsHermitian :=
    hB'.inv.isHermitian.sub hB.inv.isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun w => ?_⟩
  simp only [star_trivial]
  rw [posDef_inv_sub_inv_quad hB hB' w]
  have h1 := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hB'.posSemidef).2 (B'⁻¹ *ᵥ w - B⁻¹ *ᵥ w)
  have h2 := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hdiff).2 (B⁻¹ *ᵥ w)
  simp only [star_trivial] at h1 h2
  exact add_nonneg h1 h2

/-- Trace of a product of two PSD real matrices is nonnegative. -/
private theorem trace_mul_nonneg_of_psd {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (A * Q).trace := by
  have hQh : Q.IsHermitian := hQ.1
  let U : Matrix (Fin n) (Fin n) ℝ := hQh.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal hQh.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hQh.spectral_theorem
  rw [hspec]
  calc (A * (U * Matrix.diagonal hQh.eigenvalues * star U)).trace
      = (star U * A * U * Matrix.diagonal hQh.eigenvalues).trace := by
        rw [← Matrix.mul_assoc A (U * Matrix.diagonal hQh.eigenvalues) (star U),
          Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = ∑ i : Fin n, (star U * A * U) i i * hQh.eigenvalues i := by
        simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    _ ≥ 0 := by
        refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (hQ.eigenvalues_nonneg i)
        have hU := hA.conjTranspose_mul_mul_same U
        have h := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hU).2 (Pi.single i (1 : ℝ))
        rw [Matrix.star_eq_conjTranspose]
        simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using h

private theorem regLaplacian_sub_eq {n m : ℕ} (G : MathDigraph n m) (σ ε₀ κ : ℝ)
    (x x' : Fin m → ℝ) (d d' : Fin n → ℝ) :
    regLaplacian G σ ε₀ κ x d - regLaplacian G σ ε₀ κ x' d' =
      regLaplacian G σ ε₀ κ (fun e => x e - x' e) (fun v => d v - d' v) := by
  ext u v
  simp only [regLaplacian, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, laplacianMatrix, Matrix.of_apply]
  have h1 : (∑ e : Fin m, x e *
        ((if G.tail e = u then (1 : ℝ) else 0) - (if G.head e = u then 1 else 0)) *
        ((if G.tail e = v then (1 : ℝ) else 0) - (if G.head e = v then 1 else 0))) -
      (∑ e : Fin m, x' e *
        ((if G.tail e = u then (1 : ℝ) else 0) - (if G.head e = u then 1 else 0)) *
        ((if G.tail e = v then (1 : ℝ) else 0) - (if G.head e = v then 1 else 0))) =
      ∑ e : Fin m, (x e - x' e) *
        ((if G.tail e = u then (1 : ℝ) else 0) - (if G.head e = u then 1 else 0)) *
        ((if G.tail e = v then (1 : ℝ) else 0) - (if G.head e = v then 1 else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  split_ifs <;> linarith [congrArg (1 / σ * ·) h1]

private theorem regLaplacian_posSemidef {n m : ℕ} (G : MathDigraph n m)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (regLaplacian G σ ε₀ κ x d).PosSemidef := by
  have heq : regLaplacian G σ ε₀ κ x d =
      groundedLaplacian (fun v => (ε₀ / κ) * d v) G.tail G.head (fun e => (1 / σ) * x e) := by
    unfold regLaplacian groundedLaplacian
    rw [add_comm]
    congr 1
    · ext u v; by_cases huv : u = v <;> simp [huv]
    · ext u v
      simp only [Matrix.smul_apply, smul_eq_mul, laplacianMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
  rw [heq]
  have hsym : (groundedLaplacian (fun v => (ε₀ / κ) * d v) G.tail G.head
      (fun e => (1 / σ) * x e)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    unfold groundedLaplacian
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.diagonal_transpose]
    congr 1
    exact laplacianMatrix_isSymm _ _ _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun v => ?_⟩
  simp only [star_trivial]
  rw [groundedLaplacian_quadForm]
  refine add_nonneg (Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (hd u)) (sq_nonneg _))
    (Finset.sum_nonneg fun e _ => mul_nonneg (mul_nonneg (by positivity) (hx e)) (sq_nonneg _))

/-- Monotonicity of regularized loss: `0 ≤ x' ≤ x, 0 ≤ d' ≤ d → M̃(x', d') ⪯ M̃(x, d)`. -/
theorem regLossMatrix_sub_psd {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x x' : Fin m → ℝ} {d d' : Fin n → ℝ}
    (hx' : ∀ e, 0 ≤ x' e) (hd' : ∀ v, 0 ≤ d' v)
    (hxe : ∀ e, x' e ≤ x e) (hdv : ∀ v, d' v ≤ d v) :
    (regLossMatrix G π σ ε₀ κ x d - regLossMatrix G π σ ε₀ κ x' d').PosSemidef := by
  have hx : ∀ e, 0 ≤ x e := fun e => (hx' e).trans (hxe e)
  have hd : ∀ v, 0 ≤ d v := fun v => (hd' v).trans (hdv v)
  set B := piDiag π + regLaplacian G σ ε₀ κ x d
  set B' := piDiag π + regLaplacian G σ ε₀ κ x' d'
  have hB : B.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hB' : B'.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx' hd'
  have hdiff_eq : B - B' = regLaplacian G σ ε₀ κ (fun e => x e - x' e) (fun v => d v - d' v) := by
    dsimp only [B, B']; rw [add_sub_add_left_eq_sub, regLaplacian_sub_eq]
  have hdiff_psd : (B - B').PosSemidef := by
    rw [hdiff_eq]
    exact regLaplacian_posSemidef G hσ hε₀ hκ (fun e => sub_nonneg.mpr (hxe e))
      (fun v => sub_nonneg.mpr (hdv v))
  have hinv_psd : (B'⁻¹ - B⁻¹).PosSemidef := posDef_inv_sub_inv_psd hB hB' hdiff_psd
  have hfactor : regLossMatrix G π σ ε₀ κ x d - regLossMatrix G π σ ε₀ κ x' d' =
      (piSqrt π * projU π)ᴴ * (B'⁻¹ - B⁻¹) * (piSqrt π * projU π) := by
    have hP_h := projU_isHermitian π
    have hS_h : (piSqrt π).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
    unfold regLossMatrix
    rw [rawLossMatrix_eq_one_sub, rawLossMatrix_eq_one_sub]
    rw [Matrix.conjTranspose_mul, hP_h.eq, hS_h.eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hfactor]
  exact hinv_psd.conjTranspose_mul_mul_same _

/-- Trace monotonicity for PSD `Q`: `M̃(x', d') ⪯ M̃(x, d) → Tr(M̃' Q) ≤ Tr(M̃ Q)`. -/
theorem regLossMatrix_trace_mono {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x x' : Fin m → ℝ} {d d' : Fin n → ℝ}
    (hx' : ∀ e, 0 ≤ x' e) (hd' : ∀ v, 0 ≤ d' v)
    (hxe : ∀ e, x' e ≤ x e) (hdv : ∀ v, d' v ≤ d v)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    (regLossMatrix G π σ ε₀ κ x' d' * Q).trace ≤
      (regLossMatrix G π σ ε₀ κ x d * Q).trace := by
  have hpsd := regLossMatrix_sub_psd G π hσ hε₀ hκ hx' hd' hxe hdv
  have htr := trace_mul_nonneg_of_psd hpsd hQ
  rw [Matrix.sub_mul, Matrix.trace_sub] at htr
  linarith

/-- Perturbation trace bound for downward-snapped `(x', d')`:
`Tr((M̃(x, d) - M̃(x', d')) Q) ≤ (1 / π_min) · ((4 m / σ) δ_x + (ε₀ / κ) n δ_d)`
for any PSD `Q` with `Tr(Q) = 1`. -/
theorem regLossMatrix_diff_trace_le {n m : ℕ} (G : MathDigraph n m) (π : ProbMeasure n)
    {σ ε₀ κ π_min δ_x δ_d : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    (hπ_pos : 0 < π_min) (hπ_lb : ∀ v : Fin n, π_min ≤ π v)
    {x x' : Fin m → ℝ} {d d' : Fin n → ℝ}
    (hx' : ∀ e, 0 ≤ x' e) (hd' : ∀ v, 0 ≤ d' v)
    (hxe : ∀ e, x' e ≤ x e) (hdv : ∀ v, d' v ≤ d v)
    (hdx : ∀ e, x e - x' e ≤ δ_x) (hdd : ∀ v, d v - d' v ≤ δ_d)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hQtr : Q.trace = 1) :
    ((regLossMatrix G π σ ε₀ κ x d - regLossMatrix G π σ ε₀ κ x' d') * Q).trace ≤
      (1 / π_min) * ((4 * (m : ℝ) / σ) * δ_x + (ε₀ / κ) * (n : ℝ) * δ_d) := by
  set C := (1 / π_min) * ((4 * (m : ℝ) / σ) * δ_x + (ε₀ / κ) * (n : ℝ) * δ_d)
  set M := regLossMatrix G π σ ε₀ κ x d
  set M' := regLossMatrix G π σ ε₀ κ x' d'
  have hx : ∀ e, 0 ≤ x e := fun e => (hx' e).trans (hxe e)
  have hd : ∀ v, 0 ≤ d v := fun v => (hd' v).trans (hdv v)
  set B := piDiag π + regLaplacian G σ ε₀ κ x d
  set B' := piDiag π + regLaplacian G σ ε₀ κ x' d'
  have hB : B.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hB' : B'.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx' hd'
  have hPi_pd : (piDiag π).PosDef := by
    rw [piDiag, Matrix.posDef_diagonal_iff]; exact π.pos
  have hB'_ge_Pi : (B' - piDiag π).PosSemidef := by
    have : B' - piDiag π = regLaplacian G σ ε₀ κ x' d' := by dsimp [B']; abel
    rw [this]; exact regLaplacian_posSemidef G hσ hε₀ hκ hx' hd'
  have hC_psd : (C • (1 : Matrix (Fin n) (Fin n) ℝ) - (M - M')).PosSemidef := by
    have hherm : (C • (1 : Matrix (Fin n) (Fin n) ℝ) - (M - M')).IsHermitian := by
      have h1 : (C • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
      have h2 := (regLossMatrix_sub_psd G π hσ hε₀ hκ hx' hd' hxe hdv).1
      exact h1.sub h2
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun z => ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    set w := piSqrt π *ᵥ (projU π *ᵥ z)
    set v := B'⁻¹ *ᵥ w
    set u := B⁻¹ *ᵥ w
    have hfactor : z ⬝ᵥ ((M - M') *ᵥ z) = w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) := by
      have hP_h := projU_isHermitian π
      have hS_h : (piSqrt π).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
      have hMat : M - M' = (piSqrt π * projU π)ᵀ * (B'⁻¹ - B⁻¹) * (piSqrt π * projU π) := by
        unfold M M' regLossMatrix
        rw [rawLossMatrix_eq_one_sub, rawLossMatrix_eq_one_sub, Matrix.transpose_mul,
          Matrix.isHermitian_iff_isSymm.mp hP_h, Matrix.isHermitian_iff_isSymm.mp hS_h]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      rw [hMat]
      calc z ⬝ᵥ (((piSqrt π * projU π)ᵀ * (B'⁻¹ - B⁻¹) * (piSqrt π * projU π)) *ᵥ z)
          = z ⬝ᵥ ((piSqrt π * projU π)ᵀ *ᵥ ((B'⁻¹ - B⁻¹) *ᵥ ((piSqrt π * projU π) *ᵥ z))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = ((piSqrt π * projU π) *ᵥ z) ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ ((piSqrt π * projU π) *ᵥ z)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) := by
            simp only [w, Matrix.mulVec_mulVec]
    have hquad_le : w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w) ≤ v ⬝ᵥ ((B - B') *ᵥ v) := by
      rw [posDef_inv_sub_inv_quad_upper hB hB' w]
      have hnn := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hB.posSemidef).2 (v - u)
      simp only [star_trivial] at hnn
      linarith
    -- Bound `∑ r, (v r)^2 ≤ (1 / π_min) * (z ⬝ᵥ z)`.
    have hv_norm : π_min * (v ⬝ᵥ v) ≤ z ⬝ᵥ z := by
      have h1 : π_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (piDiag π *ᵥ v) := by
        simp only [dotProduct, piDiag, Matrix.mulVec_diagonal, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        have hsq : 0 ≤ v r * v r := mul_self_nonneg (v r)
        nlinarith [hπ_lb r]
      have h2 : v ⬝ᵥ (piDiag π *ᵥ v) ≤ v ⬝ᵥ (B' *ᵥ v) := by
        have hnn := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hB'_ge_Pi).2 v
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
        linarith
      have h3 : v ⬝ᵥ (B' *ᵥ v) = w ⬝ᵥ (B'⁻¹ *ᵥ w) := by
        have hB'v : B' *ᵥ v = w := by
          dsimp only [v]
          rw [Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB'.isUnit),
            Matrix.one_mulVec]
        rw [hB'v, dotProduct_comm]
      have h4 : w ⬝ᵥ (B'⁻¹ *ᵥ w) ≤ w ⬝ᵥ ((piDiag π)⁻¹ *ᵥ w) := by
        have hinv := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp
          (posDef_inv_sub_inv_psd hB' hPi_pd hB'_ge_Pi)).2 w
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hinv
        linarith
      have h5 : w ⬝ᵥ ((piDiag π)⁻¹ *ᵥ w) = (projU π *ᵥ z) ⬝ᵥ (projU π *ᵥ z) := by
        have hPi_inv : (piDiag π)⁻¹ = Matrix.diagonal (fun r => (π r)⁻¹) := by
          refine Matrix.inv_eq_right_inv ?_
          unfold piDiag; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j <;>
            simp [Matrix.one_apply, hij, mul_inv_cancel₀ (ne_of_gt (π.pos j))]
        dsimp only [w]
        simp only [dotProduct, hPi_inv, piSqrt, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpr : 0 < π r := π.pos r
        have hsq : Real.sqrt (π r) ^ 2 = π r := Real.sq_sqrt (le_of_lt hpr)
        field_simp [ne_of_gt hpr]
        rw [hsq]; ring
      have h6 : (projU π *ᵥ z) ⬝ᵥ (projU π *ᵥ z) ≤ z ⬝ᵥ z := by
        have h1mP : ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π).PosSemidef := by
          have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - projU π = (1 - projU π)ᴴ * (1 - projU π) := by
            simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (projU_isHermitian π).eq,
              Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, projU_mul_self]
            abel
          rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
        have hnn := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp h1mP).2 z
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnn
        have hP2 : (projU π *ᵥ z) ⬝ᵥ (projU π *ᵥ z) = z ⬝ᵥ (projU π *ᵥ z) := by
          calc (projU π *ᵥ z) ⬝ᵥ (projU π *ᵥ z)
              = (projU π *ᵥ z) ⬝ᵥ (projU π *ᵥ z) := rfl
            _ = ((projU π *ᵥ z) ᵥ* projU π) ⬝ᵥ z := Matrix.dotProduct_mulVec _ _ _
            _ = ((projU π)ᵀ *ᵥ (projU π *ᵥ z)) ⬝ᵥ z := by rw [Matrix.mulVec_transpose]
            _ = ((projU π * projU π) *ᵥ z) ⬝ᵥ z := by
                rw [(projU_isSymm π).eq, Matrix.mulVec_mulVec]
            _ = z ⬝ᵥ (projU π *ᵥ z) := by rw [projU_mul_self, dotProduct_comm]
        linarith
      linarith
    -- Bound `v ⬝ᵥ ((B - B') *ᵥ v) ≤ ((4 m / σ) δ_x + (ε₀ / κ) n δ_d) * (v ⬝ᵥ v)`.
    have hdiff_v : v ⬝ᵥ ((B - B') *ᵥ v) ≤
        ((4 * (m : ℝ) / σ) * δ_x + (ε₀ / κ) * (n : ℝ) * δ_d) * (v ⬝ᵥ v) := by
      have heq : B - B' = groundedLaplacian (fun r => (ε₀ / κ) * (d r - d' r)) G.tail G.head
          (fun e => (1 / σ) * (x e - x' e)) := by
        have h1 : B - B' = regLaplacian G σ ε₀ κ (fun e => x e - x' e) (fun r => d r - d' r) := by
          dsimp only [B, B']; rw [add_sub_add_left_eq_sub, regLaplacian_sub_eq]
        rw [h1]
        unfold regLaplacian groundedLaplacian
        rw [add_comm]
        congr 1
        · ext a b; by_cases hab : a = b <;> simp [hab]
        · ext a b
          simp only [Matrix.smul_apply, smul_eq_mul, laplacianMatrix, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      rw [heq, groundedLaplacian_quadForm]
      have hvv_eq : v ⬝ᵥ v = ∑ r : Fin n, (v r) ^ 2 := by
        simp only [dotProduct, sq]
      have hsq_le : ∀ r : Fin n, (v r) ^ 2 ≤ v ⬝ᵥ v := fun r => by
        rw [hvv_eq]
        exact Finset.single_le_sum (fun u _ => sq_nonneg (v u)) (Finset.mem_univ r)
      have hsum_d : ∑ r : Fin n, (ε₀ / κ) * (d r - d' r) * (v r) ^ 2 ≤
          (ε₀ / κ) * (n : ℝ) * δ_d * (v ⬝ᵥ v) := by
        calc ∑ r : Fin n, (ε₀ / κ) * (d r - d' r) * (v r) ^ 2
            ≤ ∑ _r : Fin n, (ε₀ / κ) * δ_d * (v ⬝ᵥ v) := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hnn1 : 0 ≤ (ε₀ / κ) * (d r - d' r) :=
                mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (sub_nonneg.mpr (hdv r))
              have hle1 : (ε₀ / κ) * (d r - d' r) ≤ (ε₀ / κ) * δ_d :=
                mul_le_mul_of_nonneg_left (hdd r) (div_nonneg hε₀ (le_of_lt hκ))
              exact mul_le_mul hle1 (hsq_le r) (sq_nonneg _)
                (mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (le_trans (sub_nonneg.mpr (hdv r)) (hdd r)))
          _ = (ε₀ / κ) * (n : ℝ) * δ_d * (v ⬝ᵥ v) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hsum_x : ∑ e : Fin m, (1 / σ) * (x e - x' e) * (v (G.tail e) - v (G.head e)) ^ 2 ≤
          (4 * (m : ℝ) / σ) * δ_x * (v ⬝ᵥ v) := by
        calc ∑ e : Fin m, (1 / σ) * (x e - x' e) * (v (G.tail e) - v (G.head e)) ^ 2
            ≤ ∑ _e : Fin m, (1 / σ) * δ_x * (4 * (v ⬝ᵥ v)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hle1 : (1 / σ) * (x e - x' e) ≤ (1 / σ) * δ_x :=
                mul_le_mul_of_nonneg_left (hdx e) (by positivity)
              have hle2 : (v (G.tail e) - v (G.head e)) ^ 2 ≤ 4 * (v ⬝ᵥ v) := by
                have h2 : (v (G.tail e) - v (G.head e)) ^ 2 ≤
                    2 * (v (G.tail e)) ^ 2 + 2 * (v (G.head e)) ^ 2 := by
                  nlinarith [sq_nonneg (v (G.tail e) + v (G.head e))]
                linarith [hsq_le (G.tail e), hsq_le (G.head e)]
              exact mul_le_mul hle1 hle2 (sq_nonneg _)
                (mul_nonneg (by positivity) (le_trans (sub_nonneg.mpr (hxe e)) (hdx e)))
          _ = (4 * (m : ℝ) / σ) * δ_x * (v ⬝ᵥ v) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    have hcoeff_nn : 0 ≤ (4 * (m : ℝ) / σ) * δ_x + (ε₀ / κ) * (n : ℝ) * δ_d := by
      have h1 : 0 ≤ (4 * (m : ℝ) / σ) * δ_x := by
        by_cases hm0 : m = 0
        · simp [hm0]
        · have he0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
          have hdx_nn : 0 ≤ δ_x := (sub_nonneg.mpr (hxe he0)).trans (hdx he0)
          positivity
      have h2 : 0 ≤ (ε₀ / κ) * (n : ℝ) * δ_d := by
        by_cases hn0 : n = 0
        · simp [hn0]
        · have hv0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
          have hdd_nn : 0 ≤ δ_d := (sub_nonneg.mpr (hdv hv0)).trans (hdd hv0)
          positivity
      linarith
    have hvv_le : v ⬝ᵥ v ≤ (1 / π_min) * (z ⬝ᵥ z) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hπ_pos]; linarith
    have hfin : z ⬝ᵥ ((M - M') *ᵥ z) ≤ C * (z ⬝ᵥ z) := by
      rw [hfactor]
      calc w ⬝ᵥ ((B'⁻¹ - B⁻¹) *ᵥ w)
          ≤ v ⬝ᵥ ((B - B') *ᵥ v) := hquad_le
        _ ≤ ((4 * (m : ℝ) / σ) * δ_x + (ε₀ / κ) * (n : ℝ) * δ_d) * (v ⬝ᵥ v) := hdiff_v
        _ ≤ ((4 * (m : ℝ) / σ) * δ_x + (ε₀ / κ) * (n : ℝ) * δ_d) * ((1 / π_min) * (z ⬝ᵥ z)) :=
            mul_le_mul_of_nonneg_left hvv_le hcoeff_nn
        _ = C * (z ⬝ᵥ z) := by dsimp only [C]; ring
    simp only [Matrix.sub_mulVec, dotProduct_sub] at hfin
    linarith
  have htr := trace_mul_nonneg_of_psd hC_psd hQ
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hQtr, mul_one] at htr
  linarith

/-- **Snapped-History MMWU Infeasibility Theorem**:
if `T ≥ 32 ln n / ε₀²` rounds return exact `(xs s, ds s) ∈ D(G, c)` whose downward-snapped
copies `(xs' s, ds' s)` (`0 ≤ xs' ≤ xs`, `0 ≤ ds' ≤ ds`, error `≤ 1 / D_hist`) generate
Gibbs states `Q'_t` with `(M(xs t, ds t) * Q'_t).trace ≥ 1/2 + (21/32) ε₀`, and
`(1 / π_min) · (4 m / σ + ε₀ n / κ) / D_hist ≤ ε₀ / 32`, then `σ ≤ gammaKappa G π c κ`! -/
theorem mmwu_snapped_infeasible {n m T : ℕ} (hn : 2 ≤ n) (hT : 0 < T)
    (G : MathDigraph n m) (π : ProbMeasure n) (c : Capacities G)
    {σ ε₀ κ π_min D_h : ℝ} (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hκ : 1 ≤ κ)
    (hπ_pos : 0 < π_min) (hπ_lb : ∀ v : Fin n, π_min ≤ π v) (hDh_pos : 0 < D_h)
    (hDh_err : (1 / π_min) * ((4 * (m : ℝ) / σ) * (1 / D_h) + (ε₀ / κ) * (n : ℝ) * (1 / D_h)) ≤
      ε₀ / 32)
    (hfeas : ∀ v : Fin n, π v ≤ κ / (1 + κ))
    (hT_ge : 32 * Real.log (n : ℝ) / ε₀ ^ 2 ≤ (T : ℝ))
    (xs xs' : Fin T → Fin m → ℝ) (ds ds' : Fin T → Fin n → ℝ)
    (hdom : ∀ t : Fin T, IsInDomainD G c (xs t) (ds t))
    (hxs'_nn : ∀ t e, 0 ≤ xs' t e) (hds'_nn : ∀ t v, 0 ≤ ds' t v)
    (hxs'_le : ∀ t e, xs' t e ≤ xs t e) (hds'_le : ∀ t v, ds' t v ≤ ds t v)
    (hxs'_err : ∀ t e, xs t e - xs' t e ≤ 1 / D_h)
    (hds'_err : ∀ t v, ds t v - ds' t v ≤ 1 / D_h)
    (hpay : ∀ t : Fin T,
      let M' : Fin T → Matrix (Fin n) (Fin n) ℝ :=
        fun s => regLossMatrix G π σ ε₀ κ (xs' s) (ds' s)
      let W' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k =>
        projU π * NormedSpace.exp ((-(ε₀ / 4)) •
          ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < k), M' s) * projU π
      let Q' : Fin T → Matrix (Fin n) (Fin n) ℝ := fun s => ((W' s.val).trace)⁻¹ • W' s.val
      1 / 2 + (21 / 32 : ℝ) * ε₀ ≤ (regLossMatrix G π σ ε₀ κ (xs t) (ds t) * Q' t).trace) :
    σ ≤ gammaKappa G π c κ := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c f }.Nonempty := by
    obtain ⟨f0, hf0⟩ := (exists_isBalanced_iff π hκ).mpr ⟨hn, hfeas⟩
    exact ⟨embedCost G c f0, f0, hf0, rfl⟩
  unfold gammaKappa
  refine le_csInf hne ?_
  rintro r ⟨fStar, hfBal, rfl⟩
  by_contra hlt
  push Not at hlt
  have hfCost : embedCost G c fStar ≤ σ := le_of_lt hlt
  let M' : Fin T → Matrix (Fin n) (Fin n) ℝ :=
    fun s => regLossMatrix G π σ ε₀ κ (xs' s) (ds' s)
  let QStar : Matrix (Fin n) (Fin n) ℝ := piSqrt π * gramMatrix fStar * piSqrt π
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fStar
  have hgram_eq : gramMatrix fStar = F * Fᵀ := by
    ext u v; simp [gramMatrix, F, Matrix.mul_apply]
  have hQ_psd : QStar.PosSemidef := by
    have heq : QStar = ((piSqrt π * F)ᴴ)ᴴ * (piSqrt π * F)ᴴ := by
      have hsym : (piSqrt π)ᵀ = piSqrt π := Matrix.diagonal_transpose _
      have hH : (piSqrt π * F)ᴴ = Fᵀ * piSqrt π := by
        change (piSqrt π * F)ᵀ = Fᵀ * piSqrt π
        rw [Matrix.transpose_mul, hsym]
      rw [Matrix.conjTranspose_conjTranspose, hH]
      dsimp only [QStar]; rw [hgram_eq]; simp only [Matrix.mul_assoc]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (piSqrt π * F)ᴴ
  have hQ_tr : QStar.trace = 1 := by
    have htr : QStar.trace = normSq π fStar := by
      simp only [QStar, normSq, vecNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        piSqrt, Matrix.diagonal_apply, gramMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp only [↓reduceIte]
          have hsq : Real.sqrt (π v) * Real.sqrt (π v) = π v :=
            Real.mul_self_sqrt (le_of_lt (π.pos v))
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc Real.sqrt (π v) * (fStar v j * fStar v j) * Real.sqrt (π v)
              = (Real.sqrt (π v) * Real.sqrt (π v)) * (fStar v j) ^ 2 := by ring
            _ = π v * (fStar v j) ^ 2 := by rw [hsq]
        · intro u _ huv; simp [Ne.symm huv]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro u _ huv; simp [huv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [htr, hfBal.1.2]
  have hfeas_t : ∀ t : Fin T, projU π * QStar * projU π = QStar ∧
      (M' t * QStar).trace ≤ 1 / 2 + ε₀ / 4 := fun t => by
    have hb := regLossMatrix_feasible_bound G π c hσ (le_of_lt hε₀) hκ_pos (hdom t) hfBal hfCost
    have hmono := regLossMatrix_trace_mono G π hσ (le_of_lt hε₀) hκ_pos
      (hxs'_nn t) (hds'_nn t) (hxs'_le t) (hds'_le t) hQ_psd
    exact ⟨hb.1, hmono.trans (hb.2.2.1.trans hb.2.2.2)⟩
  have hQ_proj : projU π * QStar * projU π = QStar := (hfeas_t ⟨0, hT⟩).1
  have hreg := mmwu_regret hT (projU_isHermitian π) (projU_mul_self π) (projU_ne_zero hn π) M'
    (fun s => (regLossMatrix_posSemidef G π hσ (le_of_lt hε₀) hκ_pos (hxs'_nn s) (hds'_nn s)).1)
    (fun s => regLossMatrix_projU G π σ ε₀ κ (xs' s) (ds' s))
    (fun s => regLossMatrix_sq_le_one G π hσ (le_of_lt hε₀) hκ_pos (hxs'_nn s) (hds'_nn s))
    (by linarith : 0 < ε₀ / 4) hQ_psd hQ_tr hQ_proj
  have hpay' : ∀ t : Fin T,
      let W' := projU π * NormedSpace.exp ((-(ε₀ / 4)) •
        ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s) * projU π
      let Q' := (W'.trace)⁻¹ • W'
      1 / 2 + (5 / 8 : ℝ) * ε₀ ≤ (M' t * Q').trace := by
    intro t W' Q'
    have hsum_h : ((-(ε₀ / 4)) •
        ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s).IsHermitian := by
      have hs : (∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s).IsHermitian :=
        isSelfAdjoint_sum _ fun s _ =>
          (regLossMatrix_posSemidef G π hσ (le_of_lt hε₀) hκ_pos (hxs'_nn s) (hds'_nn s)).1
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
        Matrix.isHermitian_iff_isSymm.mp hs]
    have hE_pd := exp_posDef hsum_h
    have hW'_psd : W'.PosSemidef := by
      have h := hE_pd.posSemidef.conjTranspose_mul_mul_same (projU π)
      rwa [(projU_isHermitian π).eq] at h
    have hW'_tr_pos : 0 < W'.trace := by
      have hP_ne := projU_ne_zero hn π
      have hex : ∃ i j : Fin n, projU π i j ≠ 0 := by
        by_contra hall; push Not at hall; exact hP_ne (Matrix.ext hall)
      obtain ⟨i, j, hij⟩ := hex
      have hcol_ne : (fun r => projU π r j) ≠ 0 := fun h0 => hij (congrFun h0 i)
      have hpos_j :=
        ((Matrix.posDef_iff_dotProduct_mulVec).mp hE_pd).2 (x := fun r => projU π r j) hcol_ne
      simp only [star_trivial] at hpos_j
      have hdiag : ∀ k : Fin n, W' k k =
          (fun r => projU π r k) ⬝ᵥ (NormedSpace.exp ((-(ε₀ / 4)) •
            ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s) *ᵥ
            (fun r => projU π r k)) := by
        intro k
        simp only [W', Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
        have hsym := congrFun (congrFun (projU_isSymm π).eq k) r
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym]; ring
      have hnn_k : ∀ k : Fin n, 0 ≤ W' k k := fun k => by
        rw [hdiag k]
        simpa [star_trivial] using ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hE_pd.posSemidef).2
          (fun r => projU π r k)
      exact Finset.sum_pos' (fun k _ => by simp only [Matrix.diag_apply]; exact hnn_k k)
        ⟨j, Finset.mem_univ j, by simp only [Matrix.diag_apply]; rwa [hdiag j]⟩
    have hQ'_psd : Q'.PosSemidef := hW'_psd.smul (inv_nonneg.mpr (le_of_lt hW'_tr_pos))
    have hQ'_tr : Q'.trace = 1 := by
      simp only [Q', Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt hW'_tr_pos)]
    have hdiff := regLossMatrix_diff_trace_le G π hσ (le_of_lt hε₀) hκ_pos hπ_pos hπ_lb
      (hxs'_nn t) (hds'_nn t) (hxs'_le t) (hds'_le t) (hxs'_err t) (hds'_err t) hQ'_psd hQ'_tr
    rw [Matrix.sub_mul, Matrix.trace_sub] at hdiff
    have hpt := hpay t
    dsimp only at hpt
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlhs : 1 / 2 + (5 / 8 : ℝ) * ε₀ ≤
      (1 / (T : ℝ)) * ∑ t : Fin T, (M' t * (((projU π * NormedSpace.exp ((-(ε₀ / 4)) •
        ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s) * projU π).trace)⁻¹ •
        (projU π * NormedSpace.exp ((-(ε₀ / 4)) •
        ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s) * projU π))).trace := by
    have hsum : (T : ℝ) * (1 / 2 + (5 / 8 : ℝ) * ε₀) ≤
        ∑ t : Fin T, (M' t * (((projU π * NormedSpace.exp ((-(ε₀ / 4)) •
          ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s) * projU π).trace)⁻¹ •
          (projU π * NormedSpace.exp ((-(ε₀ / 4)) •
          ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < t.val), M' s) * projU π))).trace := by
      calc (T : ℝ) * (1 / 2 + (5 / 8 : ℝ) * ε₀)
          = ∑ _t : Fin T, (1 / 2 + (5 / 8 : ℝ) * ε₀) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun t _ => hpay' t
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hsimp : (1 / (T : ℝ)) * ((T : ℝ) * (1 / 2 + (5 / 8 : ℝ) * ε₀)) =
        1 / 2 + (5 / 8 : ℝ) * ε₀ := by field_simp [ne_of_gt hT_pos]
    linarith
  have hrhs_star : (1 / (T : ℝ)) * ∑ t : Fin T, (M' t * QStar).trace ≤ 1 / 2 + ε₀ / 4 := by
    have hsum : ∑ t : Fin T, (M' t * QStar).trace ≤ (T : ℝ) * (1 / 2 + ε₀ / 4) := by
      calc ∑ t : Fin T, (M' t * QStar).trace
          ≤ ∑ _t : Fin T, (1 / 2 + ε₀ / 4) := Finset.sum_le_sum fun t _ => (hfeas_t t).2
        _ = (T : ℝ) * (1 / 2 + ε₀ / 4) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have hsimp : (1 / (T : ℝ)) * ((T : ℝ) * (1 / 2 + ε₀ / 4)) = 1 / 2 + ε₀ / 4 := by
      field_simp [ne_of_gt hT_pos]
    linarith
  have hlog_term : Real.log (n : ℝ) / ((ε₀ / 4) * (T : ℝ)) ≤ ε₀ / 8 := by
    have hηT : 0 < (ε₀ / 4) * (T : ℝ) := mul_pos (by linarith) hT_pos
    rw [div_le_iff₀ hηT]
    have hmul := mul_le_mul_of_nonneg_left hT_ge (by positivity : (0 : ℝ) ≤ ε₀ ^ 2 / 32)
    have hsimp : (ε₀ ^ 2 / 32) * (32 * Real.log (n : ℝ) / ε₀ ^ 2) = Real.log (n : ℝ) := by
      field_simp [ne_of_gt hε₀]
    have hr : (ε₀ ^ 2 / 32) * (T : ℝ) = (ε₀ / 8) * ((ε₀ / 4) * (T : ℝ)) := by ring
    linarith
  linarith

/-! ## 3. Unconditional Re-Centering & `Nat.sqrt` Normalization (`Y → QOLQuery`) -/

/-- Exact integer column positive weighted mean `∑_v piNum[v] * yPos[v * k + j]`. -/
def skMeanPos (n k : ℕ) (piL : List ℕ) (yPairs : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (List.range n).foldl (fun acc v => acc + piL.getD v 0 * (yPairs.getD (v * k + j) (0, 0)).1) 0

/-- Exact integer column negative weighted mean `∑_v piNum[v] * yNeg[v * k + j]`. -/
def skMeanNeg (n k : ℕ) (piL : List ℕ) (yPairs : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (List.range n).foldl (fun acc v => acc + piL.getD v 0 * (yPairs.getD (v * k + j) (0, 0)).2) 0

/-- Re-centered integer positive numerator `D_π * yPos + meanNeg[j]`. -/
def skRecenterPos (Dπ k : ℕ) (mNeg : List ℕ) (yPairs : List (ℕ × ℕ)) (idx : ℕ) : ℕ :=
  Dπ * (yPairs.getD idx (0, 0)).1 + mNeg.getD (idx % k) 0

/-- Re-centered integer negative numerator `D_π * yNeg + meanPos[j]`. -/
def skRecenterNeg (Dπ k : ℕ) (mPos : List ℕ) (yPairs : List (ℕ × ℕ)) (idx : ℕ) : ℕ :=
  Dπ * (yPairs.getD idx (0, 0)).2 + mPos.getD (idx % k) 0

/-- Exact integer squared π-norm numerator `∑_{v, j} piNum[v] * |cPos - cNeg|²`. -/
def skNormSqInt (n k Dπ : ℕ) (piL mPos mNeg : List ℕ) (yPairs : List (ℕ × ℕ)) : ℕ :=
  (List.range (n * k)).foldl (fun acc idx =>
    let v := idx / k
    let cp := skRecenterPos Dπ k mNeg yPairs idx
    let cn := skRecenterNeg Dπ k mPos yPairs idx
    let df := natAbsDiff cp cn
    acc + piL.getD v 0 * (df * df)) 0

private theorem foldl_add_range (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  suffices h : ∀ (m init : ℕ),
      (List.range m).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range m, f i by
    simpa using h n 0
  intro m
  induction m with
  | zero => intro init; simp
  | succ m ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]
    omega

theorem skMeanPos_eq_fin_sum (d : DirectedSpectralData) (k : ℕ) (yPairs : List (ℕ × ℕ)) (j : ℕ) :
    skMeanPos d.n k (List.ofFn d.piNum) yPairs j =
      ∑ v : Fin d.n, d.piNum v * (yPairs.getD (v.val * k + j) (0, 0)).1 := by
  unfold skMeanPos
  rw [foldl_add_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]

theorem skMeanNeg_eq_fin_sum (d : DirectedSpectralData) (k : ℕ) (yPairs : List (ℕ × ℕ)) (j : ℕ) :
    skMeanNeg d.n k (List.ofFn d.piNum) yPairs j =
      ∑ v : Fin d.n, d.piNum v * (yPairs.getD (v.val * k + j) (0, 0)).2 := by
  unfold skMeanNeg
  rw [foldl_add_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]

/-- Pure `QOLQuery` built from `(d, σNum, σDen, k, yPairs)` by unconditional integer re-centering
and `Nat.sqrt` normalization over `D_f = Nat.sqrt ((64 ε₀Den)² · D_π · S_int)`. -/
def recenterNormQolQuery (d : DirectedSpectralData) (σNum σDen k : ℕ)
    (yPairs : List (ℕ × ℕ)) : QOLQuery :=
  let piL := List.ofFn d.piNum
  let εD := solveEps0Den d.U d.eps
  let mPos := (List.range k).map (skMeanPos d.n k piL yPairs)
  let mNeg := (List.range k).map (skMeanNeg d.n k piL yPairs)
  let sInt := skNormSqInt d.n k d.piTotal piL mPos mNeg yPairs
  let mult := 64 * εD * d.piTotal
  let Df := Nat.sqrt ((64 * εD) * (64 * εD) * d.piTotal * sInt)
  { n := d.n
    m := d.m
    k := k
    U_c := d.U
    D_π := d.piTotal
    σNum := σNum
    σDen := σDen
    ε₀Num := 1
    ε₀Den := εD
    κNum := solveEffKappaNum d
    κDen := solveEffKappaDen d
    D_f := Df
    tail := d.tail
    head := d.head
    piNum := d.piNum
    cVNum := d.cVNum
    cENum := d.cENum
    fPos := fun v j => mult * skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val)
    fNeg := fun v j => mult * skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val) }

theorem skNormSqInt_eq_fin_sum (d : DirectedSpectralData) {k : ℕ} (hk : 1 ≤ k)
    (yPairs : List (ℕ × ℕ)) :
    let piL := List.ofFn d.piNum
    let mPos := (List.range k).map (skMeanPos d.n k piL yPairs)
    let mNeg := (List.range k).map (skMeanNeg d.n k piL yPairs)
    skNormSqInt d.n k d.piTotal piL mPos mNeg yPairs =
      ∑ v : Fin d.n, d.piNum v * ∑ j : Fin k,
        (natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val))
          (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val))) ^ 2 := by
  intro piL mPos mNeg
  unfold skNormSqInt
  rw [foldl_add_range, ← Fin.sum_univ_eq_sum_range]
  have heq : (∑ idx : Fin (d.n * k),
      piL.getD (idx.val / k) 0 *
        (natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs idx.val)
          (skRecenterNeg d.piTotal k mPos yPairs idx.val) *
         natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs idx.val)
          (skRecenterNeg d.piTotal k mPos yPairs idx.val))) =
      ∑ p : Fin d.n × Fin k,
        d.piNum p.1 *
          (natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (p.1.val * k + p.2.val))
            (skRecenterNeg d.piTotal k mPos yPairs (p.1.val * k + p.2.val))) ^ 2 := by
    refine Finset.sum_bij
      (fun idx _ => (⟨idx.val / k, Nat.div_lt_of_lt_mul (by rw [mul_comm k d.n]; exact idx.isLt)⟩,
        ⟨idx.val % k, Nat.mod_lt _ hk⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => by
        simp only [Prod.mk.injEq, Fin.ext_iff] at hab
        apply Fin.ext
        have ha := (Nat.div_add_mod a.val k).symm
        have hb := (Nat.div_add_mod b.val k).symm
        rw [hab.1, hab.2] at ha
        omega)
      (fun p _ => by
        have hlt : p.1.val * k + p.2.val < d.n * k := by
          have h1 := Nat.mul_le_mul_right k p.1.isLt
          rw [Nat.succ_mul] at h1; omega
        refine ⟨⟨p.1.val * k + p.2.val, hlt⟩, Finset.mem_univ _, ?_⟩
        ext
        · dsimp only
          rw [Nat.mul_comm p.1.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_comm p.1.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt])
      (fun idx _ => by
        have hdiv : idx.val / k < d.n :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm k d.n]; exact idx.isLt)
        have hre : (idx.val / k) * k + idx.val % k = idx.val := by
          rw [mul_comm]; exact Nat.div_add_mod idx.val k
        rw [hre, sq]
        congr 1
        dsimp only [piL]
        rw [List.getD_eq_getElem _ _ (by simp [hdiv]), List.getElem_ofFn])
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => by
    dsimp only; exact (Finset.mul_sum _ _ _).symm

/-- Exact squared π-norm of `recenterNormQolQuery` equals `arg / Df² ∈ [1, 1 + 3/(64 ε₀Den)]`! -/
theorem recenterNormQolQuery_normSq {d : DirectedSpectralData} (h : d.Valid)
    {σNum σDen k : ℕ} (hk : 1 ≤ k) (yPairs : List (ℕ × ℕ))
    (hsPos : 0 < skNormSqInt d.n k d.piTotal (List.ofFn d.piNum)
      ((List.range k).map (skMeanPos d.n k (List.ofFn d.piNum) yPairs))
      ((List.range k).map (skMeanNeg d.n k (List.ofFn d.piNum) yPairs)) yPairs) :
    let I := recenterNormQolQuery d σNum σDen k yPairs
    let π := d.toMeasure h
    1 ≤ normSq π I.fHat ∧ normSq π I.fHat ≤ 1 + (3 / 64 : ℝ) * I.ε₀Real ∧
    64 * I.ε₀Den ≤ I.D_f := by
  intro I π
  set εD := solveEps0Den d.U d.eps
  set piL := List.ofFn d.piNum
  set mPos := (List.range k).map (skMeanPos d.n k piL yPairs)
  set mNeg := (List.range k).map (skMeanNeg d.n k piL yPairs)
  set sInt := skNormSqInt d.n k d.piTotal piL mPos mNeg yPairs
  set arg := (64 * εD) * (64 * εD) * d.piTotal * sInt
  have hεD_pos : 1 ≤ εD := solveEps0Den_pos h
  have hDπ_pos : 1 ≤ d.piTotal := h.piTotal_pos
  have harg_ge : (64 * εD) * (64 * εD) ≤ arg := by
    have h1 : 1 ≤ d.piTotal * sInt := Nat.mul_pos hDπ_pos hsPos
    calc (64 * εD) * (64 * εD)
        = (64 * εD) * (64 * εD) * 1 := by ring
      _ ≤ (64 * εD) * (64 * εD) * (d.piTotal * sInt) := Nat.mul_le_mul_left _ h1
      _ = arg := by dsimp only [arg]; ring
  have hDf_ge : 64 * εD ≤ I.D_f := by
    change 64 * εD ≤ Nat.sqrt arg
    exact Nat.le_sqrt.mpr harg_ge
  have hDf_pos : 0 < I.D_f := by omega
  have hDf_r : (0 : ℝ) < (I.D_f : ℝ) := Nat.cast_pos.mpr hDf_pos
  have hDπ_r : (0 : ℝ) < (d.piTotal : ℝ) := Nat.cast_pos.mpr hDπ_pos
  have hnorm_eq : normSq π I.fHat = (arg : ℝ) / ((I.D_f : ℝ) ^ 2) := by
    unfold normSq vecNormSq
    have hstep : ∀ v : Fin d.n,
        ∑ j : Fin k, (I.fHat v j) ^ 2 =
          ((64 * εD * d.piTotal : ℕ) : ℝ) ^ 2 / (I.D_f : ℝ) ^ 2 *
            ∑ j : Fin k, ((natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val))
              (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val)) : ℕ) : ℝ) ^ 2 := by
      intro v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold QOLQuery.fHat QOLQuery.fNum
      dsimp only [I, recenterNormQolQuery]
      rw [div_pow]
      have hint : (((64 * εD * d.piTotal *
            skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val) : ℕ) : ℤ) -
          ((64 * εD * d.piTotal *
            skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val) : ℕ) : ℤ)) =
          ((64 * εD * d.piTotal : ℕ) : ℤ) *
            ((skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val) : ℤ) -
             (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val) : ℤ)) := by
        push_cast; ring
      rw [hint]
      have hsq_abs : ((skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val) : ℝ) -
          (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val) : ℝ)) ^ 2 =
          ((natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val))
            (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val)) : ℕ) : ℝ) ^ 2 := by
        unfold natAbsDiff
        split_ifs with hle
        · rw [Nat.cast_sub hle]; ring
        · rw [Nat.cast_sub (le_of_not_ge hle)]
      push_cast
      rw [mul_pow, hsq_abs]
      ring
    calc ∑ v : Fin d.n, π v * ∑ j : Fin k, (I.fHat v j) ^ 2
        = ∑ v : Fin d.n, ((d.piNum v : ℝ) / (d.piTotal : ℝ)) *
            (((64 * εD * d.piTotal : ℕ) : ℝ) ^ 2 / (I.D_f : ℝ) ^ 2 *
              ∑ j : Fin k, ((natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val))
                (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val)) : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun v _ => by rw [hstep v]; rfl
      _ = ((64 * εD * d.piTotal : ℕ) : ℝ) ^ 2 / ((d.piTotal : ℝ) * (I.D_f : ℝ) ^ 2) *
            ∑ v : Fin d.n, (d.piNum v : ℝ) *
              ∑ j : Fin k, ((natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j.val))
                (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j.val)) : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = ((64 * εD * d.piTotal : ℕ) : ℝ) ^ 2 /
            ((d.piTotal : ℝ) * (I.D_f : ℝ) ^ 2) * (sInt : ℝ) := by
          congr 1
          have hs := skNormSqInt_eq_fin_sum d hk yPairs
          dsimp only at hs
          exact_mod_cast hs.symm
      _ = (arg : ℝ) / (I.D_f : ℝ) ^ 2 := by
          dsimp only [arg]
          push_cast
          field_simp [ne_of_gt hDπ_r, ne_of_gt hDf_r]
  rw [hnorm_eq]
  have hlo_nat : I.D_f * I.D_f ≤ arg := Nat.sqrt_le arg
  have hhi_nat : arg < (I.D_f + 1) * (I.D_f + 1) := Nat.lt_succ_sqrt arg
  have hlo : 1 ≤ (arg : ℝ) / (I.D_f : ℝ) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hDf_r)]
    have : ((I.D_f * I.D_f : ℕ) : ℝ) ≤ (arg : ℝ) := by exact_mod_cast hlo_nat
    simpa [sq] using this
  have hhi : (arg : ℝ) / (I.D_f : ℝ) ^ 2 ≤ 1 + (3 / 64 : ℝ) * I.ε₀Real := by
    have harg_r : (arg : ℝ) ≤ ((I.D_f : ℝ) + 1) ^ 2 := by
      have : (arg : ℝ) ≤ (((I.D_f + 1) * (I.D_f + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hhi_nat
      simpa [sq, Nat.cast_add, Nat.cast_one] using this
    have hDf_ge_r : (64 : ℝ) * (εD : ℝ) ≤ (I.D_f : ℝ) := by exact_mod_cast hDf_ge
    have hDf_ge1 : (1 : ℝ) ≤ (I.D_f : ℝ) := by exact_mod_cast hDf_pos
    have hεD_r : (0 : ℝ) < (εD : ℝ) := Nat.cast_pos.mpr hεD_pos
    have he0_eq : I.ε₀Real = 1 / (εD : ℝ) := by
      unfold QOLQuery.ε₀Real; simp [I, recenterNormQolQuery, εD]
    rw [he0_eq, div_le_iff₀ (sq_pos_of_pos hDf_r)]
    have hstep1 : ((I.D_f : ℝ) + 1) ^ 2 ≤ (I.D_f : ℝ) ^ 2 + 3 * (I.D_f : ℝ) := by nlinarith
    have hstep2 : 3 * (I.D_f : ℝ) ≤ (3 / 64 : ℝ) * (1 / (εD : ℝ)) * (I.D_f : ℝ) ^ 2 := by
      have hmul : 3 * (64 * (εD : ℝ)) * (I.D_f : ℝ) ≤ 3 * (I.D_f : ℝ) * (I.D_f : ℝ) := by
        nlinarith
      have hrew : (3 / 64 : ℝ) * (1 / (εD : ℝ)) * (I.D_f : ℝ) ^ 2 =
          (3 * (I.D_f : ℝ) * (I.D_f : ℝ)) / (64 * (εD : ℝ)) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]
      linarith
    linarith
  exact ⟨hlo, hhi, hDf_ge⟩

/-- **Unconditional `QOLQuery.Valid`** for `recenterNormQolQuery` (holds on EVERY tape!). -/
theorem recenterNormQolQuery_valid {d : DirectedSpectralData} (h : d.Valid)
    {σNum σDen k : ℕ} (hσN : 1 ≤ σNum) (hσD : 1 ≤ σDen) (hk : 1 ≤ k)
    (yPairs : List (ℕ × ℕ))
    (hsPos : 0 < skNormSqInt d.n k d.piTotal (List.ofFn d.piNum)
      ((List.range k).map (skMeanPos d.n k (List.ofFn d.piNum) yPairs))
      ((List.range k).map (skMeanNeg d.n k (List.ofFn d.piNum) yPairs)) yPairs) :
    (recenterNormQolQuery d σNum σDen k yPairs).Valid := by
  have hnorm := recenterNormQolQuery_normSq (σNum := σNum) (σDen := σDen) h hk yPairs hsPos
  have hκ := solveEffKappa_bounds h
  have hε32 := solveEps0Den_ge32 h
  have he0_pos : 0 < (recenterNormQolQuery d σNum σDen k yPairs).ε₀Real := by
    unfold QOLQuery.ε₀Real; dsimp only [recenterNormQolQuery]
    exact div_pos (by norm_num) (Nat.cast_pos.mpr (solveEps0Den_pos h))
  refine
    { n_ge2 := h.n_ge_two
      k_pos := hk
      U_c_pos := h.U_pos
      D_π_pos := h.piTotal_pos
      σNum_pos := hσN
      σDen_pos := hσD
      ε₀Num_pos := le_rfl
      ε₀_le := by dsimp [recenterNormQolQuery]; omega
      κDen_pos := hκ.1
      κ_ge1 := hκ.2.1
      D_f_pos := by have := hnorm.2.2; dsimp [recenterNormQolQuery] at this ⊢; omega
      piNum_pos := h.pi_pos
      piNum_sum := rfl
      arc_finite := h.arc_finite
      fHat_centred_int := ?_
      fHat_norm_lo := by
        have h1 := hnorm.1
        change 1 - _ ≤ normSq (d.toMeasure h) _
        linarith
      fHat_norm_hi := by
        have h2 := hnorm.2.1
        change normSq (d.toMeasure h) _ ≤ 1 + _
        linarith }
  intro j
  set j0 : ℕ := j.val
  have hjlt : j0 < k := j.isLt
  set piL := List.ofFn d.piNum
  set mPos := (List.range k).map (skMeanPos d.n k piL yPairs)
  set mNeg := (List.range k).map (skMeanNeg d.n k piL yPairs)
  have hmP_j : mPos.getD j0 0 =
      ∑ v : Fin d.n, d.piNum v * (yPairs.getD (v.val * k + j0) (0, 0)).1 := by
    dsimp only [mPos]
    rw [List.getD_eq_getElem _ _ (by simp [hjlt]), List.getElem_map, List.getElem_range]
    exact skMeanPos_eq_fin_sum d k yPairs j0
  have hmN_j : mNeg.getD j0 0 =
      ∑ v : Fin d.n, d.piNum v * (yPairs.getD (v.val * k + j0) (0, 0)).2 := by
    dsimp only [mNeg]
    rw [List.getD_eq_getElem _ _ (by simp [hjlt]), List.getElem_map, List.getElem_range]
    exact skMeanNeg_eq_fin_sum d k yPairs j0
  have hmod : ∀ v : Fin d.n, (v.val * k + j0) % k = j0 := fun v => by
    rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
  unfold QOLQuery.fNum
  dsimp only [recenterNormQolQuery, skRecenterPos, skRecenterNeg]
  have hrew : ∀ v : Fin d.n,
      (d.piNum v : ℤ) *
        (((64 * solveEps0Den d.U d.eps * d.piTotal *
            (d.piTotal * (yPairs.getD (v.val * k + j0) (0, 0)).1 +
              mNeg.getD ((v.val * k + j0) % k) 0) : ℕ) : ℤ) -
         ((64 * solveEps0Den d.U d.eps * d.piTotal *
            (d.piTotal * (yPairs.getD (v.val * k + j0) (0, 0)).2 +
              mPos.getD ((v.val * k + j0) % k) 0) : ℕ) : ℤ)) =
      ((64 * solveEps0Den d.U d.eps * d.piTotal : ℕ) : ℤ) *
        ((d.piTotal : ℤ) * ((d.piNum v : ℤ) * (yPairs.getD (v.val * k + j0) (0, 0)).1 -
            (d.piNum v : ℤ) * (yPairs.getD (v.val * k + j0) (0, 0)).2) +
          (d.piNum v : ℤ) * ((mNeg.getD j0 0 : ℤ) - (mPos.getD j0 0 : ℤ))) := by
    intro v; rw [hmod v]; push_cast; ring
  change ∑ v : Fin d.n, (d.piNum v : ℤ) *
      (((64 * solveEps0Den d.U d.eps * d.piTotal *
          (d.piTotal * (yPairs.getD (v.val * k + j0) (0, 0)).1 +
            mNeg.getD ((v.val * k + j0) % k) 0) : ℕ) : ℤ) -
       ((64 * solveEps0Den d.U d.eps * d.piTotal *
          (d.piTotal * (yPairs.getD (v.val * k + j0) (0, 0)).2 +
            mPos.getD ((v.val * k + j0) % k) 0) : ℕ) : ℤ)) = 0
  simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib]
  have hsumP : ∑ v : Fin d.n, (d.piNum v : ℤ) * ((yPairs.getD (v.val * k + j0) (0, 0)).1 : ℤ) =
      (mPos.getD j0 0 : ℤ) := by exact_mod_cast hmP_j.symm
  have hsumN : ∑ v : Fin d.n, (d.piNum v : ℤ) * ((yPairs.getD (v.val * k + j0) (0, 0)).2 : ℤ) =
      (mNeg.getD j0 0 : ℤ) := by exact_mod_cast hmN_j.symm
  have hsumPi : ∑ v : Fin d.n, (d.piNum v : ℤ) = (d.piTotal : ℤ) := by
    unfold DirectedSpectralData.piTotal; push_cast; rfl
  rw [hsumP, hsumN, hsumPi]
  ring

/-- When `y : Output` satisfies `SketchInput.accepts S y` (on a good tape!), then:
1. `0 < skNormSqInt ...` automatically!
2. `I_qol.fHat` is an exact positive scalar multiple `√(normSq π I_qol.fHat)` of `Y / ‖Y‖_Π`!
3. Outcome 1 of `I_qol.Accepts` transfers directly to `(regLossMatrix * Q_t).trace ≥ 1/2 + (21/32) ε₀_run`! -/
theorem recenterNormQolQuery_of_sketchAccepts {d : DirectedSpectralData} (h : d.Valid)
    {σNum σDen t D_hist : ℕ} (hσN : 1 ≤ σNum) (hσD : 1 ≤ σDen) (hDh : 1 ≤ D_hist)
    {xHist dHist : List ℕ}
    (S : SketchInstance) (hS : S.Valid)
    (hS_n : S.n = d.n) (hS_m : S.m = d.m)
    (hS_Dπ : S.D_π = d.piTotal) (hS_σN : S.σNum = σNum) (hS_σD : S.σDen = σDen)
    (hS_εN : S.ε₀Num = 1) (hS_εD : S.ε₀Den = solveEps0Den d.U d.eps)
    (hS_κN : S.κNum = solveEffKappaNum d) (hS_κD : S.κDen = solveEffKappaDen d)
    (hS_Dζ : S.D_ζ = solveDZeta d.U d.eps)
    (hS_tl : ∀ e : Fin d.m, (S.tail (e.cast hS_m.symm)).val = (d.tail e).val)
    (hS_hd : ∀ e : Fin d.m, (S.head (e.cast hS_m.symm)).val = (d.head e).val)
    (hS_pi : ∀ v : Fin d.n, S.piNum (v.cast hS_n.symm) = d.piNum v)
    {y : Output} (hy : SketchInput.accepts ⟨S, hS⟩ y) :
    let k := (y.2.2.1.getD 0 (0, 0)).1
    let piL := List.ofFn d.piNum
    let mPos := (List.range k).map (skMeanPos d.n k piL y.2.2.2)
    let mNeg := (List.range k).map (skMeanNeg d.n k piL y.2.2.2)
    let sInt := skNormSqInt d.n k d.piTotal piL mPos mNeg y.2.2.2
    0 < k ∧ 0 < sInt ∧
    ∀ (hsPos : 0 < sInt) (out : QOLOut),
      let I := recenterNormQolQuery d σNum σDen k y.2.2.2
      let hI := recenterNormQolQuery_valid h hσN hσD hy.2.1 y.2.2.2 hsPos
      I.Accepts hI out →
      (out.1.2.1 = 1 →
        let x : Fin d.m → ℝ := fun e => (out.2.1.getD e.val 0 : ℝ) / out.1.2.2
        let dv : Fin d.n → ℝ := fun v => (out.2.2.1.getD v.val 0 : ℝ) / out.1.2.2
        let C := mmwuExpMatU S.digraph (S.probMeasure hS) S.σReal S.ε₀Real S.κReal S.ηReal S.xReal S.dReal
        let Bstar := NormedSpace.exp C * projU (S.probMeasure hS)
        let Q := (frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ)
        IsInDomainD d.toDigraph (d.toCapacities h) x dv ∧
        1 / 2 + (21 / 32 : ℝ) * solveEps0Real d.U d.eps ≤
          (regLossMatrix S.digraph (S.probMeasure hS) S.σReal S.ε₀Real S.κReal
            (fun e => x (e.cast hS_m)) (fun v => dv (v.cast hS_n)) * Q).trace) := by
  rcases S with ⟨Sn, Sm, St, SDπ, SσN, SσD, SεN, SεD, SκN, SκD, SηN, SηD, SDx, SDd, SDζ, Stl, Shd, Spi, Sx, Sd⟩
  dsimp only at hS_n hS_m hS_Dπ hS_σN hS_σD hS_εN hS_εD hS_κN hS_κD hS_Dζ hS_tl hS_hd hS_pi
  rcases hS_n, hS_m, hS_Dπ, hS_σN, hS_σD, hS_εN, hS_εD, hS_κN, hS_κD, hS_Dζ with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htl_eq : Stl = d.tail := funext fun e => Fin.ext (hS_tl e)
  have hhd_eq : Shd = d.head := funext fun e => Fin.ext (hS_hd e)
  have hpi_eq : Spi = d.piNum := funext fun v => hS_pi v
  subst htl_eq hhd_eq hpi_eq
  let S : SketchInstance := ⟨d.n, d.m, St, d.piTotal, SσN, SσD, 1, solveEps0Den d.U d.eps,
    solveEffKappaNum d, solveEffKappaDen d, SηN, SηD, SDx, SDd, solveDZeta d.U d.eps,
    d.tail, d.head, d.piNum, Sx, Sd⟩
  have hS' : S.Valid := hS
  obtain ⟨hDY_pos, hk_pos, _, hY_cen, hY_norm_pos, hY_sketch⟩ := hy
  set k := (y.2.2.1.getD 0 (0, 0)).1
  set piL := List.ofFn d.piNum
  set mPos := (List.range k).map (skMeanPos d.n k piL y.2.2.2)
  set mNeg := (List.range k).map (skMeanNeg d.n k piL y.2.2.2)
  set sInt := skNormSqInt d.n k d.piTotal piL mPos mNeg y.2.2.2
  set π := d.toMeasure h
  have hπ_eq : S.probMeasure hS' = π := by
    unfold SketchInstance.probMeasure π DirectedSpectralData.toMeasure
    congr 1
  let Y : Matrix (Fin d.n) (Fin k) ℝ := fun v j =>
    readNumber y.2.1 (y.2.2.2.getD (v.val * k + j.val) (0, 0))
  -- Because `piProj π * Y = Y`, for every `j`, `mPos[j] = mNeg[j]`.
  have hmean_eq : ∀ j : Fin k, mPos.getD j.val 0 = mNeg.getD j.val 0 := by
    intro j
    have hrow : (piProj π * Y) ⟨0, by have := h.n_ge_two; omega⟩ j = Y ⟨0, by have := h.n_ge_two; omega⟩ j := by
      rw [← hπ_eq]; exact congrFun (congrFun hY_cen _) j
    have hmul : (piProj π * Y) ⟨0, by have := h.n_ge_two; omega⟩ j =
        Y ⟨0, by have := h.n_ge_two; omega⟩ j - ∑ u : Fin d.n, π u * Y u j := by
      have := piProj_mulVec π (fun u => Y u j) ⟨0, by have := h.n_ge_two; omega⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    have hzero : ∑ u : Fin d.n, π u * Y u j = 0 := by linarith
    have hDπ_ne : (d.piTotal : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h.piTotal_pos
    have hDY_ne : (y.2.1 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hDY_pos
    have hsub : (∑ u : Fin d.n, (d.piNum u : ℝ) * (y.2.2.2.getD (u.val * k + j.val) (0, 0)).1) -
        (∑ u : Fin d.n, (d.piNum u : ℝ) * (y.2.2.2.getD (u.val * k + j.val) (0, 0)).2) = 0 := by
      have h1' : ((∑ u : Fin d.n, (d.piNum u : ℝ) * (y.2.2.2.getD (u.val * k + j.val) (0, 0)).1) -
          (∑ u : Fin d.n, (d.piNum u : ℝ) * (y.2.2.2.getD (u.val * k + j.val) (0, 0)).2)) /
          ((d.piTotal : ℝ) * (y.2.1 : ℝ)) = 0 := by
        rw [← hzero]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold Y readNumber
        change _ = (d.piNum u : ℝ) / (d.piTotal : ℝ) *
            ((((y.2.2.2.getD (u.val * k + j.val) (0, 0)).1 : ℝ) -
              ((y.2.2.2.getD (u.val * k + j.val) (0, 0)).2 : ℝ)) / (y.2.1 : ℝ))
        ring
      exact (div_eq_zero_iff.mp h1').resolve_right (mul_ne_zero hDπ_ne hDY_ne)
    have hmP : mPos.getD j.val 0 = ∑ u : Fin d.n, d.piNum u * (y.2.2.2.getD (u.val * k + j.val) (0, 0)).1 := by
      dsimp only [mPos]
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      exact skMeanPos_eq_fin_sum d k y.2.2.2 j.val
    have hmN : mNeg.getD j.val 0 = ∑ u : Fin d.n, d.piNum u * (y.2.2.2.getD (u.val * k + j.val) (0, 0)).2 := by
      dsimp only [mNeg]
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map, List.getElem_range]
      exact skMeanNeg_eq_fin_sum d k y.2.2.2 j.val
    have heq_r : (mPos.getD j.val 0 : ℝ) = (mNeg.getD j.val 0 : ℝ) := by
      rw [hmP, hmN]; push_cast; linarith
    exact_mod_cast heq_r
  -- Express `cPos - cNeg = D_π * (yPos - yNeg)`.
  have hdiff_eq : ∀ (v : Fin d.n) (j : Fin k),
      ((skRecenterPos d.piTotal k mNeg y.2.2.2 (v.val * k + j.val) : ℝ) -
       (skRecenterNeg d.piTotal k mPos y.2.2.2 (v.val * k + j.val) : ℝ)) =
      (d.piTotal : ℝ) * (y.2.1 : ℝ) * Y v j := by
    intro v j
    have hmod : (v.val * k + j.val) % k = j.val := by
      rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    unfold skRecenterPos skRecenterNeg Y readNumber
    rw [hmod, hmean_eq j]
    have hDY_ne : (y.2.1 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hDY_pos
    push_cast
    field_simp [hDY_ne]
    ring
  -- Show `sInt > 0` from `0 < piFrobSq π Y`.
  have hsPos : 0 < sInt := by
    have hnorm_r : (sInt : ℝ) = (d.piTotal : ℝ) ^ 3 * (y.2.1 : ℝ) ^ 2 * piFrobSq π Y := by
      have hs := skNormSqInt_eq_fin_sum d hk_pos y.2.2.2
      dsimp only at hs
      have hcast : (sInt : ℝ) = ∑ v : Fin d.n, (d.piNum v : ℝ) * ∑ j : Fin k,
          ((natAbsDiff (skRecenterPos d.piTotal k mNeg y.2.2.2 (v.val * k + j.val))
            (skRecenterNeg d.piTotal k mPos y.2.2.2 (v.val * k + j.val)) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hs
      rw [hcast, piFrobSq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hDπ_ne : (d.piTotal : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h.piTotal_pos
      change (d.piNum v : ℝ) * _ = (d.piTotal : ℝ) ^ 3 * (y.2.1 : ℝ) ^ 2 *
          ((d.piNum v : ℝ) / (d.piTotal : ℝ) * ∑ j : Fin k, (Y v j) ^ 2)
      rw [show (d.piTotal : ℝ) ^ 3 * (y.2.1 : ℝ) ^ 2 *
            ((d.piNum v : ℝ) / (d.piTotal : ℝ) * ∑ j : Fin k, (Y v j) ^ 2) =
          (d.piNum v : ℝ) * (((d.piTotal : ℝ) * (y.2.1 : ℝ)) ^ 2 * ∑ j : Fin k, (Y v j) ^ 2) by
        field_simp [hDπ_ne]]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have habs : ((natAbsDiff (skRecenterPos d.piTotal k mNeg y.2.2.2 (v.val * k + j.val))
          (skRecenterNeg d.piTotal k mPos y.2.2.2 (v.val * k + j.val)) : ℕ) : ℝ) ^ 2 =
          ((skRecenterPos d.piTotal k mNeg y.2.2.2 (v.val * k + j.val) : ℝ) -
           (skRecenterNeg d.piTotal k mPos y.2.2.2 (v.val * k + j.val) : ℝ)) ^ 2 := by
        unfold natAbsDiff
        split_ifs with hle
        · rw [Nat.cast_sub hle]; ring
        · rw [Nat.cast_sub (le_of_not_ge hle)]
      rw [habs, hdiff_eq v j, mul_pow]
    have hpos_r : (0 : ℝ) < (sInt : ℝ) := by
      rw [hnorm_r]
      have h1 : (0 : ℝ) < (d.piTotal : ℝ) := Nat.cast_pos.mpr h.piTotal_pos
      have h2 : (0 : ℝ) < (y.2.1 : ℝ) := Nat.cast_pos.mpr hDY_pos
      rw [hπ_eq] at hY_norm_pos
      positivity
    exact_mod_cast hpos_r
  refine ⟨hk_pos, hsPos, fun hsPos' out hAcc hOut1 => ?_⟩
  set I := recenterNormQolQuery d SσN SσD k y.2.2.2
  have hI := recenterNormQolQuery_valid h hσN hσD hk_pos y.2.2.2 hsPos'
  have h1 := hAcc.2.2.2.1 hOut1
  obtain ⟨_, _, hdom, hpay_qol⟩ := h1
  set x : Fin d.m → ℝ := fun e => (out.2.1.getD e.val 0 : ℝ) / out.1.2.2
  set dv : Fin d.n → ℝ := fun v => (out.2.2.1.getD v.val 0 : ℝ) / out.1.2.2
  refine ⟨hdom, ?_⟩
  -- Relate `I.fHat` to `fHat_exact = Y / piFrobNorm π Y`!
  set fHat_ex : Fin d.n → Fin k → ℝ := fun v j => Y v j / piFrobNorm π Y
  have hnorm_I := recenterNormQolQuery_normSq (σNum := SσN) (σDen := SσD) h hk_pos y.2.2.2 hsPos'
  have hDf_pos : (0 : ℝ) < (I.D_f : ℝ) := Nat.cast_pos.mpr (by
    have hge := hnorm_I.2.2; have h32 := solveEps0Den_ge32 h
    change 64 * solveEps0Den d.U d.eps ≤ I.D_f at hge; omega)
  have hY_frob_pos : 0 < piFrobNorm π Y := by
    unfold piFrobNorm frobNorm; rw [hπ_eq] at hY_norm_pos; exact Real.sqrt_pos.mpr hY_norm_pos
  set c_sc := ((64 * solveEps0Den d.U d.eps * d.piTotal : ℕ) : ℝ) *
      (d.piTotal : ℝ) * (y.2.1 : ℝ) / (I.D_f : ℝ) * piFrobNorm π Y
  have hfHat_scale : ∀ v j, I.fHat v j = c_sc * fHat_ex v j := by
    intro v j
    unfold QOLQuery.fHat QOLQuery.fNum fHat_ex
    dsimp only [I, recenterNormQolQuery, c_sc]
    have hmul_int : ((((64 * solveEps0Den d.U d.eps * d.piTotal *
        skRecenterPos d.piTotal k mNeg y.2.2.2 (v.val * k + j.val) : ℕ) : ℤ) -
      ((64 * solveEps0Den d.U d.eps * d.piTotal *
        skRecenterNeg d.piTotal k mPos y.2.2.2 (v.val * k + j.val) : ℕ) : ℤ) : ℤ) : ℝ) =
      ((64 * solveEps0Den d.U d.eps * d.piTotal : ℕ) : ℝ) *
        ((skRecenterPos d.piTotal k mNeg y.2.2.2 (v.val * k + j.val) : ℝ) -
         (skRecenterNeg d.piTotal k mPos y.2.2.2 (v.val * k + j.val) : ℝ)) := by
      push_cast; ring
    rw [hmul_int, hdiff_eq v j]
    field_simp [ne_of_gt hDf_pos, ne_of_gt hY_frob_pos]
  have hgram_sc : gramMatrix I.fHat = (c_sc ^ 2) • gramMatrix fHat_ex := by
    ext u v; simp only [gramMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hfHat_scale,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnorm_ex : normSq π fHat_ex = 1 := by
    unfold normSq vecNormSq fHat_ex
    have h1 : ∑ v : Fin d.n, π v * ∑ j : Fin k, (Y v j / piFrobNorm π Y) ^ 2 =
        piFrobSq π Y / (piFrobNorm π Y) ^ 2 := by
      rw [piFrobSq_eq_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun j _ => div_pow _ _ 2
    rw [h1, piFrobNorm, frobNorm_sq]
    exact div_self (ne_of_gt (by rwa [hπ_eq] at hY_norm_pos))
  have hc_sq : c_sc ^ 2 = normSq π I.fHat := by
    have h1 : normSq π I.fHat = c_sc ^ 2 * normSq π fHat_ex := by
      change ∑ v : Fin d.n, π v * ∑ j : Fin k, (I.fHat v j) ^ 2 =
        c_sc ^ 2 * ∑ v : Fin d.n, π v * ∑ j : Fin k, (fHat_ex v j) ^ 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hfHat_scale, mul_pow, ← Finset.mul_sum]; ring
    rw [h1, hnorm_ex, mul_one]
  -- Extract `tr_ex > 1/2 + (11/16) ε₀` from `c_sc^2 * tr_ex > 1/2 + (3/4) ε₀`.
  have hpi_IS : I.probMeasure hI = S.probMeasure hS' := by
    unfold QOLQuery.probMeasure SketchInstance.probMeasure; congr 1
  change 1 / 2 + (3 / 4 : ℝ) * S.ε₀Real <
    (((compressedLoss S.digraph (I.probMeasure hI) S.σReal S.ε₀Real S.κReal x dv :
        Matrix (Fin d.n) (Fin d.n) ℝ)) *
      (gramMatrix (n := d.n) (k := k) I.fHat : Matrix (Fin d.n) (Fin d.n) ℝ)).trace at hpay_qol
  have hgram_sc' : (gramMatrix (n := d.n) (k := k) I.fHat : Matrix (Fin d.n) (Fin d.n) ℝ) =
      (c_sc ^ 2) • gramMatrix fHat_ex :=
    hgram_sc
  rw [hpi_IS, hgram_sc', Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hc_sq] at hpay_qol
  have hε0_eq : S.ε₀Real = solveEps0Real d.U d.eps := by
    unfold SketchInstance.ε₀Real solveEps0Real; simp [S]
  have hε0_pos : 0 < solveEps0Real d.U d.eps := solveEps0Real_pos h
  have hε0_le : solveEps0Real d.U d.eps ≤ 1 / 32 := solveEps0Real_le_1_32 h
  set α := normSq π I.fHat
  have hα_lo : 1 ≤ α := hnorm_I.1
  have hIε0 : I.ε₀Real = solveEps0Real d.U d.eps := by
    unfold QOLQuery.ε₀Real solveEps0Real; simp [I, recenterNormQolQuery]
  have hα_hi : α ≤ 1 + (3 / 64 : ℝ) * solveEps0Real d.U d.eps := by
    have h1 := hnorm_I.2.1; rwa [hIε0] at h1
  set tr_ex := (compressedLoss S.digraph (S.probMeasure hS') S.σReal S.ε₀Real S.κReal x dv *
    gramMatrix fHat_ex).trace
  have htr_ex_gt : 1 / 2 + (11 / 16 : ℝ) * solveEps0Real d.U d.eps < tr_ex := by
    have hprod_lt : (1 / 2 + (11 / 16 : ℝ) * solveEps0Real d.U d.eps) * α <
        1 / 2 + (3 / 4 : ℝ) * solveEps0Real d.U d.eps := by
      have h1 : (1 / 2 + (11 / 16 : ℝ) * solveEps0Real d.U d.eps) * α ≤
          (1 / 2 + (11 / 16 : ℝ) * solveEps0Real d.U d.eps) *
            (1 + (3 / 64 : ℝ) * solveEps0Real d.U d.eps) :=
        mul_le_mul_of_nonneg_left hα_hi (by linarith)
      nlinarith only [h1, hε0_pos, hε0_le]
    have hlt' : (1 / 2 + (11 / 16 : ℝ) * solveEps0Real d.U d.eps) * α < α * tr_ex := by
      rw [hε0_eq] at hpay_qol; linarith
    nlinarith only [hlt', hα_lo]
  have hsk := hY_sketch hdom.circ.nonneg hdom.d_nonneg
  have h4ζ : 4 * S.ζReal = solveEps0Real d.U d.eps / 32 := by
    unfold SketchInstance.ζReal solveEps0Real
    dsimp only [S]
    unfold solveDZeta
    push_cast; ring
  have hsk_ab := abs_le.mp hsk
  change -(4 * S.ζReal) ≤ _ ∧ _ ≤ 4 * S.ζReal at hsk_ab
  rw [h4ζ] at hsk_ab
  have hfHat_eq_sk : (fun v j => Y v j / piFrobNorm (S.probMeasure hS') Y) = fHat_ex := by
    rw [hπ_eq]
  rw [hfHat_eq_sk] at hsk_ab
  have hcast_x : (fun e : Fin d.m => x (Fin.cast rfl e)) = x := rfl
  have hcast_d : (fun v : Fin d.n => dv (Fin.cast rfl v)) = dv := rfl
  change 1 / 2 + (21 / 32 : ℝ) * solveEps0Real d.U d.eps ≤
    (regLossMatrix S.digraph (S.probMeasure hS') S.σReal S.ε₀Real S.κReal x dv * _).trace
  linarith only [htr_ex_gt, hsk_ab.2]

/-! ## 4. Exact `SketchInstance` Stream Emitter & Uniform Polynomial Bounds -/

/-- Build `SketchInstance` for MMWU round `t` from flat history arrays `(xHist, dHist)`. -/
def mkMMWUSketchInstance (d : DirectedSpectralData) (σNum σDen t D_hist : ℕ)
    (xHist dHist : List ℕ) : SketchInstance where
  n := d.n
  m := d.m
  t := t
  D_π := d.piTotal
  σNum := σNum
  σDen := σDen
  ε₀Num := 1
  ε₀Den := solveEps0Den d.U d.eps
  κNum := solveEffKappaNum d
  κDen := solveEffKappaDen d
  ηNum := 1
  ηDen := solveEtaDen d.U d.eps
  D_x := D_hist
  D_d := D_hist
  D_ζ := solveDZeta d.U d.eps
  tail := d.tail
  head := d.head
  piNum := d.piNum
  xNum := fun s e => xHist.getD (s.val * d.m + e.val) 0
  dNum := fun s v => dHist.getD (s.val * d.n + v.val) 0

theorem mkMMWUSketchInstance_valid {d : DirectedSpectralData} (h : d.Valid)
    {σNum σDen t D_hist : ℕ} (hσN : 1 ≤ σNum) (hσD : 1 ≤ σDen) (hDh : 1 ≤ D_hist)
    (xHist dHist : List ℕ) :
    (mkMMWUSketchInstance d σNum σDen t D_hist xHist dHist).Valid := by
  have hκ := solveEffKappa_bounds h
  have hε := solveEps0Den_ge32 h
  exact
    { n_ge2 := h.n_ge_two
      D_π_pos := h.piTotal_pos
      σNum_pos := hσN
      σDen_pos := hσD
      ε₀Den_pos := by dsimp [mkMMWUSketchInstance]; omega
      κNum_pos := by dsimp [mkMMWUSketchInstance]; omega
      κDen_pos := hκ.1
      ηNum_pos := le_rfl
      ηDen_pos := by dsimp [mkMMWUSketchInstance, solveEtaDen]; omega
      D_x_pos := hDh
      D_d_pos := hDh
      D_ζ_ge4 := by dsimp [mkMMWUSketchInstance, solveDZeta]; omega
      piNum_pos := h.pi_pos
      piNum_sum := rfl }

/-- Flat emitter producing `Code.encode (Value := ℕ) S.sections` in 5 linear segments. -/
def emitSketchHeader (n m t Dπ σN σD εD κN κD Dhist Dζ : ℕ) : List ℕ :=
  [5, 1, 15, n, m, t, Dπ, σN, σD, 1, εD, κN, κD, 1, 4 * εD, Dhist, Dhist, Dζ]

def emitSketchSegPi (n : ℕ) (piL : List ℕ) : List ℕ :=
  n :: (List.range (2 * n)).map fun i => if i % 2 = 0 then 1 else piL.getD (i / 2) 0

def emitSketchSegEd (m : ℕ) (tl hd : List ℕ) : List ℕ :=
  m :: (List.range (3 * m)).map fun i =>
    if i % 3 = 0 then 2 else if i % 3 = 1 then tl.getD (i / 3) 0 else hd.getD (i / 3) 0

def emitSketchSegX (t m : ℕ) (xH : List ℕ) : List ℕ :=
  (t * m) :: (List.range (2 * (t * m))).map fun i =>
    if i % 2 = 0 then 1 else xH.getD (i / 2) 0

def emitSketchSegD (t n : ℕ) (dH : List ℕ) : List ℕ :=
  (t * n) :: (List.range (2 * (t * n))).map fun i =>
    if i % 2 = 0 then 1 else dH.getD (i / 2) 0

def emitSketchStream (n m t Dπ σN σD εD κN κD Dhist Dζ : ℕ)
    (piL tl hd xH dH : List ℕ) : List ℕ :=
  emitSketchHeader n m t Dπ σN σD εD κN κD Dhist Dζ ++
    emitSketchSegPi n piL ++ emitSketchSegEd m tl hd ++
    emitSketchSegX t m xH ++ emitSketchSegD t n dH

private theorem flatMap_singleton_eq_range (k : ℕ) (f : Fin k → ℕ) (L : List ℕ)
    (hL : ∀ i : Fin k, L.getD i.val 0 = f i) :
    ((List.ofFn fun i : Fin k => [f i]).flatMap fun r => r.length :: r) =
      (List.range (2 * k)).map fun i => if i % 2 = 0 then 1 else L.getD (i / 2) 0 := by
  have hlen : ((List.ofFn fun i : Fin k => [f i]).flatMap
      fun r => r.length :: r).length = 2 * k := by
    have := flatMap_ofFn_uniform_length (w := 1) (fun i : Fin k => [f i]) (fun _ => rfl)
    omega
  apply List.ext_getElem
  · simp [hlen]
  · intro idx h1 h2
    have hilt : idx < 2 * k := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    have hdiv : idx / 2 < k := by omega
    let q : Fin k := ⟨idx / 2, hdiv⟩
    by_cases he : idx % 2 = 0
    · rw [if_pos he]
      have hidx : idx = q.val * 2 := by dsimp [q]; omega
      -- Prove row-length word `1` at `q.val * 2`.
      have aux : ∀ (n : ℕ) (g : Fin n → ℕ) (j : Fin n),
          ((List.ofFn fun i : Fin n => [g i]).flatMap
            fun r => r.length :: r)[j.val * 2]? = some 1 := by
        intro n
        induction n with
        | zero => intro _ j; exact Fin.elim0 j
        | succ n ih =>
          intro g j
          rw [List.ofFn_succ, List.flatMap_cons]
          refine Fin.cases (by simp) (fun j' => ?_) j
          simp only [Fin.val_succ, List.length_cons, List.length_nil]
          have hsub : (j'.val + 1) * 2 = 2 + j'.val * 2 := by ring
          rw [hsub, List.getElem?_append_right (by simp),
            show ([1, g 0] : List ℕ).length = 2 by rfl, Nat.add_sub_cancel_left]
          exact ih (fun i => g i.succ) j'
      have hget := aux k f q
      rw [← hidx, List.getElem?_eq_getElem h1] at hget
      exact Option.some.inj hget
    · rw [if_neg he]
      have hidx : idx = q.val * 2 + 1 + 0 := by dsimp [q]; omega
      have hget := flatMap_ofFn_uniform_getD (w := 1)
        (fun i : Fin k => [f i]) (fun _ => rfl) q 0 (by decide)
      rw [← hidx, List.getD_eq_getElem _ 0 h1] at hget
      rw [hget]; exact (hL q).symm

private theorem flatMap_pair_eq_range (k : ℕ) (f1 f2 : Fin k → ℕ) (L1 L2 : List ℕ)
    (h1 : ∀ i : Fin k, L1.getD i.val 0 = f1 i) (h2 : ∀ i : Fin k, L2.getD i.val 0 = f2 i) :
    ((List.ofFn fun i : Fin k => [f1 i, f2 i]).flatMap fun r => r.length :: r) =
      (List.range (3 * k)).map fun i =>
        if i % 3 = 0 then 2 else if i % 3 = 1 then L1.getD (i / 3) 0 else L2.getD (i / 3) 0 := by
  have hlen : ((List.ofFn fun i : Fin k => [f1 i, f2 i]).flatMap
      fun r => r.length :: r).length = 3 * k := by
    have := flatMap_ofFn_uniform_length (w := 2) (fun i : Fin k => [f1 i, f2 i]) (fun _ => rfl)
    omega
  apply List.ext_getElem
  · simp [hlen]
  · intro idx ha hb
    have hilt : idx < 3 * k := by simpa using hb
    simp only [List.getElem_map, List.getElem_range]
    have hdiv : idx / 3 < k := by omega
    let q : Fin k := ⟨idx / 3, hdiv⟩
    by_cases h0 : idx % 3 = 0
    · rw [if_pos h0]
      have hidx : idx = q.val * 3 := by dsimp [q]; omega
      have aux : ∀ (n : ℕ) (g1 g2 : Fin n → ℕ) (j : Fin n),
          ((List.ofFn fun i : Fin n => [g1 i, g2 i]).flatMap
            fun r => r.length :: r)[j.val * 3]? = some 2 := by
        intro n
        induction n with
        | zero => intro _ _ j; exact Fin.elim0 j
        | succ n ih =>
          intro g1 g2 j
          rw [List.ofFn_succ, List.flatMap_cons]
          refine Fin.cases (by simp) (fun j' => ?_) j
          simp only [Fin.val_succ, List.length_cons, List.length_nil]
          have hsub : (j'.val + 1) * 3 = 3 + j'.val * 3 := by ring
          rw [hsub, List.getElem?_append_right (by simp),
            show ([2, g1 0, g2 0] : List ℕ).length = 3 by rfl, Nat.add_sub_cancel_left]
          exact ih (fun i => g1 i.succ) (fun i => g2 i.succ) j'
      have hget := aux k f1 f2 q
      rw [← hidx, List.getElem?_eq_getElem ha] at hget
      exact Option.some.inj hget
    · rw [if_neg h0]
      by_cases h1m : idx % 3 = 1
      · rw [if_pos h1m]
        have hidx : idx = q.val * 3 + 1 + 0 := by dsimp [q]; omega
        have hget := flatMap_ofFn_uniform_getD (w := 2) (fun i : Fin k => [f1 i, f2 i])
          (fun _ => rfl) q 0 (by decide)
        rw [← hidx, List.getD_eq_getElem _ 0 ha] at hget
        rw [hget]; exact (h1 q).symm
      · rw [if_neg h1m]
        have hidx : idx = q.val * 3 + 1 + 1 := by dsimp [q]; omega
        have hget := flatMap_ofFn_uniform_getD (w := 2) (fun i : Fin k => [f1 i, f2 i])
          (fun _ => rfl) q 1 (by decide)
        rw [← hidx, List.getD_eq_getElem _ 0 ha] at hget
        rw [hget]; exact (h2 q).symm

/-- Bit-exact equality between `emitSketchStream` and `Code.encode S.sections`. -/
theorem emitSketchStream_eq (d : DirectedSpectralData) (σNum σDen t D_hist : ℕ)
    (xHist dHist : List ℕ) :
    let S := mkMMWUSketchInstance d σNum σDen t D_hist xHist dHist
    emitSketchStream d.n d.m t d.piTotal σNum σDen (solveEps0Den d.U d.eps)
      (solveEffKappaNum d) (solveEffKappaDen d) D_hist (solveDZeta d.U d.eps)
      (List.ofFn d.piNum) (List.ofFn fun e => (d.tail e).val) (List.ofFn fun e => (d.head e).val)
      xHist dHist =
      Formalgo.Code.encode (Value := ℕ) S.sections := by
  intro S
  rw [code_encode_sections]
  unfold emitSketchStream emitSketchHeader emitSketchSegPi emitSketchSegEd
    emitSketchSegX emitSketchSegD SketchInstance.sections encodeSec
  dsimp only [S, mkMMWUSketchInstance, solveEtaDen]
  simp only [List.length_cons, List.length_nil, List.length_ofFn,
    List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.append_assoc]
  have h1 : ((List.ofFn fun v : Fin d.n => [d.piNum v]).flatMap fun r => r.length :: r) =
      (List.range (2 * d.n)).map fun i => if i % 2 = 0 then 1 else (List.ofFn d.piNum).getD (i / 2) 0 :=
    flatMap_singleton_eq_range d.n d.piNum (List.ofFn d.piNum) fun v => by
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn]
  have h2 : ((List.ofFn fun e : Fin d.m => [(d.tail e).val, (d.head e).val]).flatMap fun r => r.length :: r) =
      (List.range (3 * d.m)).map fun i =>
        if i % 3 = 0 then 2 else if i % 3 = 1 then (List.ofFn fun e => (d.tail e).val).getD (i / 3) 0
        else (List.ofFn fun e => (d.head e).val).getD (i / 3) 0 :=
    flatMap_pair_eq_range d.m (fun e => (d.tail e).val) (fun e => (d.head e).val) _ _
      (fun e => by rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn])
      (fun e => by rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn])
  have h3 : ((List.ofFn fun idx : Fin (t * d.m) =>
        if hm : d.m = 0 then [0]
        else [xHist.getD ((idx.val / d.m) * d.m + idx.val % d.m) 0]).flatMap fun r => r.length :: r) =
      (List.range (2 * (t * d.m))).map fun i => if i % 2 = 0 then 1 else xHist.getD (i / 2) 0 := by
    have hfun : (fun idx : Fin (t * d.m) =>
        if hm : d.m = 0 then [0]
        else [xHist.getD ((idx.val / d.m) * d.m + idx.val % d.m) 0]) =
        fun idx : Fin (t * d.m) => [xHist.getD idx.val 0] := by
      funext idx
      have hm : d.m ≠ 0 := by intro h0; have := idx.isLt; simp [h0] at this
      rw [dif_neg hm, mul_comm (idx.val / d.m) d.m, Nat.div_add_mod]
    rw [hfun]
    exact flatMap_singleton_eq_range (t * d.m) (fun idx => xHist.getD idx.val 0) xHist fun _ => rfl
  have h4 : ((List.ofFn fun idx : Fin (t * d.n) =>
        if hn : d.n = 0 then [0]
        else [dHist.getD ((idx.val / d.n) * d.n + idx.val % d.n) 0]).flatMap fun r => r.length :: r) =
      (List.range (2 * (t * d.n))).map fun i => if i % 2 = 0 then 1 else dHist.getD (i / 2) 0 := by
    have hfun : (fun idx : Fin (t * d.n) =>
        if hn : d.n = 0 then [0]
        else [dHist.getD ((idx.val / d.n) * d.n + idx.val % d.n) 0]) =
        fun idx : Fin (t * d.n) => [dHist.getD idx.val 0] := by
      funext idx
      have hn : d.n ≠ 0 := by intro h0; have := idx.isLt; simp [h0] at this
      rw [dif_neg hn, mul_comm (idx.val / d.n) d.n, Nat.div_add_mod]
    rw [hfun]
    exact flatMap_singleton_eq_range (t * d.n) (fun idx => dHist.getD idx.val 0) dHist fun _ => rfl
  erw [h1, h2, h3, h4]

private theorem two_pow_clog_le_two_mul {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  cases h : Nat.clog 2 x with
  | zero => simp; omega
  | succ k =>
    have hlt : k < Nat.clog 2 x := by omega
    have hpow : 2 ^ k < x := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    rw [pow_succ]; omega

/-- Uniform `SketchInstance.R` polynomial bound when history entries are clamped by
`xCap = D_hist * (n + m) * U` and `dCap = D_hist`. -/
theorem mmwuSketchR_le_poly {d : DirectedSpectralData} (h : d.Valid)
    {j t : ℕ} (hj : j ≤ sigmaGridJMax d) (ht : t ≤ mmwuRoundCount d.n d.U d.eps)
    {xHist dHist : List ℕ}
    (hxC : ∀ i, xHist.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) * ((d.n + d.m) * d.U))
    (hdC : ∀ i, dHist.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)) :
    let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
    let S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) t D_h xHist dHist
    d.R ≤ S.R ∧ S.R ≤ (d.R + 2) ^ 26 := by
  intro D_h S
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hR1 : 1 ≤ d.R := by omega
  have hnR : d.n ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hmR : d.m ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hUR : d.U ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hDh_le : D_h ≤ 600000 * d.R ^ 8 := solveDHist_le_poly h
  have hsig := sigmaGrid_poly_bounds h hj
  have hκ := solveEffKappa_bounds h
  have hε := solveEps0Den_le_32R h
  have hpt : d.piTotal ≤ d.R ^ 3 := by
    unfold DirectedSpectralData.piTotal
    calc ∑ v : Fin d.n, d.piNum v ≤ ∑ _v : Fin d.n, d.U ^ 2 :=
          Finset.sum_le_sum fun v _ => h.pi_le v
      _ = d.n * d.U ^ 2 := by simp [Finset.sum_const]
      _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul hnR (Nat.pow_le_pow_left hUR 2)
      _ = d.R ^ 3 := by ring
  have hpowP : 2 ^ (sigmaGridPMax d) ≤ (4 * d.R) ^ 10 := by
    have h1 : 2 ^ (Nat.clog 2 d.R + 1) ≤ 4 * d.R := by
      have hclog : 2 ^ (Nat.clog 2 d.R) ≤ 2 * d.R := two_pow_clog_le_two_mul hR1
      rw [pow_succ]; omega
    unfold sigmaGridPMax
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1 10
  have hσN_le : sigmaGridNum d j ≤ 34 * 4 ^ 10 * d.R ^ 12 := by
    have h1 := hsig.2.2.2.1
    have h2 : (4 * d.R) ^ 10 = 4 ^ 10 * d.R ^ 10 := Nat.mul_pow 4 d.R 10
    calc sigmaGridNum d j ≤ 34 * d.R ^ 2 * 2 ^ sigmaGridPMax d := h1
      _ ≤ 34 * d.R ^ 2 * (4 ^ 10 * d.R ^ 10) := by
          rw [← h2]; exact Nat.mul_le_mul_left _ hpowP
      _ = 34 * 4 ^ 10 * d.R ^ 12 := by ring
  have hT_le : t ≤ 40000 * d.R ^ 3 := by
    have hclog : Nat.clog 2 d.n + 1 ≤ d.R := by
      have : Nat.clog 2 d.n ≤ d.n := by
        have h1 : d.n ≤ 2 ^ d.n := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact Nat.clog_le_of_le_pow h1
      unfold DirectedSpectralData.R; omega
    have hdiv : 32 * d.U / d.eps + 1 ≤ 33 * d.R := by
      have : 32 * d.U / d.eps ≤ 32 * d.U := Nat.div_le_self _ _
      omega
    calc t ≤ 32 * (Nat.clog 2 d.n + 1) * (32 * d.U / d.eps + 1) ^ 2 := ht
      _ ≤ 32 * d.R * (33 * d.R) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 32 hclog) (Nat.pow_le_pow_left hdiv 2)
      _ = 34848 * d.R ^ 3 := by ring
      _ ≤ 40000 * d.R ^ 3 := Nat.mul_le_mul_right _ (by decide)
  have hxMax : S.xMaxNum ≤ 600000 * d.R ^ 10 := by
    unfold SketchInstance.xMaxNum
    refine Finset.sup_le fun s _ => Finset.sup_le fun e _ => ?_
    have h1 := hxC (s.val * d.m + e.val)
    have hnmU : (d.n + d.m) * d.U ≤ d.R ^ 2 := by
      have hnm : d.n + d.m ≤ d.R := by unfold DirectedSpectralData.R; omega
      calc (d.n + d.m) * d.U ≤ d.R * d.R := Nat.mul_le_mul hnm hUR
        _ = d.R ^ 2 := by ring
    calc xHist.getD (s.val * d.m + e.val) 0 ≤ D_h * ((d.n + d.m) * d.U) := h1
      _ ≤ (600000 * d.R ^ 8) * d.R ^ 2 := Nat.mul_le_mul hDh_le hnmU
      _ = 600000 * d.R ^ 10 := by ring
  have hdMax : S.dMaxNum ≤ 600000 * d.R ^ 8 := by
    unfold SketchInstance.dMaxNum
    refine Finset.sup_le fun s _ => Finset.sup_le fun v _ => ?_
    exact (hdC (s.val * d.n + v.val)).trans hDh_le
  constructor
  · -- `d.R ≤ S.R`: notice `S.R ≥ 2 + d.n + d.m + D_h`, and `D_h ≥ 64 * 32 * 1 * 2 = 4096`, wait:
    -- `S.σDen = 4 * d.U * (16 * d.U / d.eps + 1) ≥ 4 * d.U`, and `D_h ≥ 2048 * (4 m + n)`.
    have hDh_ge : 2 * d.n + 2 * d.m + 2 * d.U + 4 ≤ D_h + S.σDen := by
      have hσD_ge : 4 * d.U ≤ sigmaGridDen d := by
        unfold sigmaGridDen
        have hB : 1 ≤ sigmaGridB d := sigmaGridB_pos d
        exact Nat.le_mul_of_pos_right (4 * d.U) hB
      have hDh_ge2 : 64 * 32 * (4 * d.m + d.n) ≤ D_h := by
        unfold D_h solveDHist
        have h1 : 64 * 32 ≤ 64 * solveEps0Den d.U d.eps :=
          Nat.mul_le_mul_left 64 (solveEps0Den_ge32 h)
        have h2 : 64 * 32 * 1 ≤ 64 * solveEps0Den d.U d.eps * d.piTotal :=
          Nat.mul_le_mul h1 h.piTotal_pos
        have h3 : 4 * d.m + d.n ≤ 4 * d.m * sigmaGridDen d + d.n := by
          have : 4 * d.m ≤ 4 * d.m * sigmaGridDen d :=
            Nat.le_mul_of_pos_right _ (sigmaGridDen_pos h)
          omega
        simpa using Nat.mul_le_mul h2 h3
      have hn2 : 2 ≤ d.n := h.n_ge_two
      dsimp only [S, mkMMWUSketchInstance]
      omega
    unfold SketchInstance.R DirectedSpectralData.R
    dsimp only [S, mkMMWUSketchInstance] at hDh_ge ⊢
    omega
  · -- `S.R ≤ (d.R + 2) ^ 26`
    have hpow_le : ∀ k : ℕ, k ≤ 12 → d.R ^ k ≤ d.R ^ 12 := fun k hk =>
      Nat.pow_le_pow_right hR1 hk
    have hR12_pos : 1 ≤ d.R ^ 12 := Nat.one_le_pow 12 d.R hR1
    have hS_bound : S.R ≤ 40000000 * d.R ^ 12 := by
      unfold SketchInstance.R
      dsimp only [S, mkMMWUSketchInstance, solveEtaDen, solveDZeta]
      have h1 : d.n ≤ d.R ^ 12 := hnR.trans (le_self_pow₀ hR1 (by decide))
      have h2 : d.m ≤ d.R ^ 12 := hmR.trans (le_self_pow₀ hR1 (by decide))
      have h3 : t ≤ 40000 * d.R ^ 12 := hT_le.trans (Nat.mul_le_mul_left _ (hpow_le 3 (by decide)))
      have h4 : d.piTotal ≤ d.R ^ 12 := hpt.trans (hpow_le 3 (by decide))
      have h5 : sigmaGridDen d ≤ 68 * d.R ^ 12 :=
        hsig.2.1.trans (Nat.mul_le_mul_left _ (hpow_le 2 (by decide)))
      have h6 : solveEps0Den d.U d.eps ≤ 32 * d.R ^ 12 :=
        hε.trans (Nat.mul_le_mul_left _ (le_self_pow₀ hR1 (by decide)))
      have h7 : solveEffKappaNum d ≤ d.R ^ 12 := hκ.2.2.1.trans (hpow_le 3 (by decide))
      have h8 : solveEffKappaDen d ≤ d.R ^ 12 :=
        hκ.2.2.2.trans (le_self_pow₀ hR1 (by decide))
      have h9 : D_h ≤ 600000 * d.R ^ 12 :=
        hDh_le.trans (Nat.mul_le_mul_left _ (hpow_le 8 (by decide)))
      have h10 : S.xMaxNum ≤ 600000 * d.R ^ 12 :=
        hxMax.trans (Nat.mul_le_mul_left _ (hpow_le 10 (by decide)))
      have h11 : S.dMaxNum ≤ 600000 * d.R ^ 12 :=
        hdMax.trans (Nat.mul_le_mul_left _ (hpow_le 8 (by decide)))
      have h410 : 34 * 4 ^ 10 = 35651584 := by decide
      rw [h410] at hσN_le
      change 2 + d.n + d.m + t + d.piTotal + sigmaGridNum d j + sigmaGridDen d + 1 +
        solveEps0Den d.U d.eps + solveEffKappaNum d + solveEffKappaDen d + 1 +
        4 * solveEps0Den d.U d.eps + D_h + D_h + 128 * solveEps0Den d.U d.eps +
        S.xMaxNum + S.dMaxNum ≤ 40000000 * d.R ^ 12
      omega
    have hcoef : 40000000 ≤ (d.R + 2) ^ 14 := by
      have h6 : 6 ^ 14 ≤ (d.R + 2) ^ 14 := Nat.pow_le_pow_left (by omega) 14
      have h6v : 40000000 ≤ 6 ^ 14 := by decide
      exact h6v.trans h6
    have hR12 : d.R ^ 12 ≤ (d.R + 2) ^ 12 := Nat.pow_le_pow_left (by omega) 12
    calc S.R ≤ 40000000 * d.R ^ 12 := hS_bound
      _ ≤ (d.R + 2) ^ 14 * (d.R + 2) ^ 12 := Nat.mul_le_mul hcoef hR12
      _ = (d.R + 2) ^ 26 := by rw [← pow_add]

theorem mmwuSketchLog_le {d : DirectedSpectralData} (h : d.Valid)
    {j t : ℕ} (hj : j ≤ sigmaGridJMax d) (ht : t ≤ mmwuRoundCount d.n d.U d.eps)
    {xHist dHist : List ℕ}
    (hxC : ∀ i, xHist.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) * ((d.n + d.m) * d.U))
    (hdC : ∀ i, dHist.getD i 0 ≤
      solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)) :
    let D_h := solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps)
    let S := mkMMWUSketchInstance d (sigmaGridNum d j) (sigmaGridDen d) t D_h xHist dHist
    Nat.clog 2 S.R + 1 ≤ 54 * (Nat.clog 2 d.R + 1) := by
  intro D_h S
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hSR := (mmwuSketchR_le_poly h hj ht hxC hdC).2
  have hRp : d.R + 2 ≤ 2 * d.R := by omega
  have hpow : (d.R + 2) ^ 26 ≤ 2 ^ (26 * (Nat.clog 2 d.R + 1)) := by
    have h1 : d.R + 2 ≤ 2 ^ (Nat.clog 2 d.R + 1) := by
      have h2 := Nat.le_pow_clog (by decide : 1 < 2) d.R
      rw [pow_succ]; omega
    calc (d.R + 2) ^ 26 ≤ (2 ^ (Nat.clog 2 d.R + 1)) ^ 26 := Nat.pow_le_pow_left h1 26
      _ = 2 ^ (26 * (Nat.clog 2 d.R + 1)) := by rw [← pow_mul, mul_comm]
  have hcl : Nat.clog 2 S.R ≤ 26 * (Nat.clog 2 d.R + 1) :=
    Nat.clog_le_of_le_pow (hSR.trans hpow)
  omega

/-- Uniform bound on `SketchInput.size` at any round `t ≤ T_mmwu`:
`size S_t ≤ 200000000000000 * (n + m + 1) * (U / eps + 1)^5 * (log R)^2`. -/
theorem mmwuSketchSize_le {d : DirectedSpectralData} (h : d.Valid)
    {σNum σDen t D_hist : ℕ} (hσN : 1 ≤ σNum) (hσD : 1 ≤ σDen) (hDh : 1 ≤ D_hist)
    (ht : t ≤ mmwuRoundCount d.n d.U d.eps) (xHist dHist : List ℕ) :
    let S := mkMMWUSketchInstance d σNum σDen t D_hist xHist dHist
    let hS := mkMMWUSketchInstance_valid h hσN hσD hDh xHist dHist
    let E := d.U / d.eps + 1
    let L := Nat.clog 2 d.R + 1
    PublicInput.size (⟨S, hS⟩ : SketchInput) ≤
      200000000000000 * (d.n + d.m + 1) * E ^ 5 * L ^ 2 := by
  intro S hS E L
  have hL1 : 1 ≤ L := by omega
  have hE1 : 1 ≤ E := Nat.succ_pos _
  have hε_le : solveEps0Den d.U d.eps ≤ 32 * E := solveEps0Den_le h
  have hDζ_le : S.D_ζ ≤ 4096 * E := by
    change 128 * solveEps0Den d.U d.eps ≤ 4096 * E; omega
  have hDζ2 : S.D_ζ ^ 2 ≤ 16777216 * E ^ 2 := by
    calc S.D_ζ ^ 2 ≤ (4096 * E) ^ 2 := Nat.pow_le_pow_left hDζ_le 2
      _ = 16777216 * E ^ 2 := by ring
  have hclog_n : Nat.clog 2 d.n + 1 ≤ L := by
    have hnR : d.n ≤ d.R := by unfold DirectedSpectralData.R; omega
    have := Nat.clog_mono_right 2 hnR
    omega
  have ht_le : t ≤ 34848 * (E ^ 2 * L) := by
    have h1 : 32 * d.U / d.eps + 1 ≤ 33 * E := by
      have := solveEps0Den_le h; unfold solveEps0Den at this; omega
    calc t ≤ 32 * (Nat.clog 2 d.n + 1) * (32 * d.U / d.eps + 1) ^ 2 := ht
      _ ≤ 32 * L * (33 * E) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 32 hclog_n) (Nat.pow_le_pow_left h1 2)
      _ = 34848 * (E ^ 2 * L) := by ring
  have ht1 : t + 1 ≤ 35000 * E ^ 2 * L := by
    have h1 : 1 ≤ E ^ 2 * L := Nat.mul_pos (Nat.pow_pos hE1) hL1
    have h2 : 35000 * E ^ 2 * L = 35000 * (E ^ 2 * L) := by ring
    omega
  have hseg : S.numSegs + 1 ≤ 300 * E * L := by
    change max 1 ((1 * t + 2 * solveEtaDen d.U d.eps - 1) / (2 * solveEtaDen d.U d.eps)) + 1 ≤ _
    unfold solveEtaDen
    have hε32 : 32 ≤ solveEps0Den d.U d.eps := solveEps0Den_ge32 h
    have hε_lb : 16 * E ≤ solveEps0Den d.U d.eps := by
      unfold solveEps0Den E
      have h1 : 32 * (d.U / d.eps) ≤ 32 * d.U / d.eps := by
        have hdm : d.eps * (d.U / d.eps) ≤ d.U := Nat.mul_div_le d.U d.eps
        exact (Nat.le_div_iff_mul_le h.eps_pos).mpr (by nlinarith)
      have h2 : 32 ≤ 32 * d.U / d.eps := solveEps0Den_ge32 h
      omega
    have h8_lb : 128 * E ≤ 8 * solveEps0Den d.U d.eps := by omega
    have hdiv_le : (1 * t + 2 * (4 * solveEps0Den d.U d.eps) - 1) /
        (2 * (4 * solveEps0Den d.U d.eps)) ≤ 280 * (E * L) + 1 := by
      have hnum : 1 * t + 2 * (4 * solveEps0Den d.U d.eps) - 1 ≤
          (280 * (E * L) + 1) * (8 * solveEps0Den d.U d.eps) := by
        have h1 : t ≤ (280 * (E * L)) * (128 * E) := by
          have h2 : (280 * (E * L)) * (128 * E) = 35840 * (E ^ 2 * L) := by ring
          omega
        have h2 : (280 * (E * L)) * (128 * E) ≤ (280 * (E * L)) * (8 * solveEps0Den d.U d.eps) :=
          Nat.mul_le_mul_left _ h8_lb
        have h3 : (280 * (E * L) + 1) * (8 * solveEps0Den d.U d.eps) =
            (280 * (E * L)) * (8 * solveEps0Den d.U d.eps) + 8 * solveEps0Den d.U d.eps := by ring
        omega
      rw [show 2 * (4 * solveEps0Den d.U d.eps) = 8 * solveEps0Den d.U d.eps by ring] at hnum ⊢
      exact Nat.div_le_of_le_mul (by linarith)
    have hEL1 : 1 ≤ E * L := Nat.mul_pos hE1 hL1
    have h300 : 300 * E * L = 300 * (E * L) := by ring
    omega
  change (d.n + d.m + 1) * S.D_ζ ^ 2 * (S.numSegs + 1) * (t + 1) ≤ _
  have h1 : (d.n + d.m + 1) * S.D_ζ ^ 2 * (S.numSegs + 1) * (t + 1) ≤
      (d.n + d.m + 1) * (16777216 * E ^ 2) * (300 * E * L) * (35000 * E ^ 2 * L) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hDζ2) hseg) ht1
  have h2 : (d.n + d.m + 1) * (16777216 * E ^ 2) * (300 * E * L) * (35000 * E ^ 2 * L) =
      176160768000000 * (d.n + d.m + 1) * E ^ 5 * L ^ 2 := by ring
  have h3 : 176160768000000 * (d.n + d.m + 1) * E ^ 5 * L ^ 2 ≤
      200000000000000 * (d.n + d.m + 1) * E ^ 5 * L ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  exact h1.trans (h2.le.trans h3)

private theorem recenterNormQolQuery_fMax_Df_le {d : DirectedSpectralData} (h : d.Valid)
    {σNum σDen k yMax : ℕ} (hk : 1 ≤ k) (yPairs : List (ℕ × ℕ))
    (hyMax : ∀ idx, (yPairs.getD idx (0, 0)).1 ≤ yMax ∧ (yPairs.getD idx (0, 0)).2 ≤ yMax) :
    let I := recenterNormQolQuery d σNum σDen k yPairs
    let M := d.R + k + yMax + 2
    I.cMax ≤ M ^ 2 ∧ I.fMaxNum ≤ 4096 * M ^ 8 ∧ I.D_f ≤ 4096 * M ^ 9 := by
  intro I M
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hUM : d.U ≤ M := by dsimp [M]; unfold DirectedSpectralData.R; omega
  have hkM : k ≤ M := by dsimp [M]; omega
  have hyM : yMax ≤ M := by dsimp [M]; omega
  have hRM : d.R ≤ M := by dsimp [M]; omega
  have hε := solveEps0Den_le_32R h
  have hpt : d.piTotal ≤ d.R ^ 3 := by
    unfold DirectedSpectralData.piTotal
    calc ∑ v : Fin d.n, d.piNum v ≤ ∑ _v : Fin d.n, d.U ^ 2 :=
          Finset.sum_le_sum fun v _ => h.pi_le v
      _ = d.n * d.U ^ 2 := by simp [Finset.sum_const]
      _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul (by unfold DirectedSpectralData.R; omega)
          (Nat.pow_le_pow_left (by unfold DirectedSpectralData.R; omega) 2)
      _ = d.R ^ 3 := by ring
  have hptM : d.piTotal ≤ M ^ 3 := hpt.trans (Nat.pow_le_pow_left hRM 3)
  have hεM : solveEps0Den d.U d.eps ≤ 32 * M := hε.trans (Nat.mul_le_mul_left 32 hRM)
  have hcMax : I.cMax ≤ M ^ 2 := by
    unfold QOLQuery.cMax
    apply max_le
    · exact Finset.sup_le fun v _ => (h.cV_le v).trans (Nat.pow_le_pow_left hUM 2)
    · exact Finset.sup_le fun e _ => (h.cE_le e).trans (Nat.pow_le_pow_left hUM 2)
  set piL := List.ofFn d.piNum
  set mPos := (List.range k).map (skMeanPos d.n k piL yPairs)
  set mNeg := (List.range k).map (skMeanNeg d.n k piL yPairs)
  have hmP_le : ∀ j0, mPos.getD j0 0 ≤ d.piTotal * yMax := by
    intro j0
    by_cases hlt : j0 < k
    · dsimp only [mPos]
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range,
        skMeanPos_eq_fin_sum]
      calc ∑ v : Fin d.n, d.piNum v * (yPairs.getD (v.val * k + j0) (0, 0)).1
          ≤ ∑ v : Fin d.n, d.piNum v * yMax :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hyMax _).1
        _ = d.piTotal * yMax := by rw [← Finset.sum_mul]; rfl
    · rw [List.getD_eq_default _ _ (by simp [mPos]; omega)]; exact Nat.zero_le _
  have hmN_le : ∀ j0, mNeg.getD j0 0 ≤ d.piTotal * yMax := by
    intro j0
    by_cases hlt : j0 < k
    · dsimp only [mNeg]
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range,
        skMeanNeg_eq_fin_sum]
      calc ∑ v : Fin d.n, d.piNum v * (yPairs.getD (v.val * k + j0) (0, 0)).2
          ≤ ∑ v : Fin d.n, d.piNum v * yMax :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hyMax _).2
        _ = d.piTotal * yMax := by rw [← Finset.sum_mul]; rfl
    · rw [List.getD_eq_default _ _ (by simp [mNeg]; omega)]; exact Nat.zero_le _
  have hrec_le : ∀ idx, skRecenterPos d.piTotal k mNeg yPairs idx ≤ 2 * d.piTotal * yMax ∧
      skRecenterNeg d.piTotal k mPos yPairs idx ≤ 2 * d.piTotal * yMax := by
    intro idx
    unfold skRecenterPos skRecenterNeg
    have h1 := Nat.mul_le_mul_left d.piTotal (hyMax idx).1
    have h2 := Nat.mul_le_mul_left d.piTotal (hyMax idx).2
    have h3 := hmN_le (idx % k)
    have h4 := hmP_le (idx % k)
    have h2py : 2 * d.piTotal * yMax = d.piTotal * yMax + d.piTotal * yMax := by ring
    omega
  have hdiff_le : ∀ idx, natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs idx)
      (skRecenterNeg d.piTotal k mPos yPairs idx) ≤ 2 * d.piTotal * yMax := by
    intro idx; unfold natAbsDiff; have := hrec_le idx; split_ifs <;> omega
  have hfMax : I.fMaxNum ≤ 4096 * M ^ 8 := by
    unfold QOLQuery.fMaxNum
    refine Finset.sup_le fun v _ => Finset.sup_le fun j0 _ => ?_
    rw [← natAbsDiff_eq_int_natAbs]
    dsimp only [I, recenterNormQolQuery]
    have h1 : natAbsDiff (64 * solveEps0Den d.U d.eps * d.piTotal *
          skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j0.val))
        (64 * solveEps0Den d.U d.eps * d.piTotal *
          skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j0.val)) ≤
        (64 * solveEps0Den d.U d.eps * d.piTotal) * (2 * d.piTotal * yMax) := by
      have hr := hrec_le (v.val * k + j0.val)
      have ha := Nat.mul_le_mul_left (64 * solveEps0Den d.U d.eps * d.piTotal) hr.1
      have hb := Nat.mul_le_mul_left (64 * solveEps0Den d.U d.eps * d.piTotal) hr.2
      unfold natAbsDiff; split_ifs <;> omega
    calc _ ≤ (64 * (32 * M) * M ^ 3) * (2 * M ^ 3 * M) :=
          h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hεM) hptM)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hptM) hyM))
      _ = 4096 * M ^ 8 := by ring
  have hDf_le : I.D_f ≤ 4096 * M ^ 9 := by
    have hs_le : skNormSqInt d.n k d.piTotal piL mPos mNeg yPairs ≤ 4 * M ^ 12 := by
      rw [skNormSqInt_eq_fin_sum d hk yPairs]
      have hdM : ∀ idx, (natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs idx)
          (skRecenterNeg d.piTotal k mPos yPairs idx)) ^ 2 ≤ 4 * M ^ 8 := fun idx => by
        have h1 : natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs idx)
            (skRecenterNeg d.piTotal k mPos yPairs idx) ≤ 2 * M ^ 4 := by
          calc _ ≤ 2 * d.piTotal * yMax := hdiff_le idx
            _ ≤ 2 * M ^ 3 * M := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hptM) hyM
            _ = 2 * M ^ 4 := by ring
        calc _ ≤ (2 * M ^ 4) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 4 * M ^ 8 := by ring
      calc ∑ v : Fin d.n, d.piNum v * ∑ j0 : Fin k,
            (natAbsDiff (skRecenterPos d.piTotal k mNeg yPairs (v.val * k + j0.val))
              (skRecenterNeg d.piTotal k mPos yPairs (v.val * k + j0.val))) ^ 2
          ≤ ∑ v : Fin d.n, d.piNum v * ∑ _j0 : Fin k, (4 * M ^ 8) :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j0 _ => hdM _)
        _ = d.piTotal * (k * (4 * M ^ 8)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              ← Finset.sum_mul]; rfl
        _ ≤ M ^ 3 * (M * (4 * M ^ 8)) := Nat.mul_le_mul hptM (Nat.mul_le_mul_right _ hkM)
        _ = 4 * M ^ 12 := by ring
    change Nat.sqrt ((64 * solveEps0Den d.U d.eps) * (64 * solveEps0Den d.U d.eps) * d.piTotal *
      skNormSqInt d.n k d.piTotal piL mPos mNeg yPairs) ≤ 4096 * M ^ 9
    have hmul_M : ∀ x : ℕ, 1 ≤ x →
        (64 * (32 * x)) * (64 * (32 * x)) * x ^ 3 * (4 * x ^ 12) ≤
          (4096 * x ^ 9) * (4096 * x ^ 9) := by
      intro x hx
      have h1 : (64 * (32 * x)) * (64 * (32 * x)) * x ^ 3 * (4 * x ^ 12) = 16777216 * x ^ 17 := by ring
      have h2 : (4096 * x ^ 9) * (4096 * x ^ 9) = 16777216 * x ^ 18 := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by decide))
    set arg := (64 * solveEps0Den d.U d.eps) * (64 * solveEps0Den d.U d.eps) * d.piTotal *
      skNormSqInt d.n k d.piTotal piL mPos mNeg yPairs
    have harg : arg ≤ (4096 * M ^ 9) * (4096 * M ^ 9) := by
      calc arg ≤ (64 * (32 * M)) * (64 * (32 * M)) * M ^ 3 * (4 * M ^ 12) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hεM)
              (Nat.mul_le_mul_left 64 hεM)) hptM) hs_le
        _ ≤ (4096 * M ^ 9) * (4096 * M ^ 9) := hmul_M M hM1
    change Nat.sqrt arg ≤ 4096 * M ^ 9
    by_contra hgt; push Not at hgt
    have hsq := Nat.sqrt_le arg
    have hge : 4096 * M ^ 9 + 1 ≤ Nat.sqrt arg := by omega
    have hmul := Nat.mul_le_mul hge hge
    have hlt_sq : ∀ x : ℕ, x * x < (x + 1) * (x + 1) := fun x => by
      have : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
      omega
    have hlt9 := hlt_sq (4096 * M ^ 9)
    omega
  exact ⟨hcMax, hfMax, hDf_le⟩

/-- Polynomial bound on `(recenterNormQolQuery d σNum σDen k yPairs).R` from bounds on `k` and
`yPairs`. -/
theorem recenterNormQolQuery_R_le {d : DirectedSpectralData} (h : d.Valid)
    {j k yMax : ℕ} (hj : j ≤ sigmaGridJMax d) (hk : 1 ≤ k)
    (yPairs : List (ℕ × ℕ))
    (hyMax : ∀ idx, (yPairs.getD idx (0, 0)).1 ≤ yMax ∧ (yPairs.getD idx (0, 0)).2 ≤ yMax) :
    let I := recenterNormQolQuery d (sigmaGridNum d j) (sigmaGridDen d) k yPairs
    d.R ≤ I.R ∧
    I.R ≤ 100000000 * (d.R + k + yMax + 2) ^ 14 := by
  intro I
  have hR4 : 4 ≤ d.R := by unfold DirectedSpectralData.R; omega
  have hR1 : 1 ≤ d.R := by omega
  set M := d.R + k + yMax + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hnM : d.n ≤ M := by dsimp [M]; unfold DirectedSpectralData.R; omega
  have hmM : d.m ≤ M := by dsimp [M]; unfold DirectedSpectralData.R; omega
  have hUM : d.U ≤ M := by dsimp [M]; unfold DirectedSpectralData.R; omega
  have hkM : k ≤ M := by dsimp [M]; omega
  have hRM : d.R ≤ M := by dsimp [M]; omega
  have hsig := sigmaGrid_poly_bounds h hj
  have hκ := solveEffKappa_bounds h
  have hε := solveEps0Den_le_32R h
  have hpt : d.piTotal ≤ d.R ^ 3 := by
    unfold DirectedSpectralData.piTotal
    calc ∑ v : Fin d.n, d.piNum v ≤ ∑ _v : Fin d.n, d.U ^ 2 :=
          Finset.sum_le_sum fun v _ => h.pi_le v
      _ = d.n * d.U ^ 2 := by simp [Finset.sum_const]
      _ ≤ d.R * d.R ^ 2 := Nat.mul_le_mul (by unfold DirectedSpectralData.R; omega)
          (Nat.pow_le_pow_left (by unfold DirectedSpectralData.R; omega) 2)
      _ = d.R ^ 3 := by ring
  have hσN_le : sigmaGridNum d j ≤ 35651584 * M ^ 12 := by
    have hpowP : 2 ^ (sigmaGridPMax d) ≤ (4 * d.R) ^ 10 := by
      have h1 : 2 ^ (Nat.clog 2 d.R + 1) ≤ 4 * d.R := by
        have hclog : 2 ^ (Nat.clog 2 d.R) ≤ 2 * d.R := two_pow_clog_le_two_mul hR1
        rw [pow_succ]; omega
      unfold sigmaGridPMax; rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1 10
    have h2 : (4 * d.R) ^ 10 = 4 ^ 10 * d.R ^ 10 := Nat.mul_pow 4 d.R 10
    have h3 : 34 * 4 ^ 10 = 35651584 := by decide
    calc sigmaGridNum d j ≤ 34 * d.R ^ 2 * 2 ^ sigmaGridPMax d := hsig.2.2.2.1
      _ ≤ 34 * d.R ^ 2 * (4 ^ 10 * d.R ^ 10) := by
          rw [← h2]; exact Nat.mul_le_mul_left _ hpowP
      _ = 35651584 * d.R ^ 12 := by rw [← h3]; ring
      _ ≤ 35651584 * M ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRM 12)
  obtain ⟨hcMax, hfMax, hDf_le⟩ :=
    recenterNormQolQuery_fMax_Df_le (σNum := sigmaGridNum d j) (σDen := sigmaGridDen d) h hk yPairs hyMax
  set aDf := I.D_f
  set bCm := I.cMax
  set cFm := I.fMaxNum
  have hIR_eq : I.R = 2 * max (2 + d.n + d.m + k + d.U + d.piTotal + sigmaGridNum d j +
      sigmaGridDen d + 1 + solveEps0Den d.U d.eps + solveEffKappaNum d + solveEffKappaDen d +
      aDf + bCm + cFm) 3 := rfl
  constructor
  · rw [hIR_eq]; unfold DirectedSpectralData.R; omega
  · set P14 := M ^ 14
    have hM14 : ∀ r ≤ 14, M ^ r ≤ P14 := fun r hr => Nat.pow_le_pow_right hM1 hr
    have hM14_pos : 1 ≤ P14 := Nat.one_le_pow 14 M hM1
    have hM_le_P14 : M ≤ P14 := by simpa only [pow_one] using hM14 1 (by decide)
    have h1 : d.n ≤ P14 := hnM.trans hM_le_P14
    have h2 : d.m ≤ P14 := hmM.trans hM_le_P14
    have h3 : k ≤ P14 := hkM.trans hM_le_P14
    have h4 : d.U ≤ P14 := hUM.trans hM_le_P14
    have h5 : d.piTotal ≤ P14 := (hpt.trans (Nat.pow_le_pow_left hRM 3)).trans (hM14 3 (by decide))
    have h6 : sigmaGridNum d j ≤ 35651584 * P14 :=
      hσN_le.trans (Nat.mul_le_mul_left _ (hM14 12 (by decide)))
    have h7 : sigmaGridDen d ≤ 68 * P14 :=
      (hsig.2.1.trans (Nat.mul_le_mul_left 68 (Nat.pow_le_pow_left hRM 2))).trans
        (Nat.mul_le_mul_left 68 (hM14 2 (by decide)))
    have h8 : solveEps0Den d.U d.eps ≤ 32 * P14 :=
      (hε.trans (Nat.mul_le_mul_left 32 hRM)).trans (Nat.mul_le_mul_left 32 hM_le_P14)
    have h9 : solveEffKappaNum d ≤ P14 :=
      (hκ.2.2.1.trans (Nat.pow_le_pow_left hRM 3)).trans (hM14 3 (by decide))
    have h10 : solveEffKappaDen d ≤ P14 := (hκ.2.2.2.trans hRM).trans hM_le_P14
    have h11 : aDf ≤ 4096 * P14 := hDf_le.trans (Nat.mul_le_mul_left _ (hM14 9 (by decide)))
    have h12 : bCm ≤ P14 := hcMax.trans (hM14 2 (by decide))
    have h13 : cFm ≤ 4096 * P14 := hfMax.trans (Nat.mul_le_mul_left _ (hM14 8 (by decide)))
    rw [hIR_eq]; omega

/-! ## 5. Downward Snapping Clamps & Non-Binding Guarantees -/

/-- Downward-snapped clamped integer numerator for arc `e`. -/
def snapClamped (val D_hist den cap : ℕ) : ℕ :=
  let raw := if 0 < den then (val * D_hist) / den else 0
  if raw ≤ cap then raw else cap

theorem snapX_nonbinding {d : DirectedSpectralData} (h : d.Valid)
    {D_hist den : ℕ} (hDh : 1 ≤ D_hist) (hden : 0 < den)
    {xNum : Fin d.m → ℕ} {dv : Fin d.n → ℝ}
    (hdom : IsInDomainD d.toDigraph (d.toCapacities h) (fun e => (xNum e : ℝ) / den) dv)
    (e : Fin d.m) :
    let cap := D_hist * ((d.n + d.m) * d.U)
    let x' := snapClamped (xNum e) D_hist den cap
    x' = (xNum e * D_hist) / den ∧
    (x' : ℝ) / D_hist ≤ (xNum e : ℝ) / den ∧
    (xNum e : ℝ) / den - (x' : ℝ) / D_hist ≤ 1 / (D_hist : ℝ) := by
  intro cap x'
  have hden_r : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hDh_r : (0 : ℝ) < D_hist := Nat.cast_pos.mpr hDh
  have hle_cBar : (xNum e : ℝ) / den ≤ ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) :=
    (circulation_arc_le_cBar d.toDigraph (d.toCapacities h) hdom.circ e).trans (dsd_cBar_le h)
  have hraw_le : (xNum e * D_hist) / den ≤ cap := by
    have hmul : (xNum e : ℝ) * (D_hist : ℝ) ≤ (cap : ℝ) * (den : ℝ) := by
      have h1 : (xNum e : ℝ) ≤ ((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ) * (den : ℝ) := by
        rwa [div_le_iff₀ hden_r] at hle_cBar
      have hcap_r : (cap : ℝ) = (D_hist : ℝ) * (((d.n + d.m : ℕ) : ℝ) * (d.U : ℝ)) := by
        dsimp only [cap]; push_cast; ring
      rw [hcap_r]; nlinarith
    have hnat : xNum e * D_hist ≤ cap * den := by exact_mod_cast hmul
    exact Nat.div_le_of_le_mul (by linarith)
  have hx'_eq : x' = (xNum e * D_hist) / den := by
    dsimp only [x', snapClamped]; rw [if_pos hden, if_pos hraw_le]
  refine ⟨hx'_eq, ?_, ?_⟩
  · rw [hx'_eq, div_le_div_iff₀ hDh_r hden_r]
    have hdiv : ((xNum e * D_hist) / den) * den ≤ xNum e * D_hist := Nat.div_mul_le_self _ _
    exact_mod_cast hdiv
  · rw [hx'_eq]
    have hlt : xNum e * D_hist < ((xNum e * D_hist) / den + 1) * den := by
      have h1 := Nat.div_add_mod (xNum e * D_hist) den
      have h2 := Nat.mod_lt (xNum e * D_hist) hden
      nlinarith
    have hlt_r : (xNum e : ℝ) * (D_hist : ℝ) ≤
        (((xNum e * D_hist) / den : ℕ) + 1 : ℝ) * (den : ℝ) := by
      exact_mod_cast le_of_lt hlt
    have h1 : (xNum e : ℝ) / (den : ℝ) ≤
        (((xNum e * D_hist) / den : ℕ) + 1 : ℝ) / (D_hist : ℝ) := by
      rw [div_le_div_iff₀ hden_r hDh_r]; exact hlt_r
    rw [add_div] at h1
    linarith

theorem snapD_nonbinding {d : DirectedSpectralData} (h : d.Valid)
    {D_hist den : ℕ} (hDh : 1 ≤ D_hist) (hden : 0 < den)
    {x : Fin d.m → ℝ} {dNum : Fin d.n → ℕ}
    (hdom : IsInDomainD d.toDigraph (d.toCapacities h) x (fun v => (dNum v : ℝ) / den))
    (v : Fin d.n) :
    let d' := snapClamped (dNum v) D_hist den D_hist
    d' = (dNum v * D_hist) / den ∧
    (d' : ℝ) / D_hist ≤ (dNum v : ℝ) / den ∧
    (dNum v : ℝ) / den - (d' : ℝ) / D_hist ≤ 1 / (D_hist : ℝ) := by
  intro d'
  have hden_r : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hDh_r : (0 : ℝ) < D_hist := Nat.cast_pos.mpr hDh
  have hle1 : (dNum v : ℝ) / den ≤ 1 := by
    have h1 : (dNum v : ℝ) / den ≤ ∑ u : Fin d.n, (dNum u : ℝ) / den :=
      Finset.single_le_sum (fun u _ => hdom.d_nonneg u) (Finset.mem_univ v)
    exact h1.trans hdom.d_sum_le
  have hraw_le : (dNum v * D_hist) / den ≤ D_hist := by
    have h1 : (dNum v : ℝ) ≤ (den : ℝ) := by rwa [div_le_one hden_r] at hle1
    have hnat : dNum v ≤ den := by exact_mod_cast h1
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hd'_eq : d' = (dNum v * D_hist) / den := by
    dsimp only [d', snapClamped]; rw [if_pos hden, if_pos hraw_le]
  refine ⟨hd'_eq, ?_, ?_⟩
  · rw [hd'_eq, div_le_div_iff₀ hDh_r hden_r]
    have hdiv : ((dNum v * D_hist) / den) * den ≤ dNum v * D_hist := Nat.div_mul_le_self _ _
    exact_mod_cast hdiv
  · rw [hd'_eq]
    have hlt : dNum v * D_hist < ((dNum v * D_hist) / den + 1) * den := by
      have h1 := Nat.div_add_mod (dNum v * D_hist) den
      have h2 := Nat.mod_lt (dNum v * D_hist) hden
      nlinarith
    have hlt_r : (dNum v : ℝ) * (D_hist : ℝ) ≤
        (((dNum v * D_hist) / den : ℕ) + 1 : ℝ) * (den : ℝ) := by
      exact_mod_cast le_of_lt hlt
    have h1 : (dNum v : ℝ) / (den : ℝ) ≤
        (((dNum v * D_hist) / den : ℕ) + 1 : ℝ) / (D_hist : ℝ) := by
      rw [div_le_div_iff₀ hden_r hDh_r]; exact hlt_r
    rw [add_div] at h1
    linarith

/-- Verification that `solveDHist` satisfies the `hDh_err` hypothesis of
`mmwu_snapped_infeasible`. -/
theorem solveDHist_err_le {d : DirectedSpectralData} (h : d.Valid) (j : ℕ) :
    let D_h : ℝ := (solveDHist d.n d.m d.piTotal (sigmaGridDen d) (solveEps0Den d.U d.eps) : ℝ)
    let ε₀ := solveEps0Real d.U d.eps
    (1 / (1 / (d.piTotal : ℝ))) *
      ((4 * (d.m : ℝ) / sigmaGrid d j) * (1 / D_h) + (ε₀ / d.effKappa) * (d.n : ℝ) * (1 / D_h)) ≤
      ε₀ / 32 := by
  intro D_h ε₀
  have hDπ_pos : (0 : ℝ) < (d.piTotal : ℝ) := Nat.cast_pos.mpr h.piTotal_pos
  have hεD_pos : (0 : ℝ) < (solveEps0Den d.U d.eps : ℝ) := Nat.cast_pos.mpr (solveEps0Den_pos h)
  have hDh_pos : 0 < D_h := Nat.cast_pos.mpr (solveDHist_pos h)
  have hσ_pos : 0 < sigmaGrid d j := sigmaGrid_pos h j
  have hσN_ge1 : 1 ≤ sigmaGridNum d j := by
    unfold sigmaGridNum
    have h1 := h.delta_pos
    have h2 : 1 ≤ 2 ^ (j / sigmaGridB d) := Nat.one_le_pow _ 2 (by decide)
    have h3 : 1 ≤ sigmaGridB d + j % sigmaGridB d := by have := sigmaGridB_pos d; omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hinv_σ : 1 / sigmaGrid d j ≤ (sigmaGridDen d : ℝ) := by
    unfold sigmaGrid
    rw [one_div_div]
    have h1 : (1 : ℝ) ≤ (sigmaGridNum d j : ℝ) := by exact_mod_cast hσN_ge1
    exact div_le_self (Nat.cast_nonneg _) h1
  have hε_over_κ : ε₀ / d.effKappa ≤ 1 := by
    have h1 : ε₀ ≤ 1 / 32 := solveEps0Real_le_1_32 h
    have h2 : 1 ≤ d.effKappa := h.effKappa_ge_one
    rw [div_le_one (by linarith)]
    linarith
  have hsum_le : 4 * (d.m : ℝ) / sigmaGrid d j + (ε₀ / d.effKappa) * (d.n : ℝ) ≤
      4 * (d.m : ℝ) * (sigmaGridDen d : ℝ) + (d.n : ℝ) := by
    have h1 : 4 * (d.m : ℝ) / sigmaGrid d j ≤ 4 * (d.m : ℝ) * (sigmaGridDen d : ℝ) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv_σ (by positivity)
    have h2 : (ε₀ / d.effKappa) * (d.n : ℝ) ≤ 1 * (d.n : ℝ) :=
      mul_le_mul_of_nonneg_right hε_over_κ (Nat.cast_nonneg _)
    linarith
  have hDh_eq : D_h = 64 * (solveEps0Den d.U d.eps : ℝ) * (d.piTotal : ℝ) *
      (4 * (d.m : ℝ) * (sigmaGridDen d : ℝ) + (d.n : ℝ)) := by
    dsimp only [D_h]; unfold solveDHist; push_cast; ring
  have hpos_sum : 0 < 4 * (d.m : ℝ) * (sigmaGridDen d : ℝ) + (d.n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (d.n : ℝ) := by exact_mod_cast h.n_ge_two
    positivity
  calc (1 / (1 / (d.piTotal : ℝ))) *
        ((4 * (d.m : ℝ) / sigmaGrid d j) * (1 / D_h) + (ε₀ / d.effKappa) * (d.n : ℝ) * (1 / D_h))
      = (d.piTotal : ℝ) *
          (4 * (d.m : ℝ) / sigmaGrid d j + (ε₀ / d.effKappa) * (d.n : ℝ)) / D_h := by
        field_simp [ne_of_gt hDπ_pos, ne_of_gt hDh_pos]
    _ ≤ (d.piTotal : ℝ) * (4 * (d.m : ℝ) * (sigmaGridDen d : ℝ) + (d.n : ℝ)) / D_h :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hDπ_pos)) (le_of_lt hDh_pos)
    _ = 1 / (64 * (solveEps0Den d.U d.eps : ℝ)) := by
        rw [hDh_eq]; field_simp [ne_of_gt hDπ_pos, ne_of_gt hpos_sum, ne_of_gt hεD_pos]
    _ = ε₀ / 64 := by dsimp only [ε₀]; unfold solveEps0Real; ring
    _ ≤ ε₀ / 32 := by linarith [solveEps0Real_pos h]

/-! ## 6. Outer Binary Search Acceptance Lemma for `ε₀_run` -/

/-- Final bracket acceptance theorem using `ε₀_run = solveEps0Real d.U d.eps` and
`solveGammaHatNum / solveGammaHatDen`: any bracket `(lo, hi)` with `hi = lo + 1`,
`lo = 0 ∨ sigmaGrid d lo ≤ d.targetGamma h`, and witness `wHi` at `(sigmaGrid d hi, ε₀_run)`
yields an exact `SpectralSolveInput.accepts` output over `solveGammaHatDen d * witDen`! -/
theorem bracket_accepts_spectralSolve (x : SpectralSolveInput)
    {lo hi witK witDen : ℕ} (hhi_eq : hi = lo + 1)
    (hlo_inv : lo = 0 ∨ sigmaGrid x.1 lo ≤ x.1.targetGamma x.2)
    (hwK : 1 ≤ witK) (hwDen : 0 < witDen)
    (witPairs : List (ℕ × ℕ)) (hwLen : witPairs.length = x.1.n * witK)
    (hcent : IsCentred (x.1.toMeasure x.2) (fun (v : Fin x.1.n) (j : Fin witK) =>
      readNumber witDen (witPairs.getD (v.val * witK + j.val) (0, 0))))
    (hnorm : 0 < normSq (x.1.toMeasure x.2) (fun (v : Fin x.1.n) (j : Fin witK) =>
      readNumber witDen (witPairs.getD (v.val * witK + j.val) (0, 0))))
    (hbal : IsBalanced (x.1.toMeasure x.2) (8 * x.1.effKappa / solveEps0Real x.1.U x.1.eps)
      (normalizeEmbed (x.1.toMeasure x.2) (fun (v : Fin x.1.n) (j : Fin witK) =>
        readNumber witDen (witPairs.getD (v.val * witK + j.val) (0, 0)))))
    (hcost : embedCost x.1.toDigraph (x.1.toCapacities x.2)
      (normalizeEmbed (x.1.toMeasure x.2) (fun (v : Fin x.1.n) (j : Fin witK) =>
        readNumber witDen (witPairs.getD (v.val * witK + j.val) (0, 0)))) ≤
      (1 + 11 * solveEps0Real x.1.U x.1.eps) * sigmaGrid x.1 hi) :
    let d := x.1
    let gNum := solveGammaHatNum d hi
    let gDen := solveGammaHatDen d
    let y : Output :=
      (1, gDen * witDen, [(gNum * witDen, 0), (witK, 0)],
        witPairs.map fun p => (gDen * p.1, gDen * p.2))
    SpectralSolveInput.accepts x y := by
  intro d gNum gDen y
  have h := x.2
  have hgDen_pos : 0 < gDen := solveGammaHatDen_pos h
  have hden_pos : 0 < y.2.1 := Nat.mul_pos hgDen_pos hwDen
  have hk_eq : Output.embedDim y = witK := rfl
  have hlen1 : 2 ≤ y.2.2.1.length := by simp [y]
  have hlen2 : y.2.2.2.length = d.n * Output.embedDim y := by
    simp [y, hk_eq, hwLen, d]
  have hgam_eq : Output.gammaHat y = (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d hi := by
    unfold Output.gammaHat readNumber
    dsimp only [y]
    have hw_ne : (witDen : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hwDen
    have hg_ne : (gDen : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hgDen_pos
    rw [← solveGammaHat_eq h hi]
    dsimp only [gNum, gDen, d]
    simp only [List.getD_cons_zero, Nat.cast_zero, sub_zero, Nat.cast_mul]
    field_simp [hw_ne, hg_ne]
  have hfTilde_eq : ∀ (v : Fin d.n) (j : Fin witK),
      Output.embedding (n := d.n) (k := witK) y v j =
        readNumber witDen (witPairs.getD (v.val * witK + j.val) (0, 0)) := by
    intro v j
    have hidx_lt : v.val * witK + j.val < witPairs.length := by
      rw [hwLen]
      have h1 := Nat.mul_le_mul_right witK v.isLt
      rw [Nat.succ_mul] at h1; dsimp only [d] at h1; omega
    unfold Output.embedding readNumber
    dsimp only [y]
    rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map,
      List.getD_eq_getElem _ _ hidx_lt]
    have hg_ne : (gDen : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hgDen_pos
    have hw_ne : (witDen : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hwDen
    push_cast
    field_simp [hg_ne, hw_ne]
  have hfTilde_fun : Output.embedding (n := d.n) (k := Output.embedDim y) y =
      fun (v : Fin d.n) (j : Fin witK) =>
        readNumber witDen (witPairs.getD (v.val * witK + j.val) (0, 0)) := by
    funext v j; exact hfTilde_eq v j
  have hbal_target : IsBalanced (d.toMeasure h) (8 * d.effKappa / (d.ε / 32))
      (normalizeEmbed (d.toMeasure h)
        (Output.embedding (n := d.n) (k := Output.embedDim y) y)) := by
    rw [hfTilde_fun]
    exact ⟨hbal.1, fun v => (hbal.2 v).trans (solveEps0Real_balance_le h)⟩
  have hupper : Output.gammaHat y ≤ (1 + d.ε) * d.targetGamma h + d.δ := by
    rw [hgam_eq]
    have he0_pos : 0 < solveEps0Real d.U d.eps := solveEps0Real_pos h
    have heps_pos : 0 < d.ε := h.eps_pos_real
    have hdel_pos : 0 < d.δ := h.delta_pos_real
    have hgam_nn : 0 ≤ d.targetGamma h := h.targetGamma_nonneg
    have hprod := solveEps0Real_prod_bounds h
    have hstep : sigmaGrid d hi ≤ (1 + d.ε / 16) * sigmaGrid d lo := by
      rw [hhi_eq]; exact sigmaGrid_succ_le h lo
    rcases hlo_inv with hlo0 | hlo_le
    · rw [hlo0, sigmaGrid_zero h] at hstep
      have h1 : (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d hi ≤
          (1 + 11 * solveEps0Real d.U d.eps) * ((1 + d.ε / 16) * (d.δ / 4)) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
      have h2 : (1 + 11 * solveEps0Real d.U d.eps) * ((1 + d.ε / 16) * (d.δ / 4)) ≤ d.δ := by
        nlinarith only [hprod.2, hdel_pos]
      nlinarith only [h1, h2, heps_pos, hgam_nn]
    · have hlo' : sigmaGrid d hi ≤ (1 + d.ε / 16) * d.targetGamma h :=
        hstep.trans (mul_le_mul_of_nonneg_left hlo_le (by linarith))
      have h1 : (1 + 11 * solveEps0Real d.U d.eps) * sigmaGrid d hi ≤
          (1 + 11 * solveEps0Real d.U d.eps) * ((1 + d.ε / 16) * d.targetGamma h) :=
        mul_le_mul_of_nonneg_left hlo' (by linarith)
      have h2 : (1 + 11 * solveEps0Real d.U d.eps) * ((1 + d.ε / 16) * d.targetGamma h) ≤
          (1 + d.ε) * d.targetGamma h := by
        nlinarith only [hprod.1, hgam_nn]
      linarith only [h1, h2, hdel_pos]
  refine ⟨hden_pos, hlen1, hwK, hlen2, ?_, ?_, hbal_target, ?_, hupper⟩
  · rwa [hfTilde_fun]
  · rwa [hfTilde_fun]
  · rw [hfTilde_fun, hgam_eq]; exact hcost

end BlockFlow.Word.DirectedSpectral

