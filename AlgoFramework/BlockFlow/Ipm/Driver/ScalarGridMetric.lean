import BlockFlow.Ipm.Driver.ScalarGridResponse
import Engine.FixedGridEquationMetric

/-! The finite scalar response uses fixed-length input code and
logarithmic TD words. Canonical signed coefficient pairs ensure their
individual words cannot hide a large cancelling representation. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Ipm.GridTrim
open Engine Engine.FixedGrid Engine.FixedGrid.Equation Formalgo Formalgo.Lib.IR
open MachineKit

/-- Canonical signed parts for the five mathematical scalar coefficients. -/
def CanonicalCoeffs (c : Coeffs) : Prop :=
  canonical c.1 ∧ canonical c.2.1 ∧ canonical c.2.2.1 ∧
    canonical c.2.2.2.1 ∧ canonical c.2.2.2.2

private theorem coeff_fits {Sg g k : Nat} {R e v : ℝ} {w : Parts}
    (hR : 2 ≤ R) (hS : 0 < Sg) (hgrid : Sg ≤ gridAt R g)
    (hc : canonical w) (hm : |v| ≤ dyadicScale R ^ (4 * k + 100))
    (hr : |value Sg w - v| ≤ e) (he : e ≤ 1) :
    WordMetric.Fits (gridAt R (g + 4 * k + 101)) w := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hSg : (0 : ℝ) < Sg := by exact_mod_cast hS
  have hSgB : (Sg : ℝ) ≤ B ^ g := by
    have h := (show (Sg : ℝ) ≤ (gridAt R g : ℝ) by exact_mod_cast hgrid)
    rw [gridAt_cast] at h
    exact h
  have hb : |value Sg w| ≤ B ^ (4 * k + 101) := by
    have h := abs_sub_abs_le_abs_sub (value Sg w) v
    have hv : |value Sg w| ≤ B ^ (4 * k + 100) + 1 := by linarith
    exact hv.trans (add_le_power_succ hB le_rfl (one_le_pow₀ hB1))
  have hraw : (magnitude w : ℝ) = |value Sg w| * Sg := by
    rw [magnitude_eq_abs w hc]
    unfold value
    rw [abs_div,abs_of_pos hSg]
    field_simp
  have hmag : (magnitude w : ℝ) ≤ B ^ (g + 4 * k + 101) := by
    rw [hraw, show g + 4 * k + 101 = (4 * k + 101) + g by omega]
    exact mul_le_power hB0.le hb hSgB hSg.le
  have hcap : magnitude w ≤ gridAt R (g + 4 * k + 101) := by
    rw [← gridAt_cast R] at hmag
    exact_mod_cast hmag
  exact WordMetric.prod (WordMetric.nat ((Nat.le_add_right _ _).trans hcap))
    (WordMetric.nat ((Nat.le_add_left _ _).trans hcap))

/-- All words and the code length fit a single dyadic power. This
statement allows an arbitrary finer physical grid exponent g, retaining
explicit dependence on the coefficient representation. -/
theorem scalarGrid_metric {p : EquationParams} {R e : ℝ} {k Sg g nu nd : Nat} {c : Coeffs}
    (hR : 2 ≤ R) (hg : 62 * k + 2160 ≤ g) (hS : 0 < Sg) (hgrid : Sg ≤ gridAt R g)
    (hnu : nu ≤ (k + 35) * scaleBits R) (hnd : nd ≤ (4 * k + 99) * scaleBits R)
    (hc : CanonicalCoeffs c) (hm : CoeffMagnitude p (dyadicScale R ^ (4 * k + 100)))
    (hr : p.Rounded Sg c e) (he : e ≤ 1) :
    inputMetric (scalarGridInput R k Sg c nu nd) ≤ gridAt R (g + 4 * k + 101) := by
  let b := scaleBits R
  let G := g + 4 * k + 101
  let cap := gridAt R G
  have hscl {j : Nat} (h : j ≤ G) : gridAt R j ≤ cap :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b h)
  have hcount {n j : Nat} (hn : n ≤ j * b) (hj : j ≤ G) : n ≤ cap := by
    exact (show n < 2 ^ n from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by decide) (hn.trans (Nat.mul_le_mul_right b hj)))
  have hgridfit : Sg ≤ cap := hgrid.trans (hscl (by omega))
  have hcapfit : scalarGridPower R k ≤ cap := hscl (by omega)
  have hnuFit := hcount hnu (by omega : k + 35 ≤ G)
  have hndFit := hcount hnd (by omega : 4 * k + 99 ≤ G)
  have hbisFit : scalarGridDepth R k ≤ cap := hcount le_rfl (by omega : 58 * k + 2058 ≤ G)
  have hcfit : WordMetric.Fits cap c := by
    refine WordMetric.prod (coeff_fits hR hS hgrid hc.1 hm.1 hr.A he) ?_
    refine WordMetric.prod (coeff_fits hR hS hgrid hc.2.1 hm.2.1 hr.B he) ?_
    refine WordMetric.prod (coeff_fits hR hS hgrid hc.2.2.1 hm.2.2.1 hr.R he) ?_
    exact WordMetric.prod (coeff_fits hR hS hgrid hc.2.2.2.1 hm.2.2.2.1 hr.h he)
      (coeff_fits hR hS hgrid hc.2.2.2.2 hm.2.2.2.2 hr.rho he)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat hgridfit) (WordMetric.prod hcfit
      (WordMetric.prod (WordMetric.nat hcapfit) (WordMetric.prod (WordMetric.nat hnuFit)
      (WordMetric.prod (WordMetric.nat hndFit) (WordMetric.nat hbisFit)))))
  · rw [bracket_code_length]
    have hb : 1 ≤ b := by
      by_contra! hb0
      have hbz : scaleBits R = 0 := by omega
      have hB := le_dyadicScale R
      rw [dyadicScale,hbz,pow_zero] at hB
      linarith
    exact le_trans (by decide : 15 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by nlinarith))

/-- The complete scalar work bound includes the 15 input words and is
quadratic in the scale bit count for a fixed physical grid exponent. -/
theorem scalarGrid_work {R : ℝ} {k Sg g nu nd : Nat} {c : Coeffs}
    (h : inputMetric (scalarGridInput R k Sg c nu nd) ≤ gridAt R (g + 4 * k + 101)) :
    Control.total autoWork (scalarGridInput R k Sg c nu nd) ≤
      let bits := (g + 4 * k + 101) * scaleBits R
      4 * (bits + 1) + (scalarGridDepth R k + 1) * (12 * bits + 31) + 32 :=
  autoWork_le_bits _ h

theorem scalarGrid_wordSize {R : ℝ} {k Sg g nu nd : Nat} {c : Coeffs}
    (h : inputMetric (scalarGridInput R k Sg c nu nd) ≤ gridAt R (g + 4 * k + 101))
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (alg : TDAlgorithm Instruction PC BracketInput Parts) :
    alg.wordSize (scalarGridInput R k Sg c nu nd) ≤
      alg.width + alg.scale * ((g + 4 * k + 101) * scaleBits R + 1) :=
  WordMetric.wordSize_le alg _ h

end BlockFlow.Ipm.Driver
