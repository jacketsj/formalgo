import BlockFlow.Impl.Settings.FractionWidth
import BlockFlow.Impl.Settings.ParameterPlan

/-!
# Width bounds of the integer parameter computation

The fixed hierarchy polynomial and the residual tolerance use only
the common bounded-size factors. The dyadic denominator itself has
width linear in the public exponent.
-/

namespace BlockFlow.Impl.Settings
open BlockFlow.Impl.Sampling
open Engine Engine.Library
open Fraction (ofNat)

/-- Retained parameter fields fit a common integer width. -/
structure ParameterData.Fits (p : ParameterData) (w : ℕ) : Prop where
  alpha : NatFits p.alpha w
  log : NatFits p.log w
  h : p.h.Fits w
  mu : p.mu.Fits w
  eta : p.eta.Fits w

theorem ParameterData.Fits.mono {p : ParameterData} {w W : ℕ}
    (h : p.Fits w) (hw : w ≤ W) : p.Fits W :=
  ⟨h.alpha.mono hw, h.log.mono hw, h.h.mono hw, h.mu.mono hw, h.eta.mono hw⟩

/-- Integral hierarchy quality and overlap fit a uniform width
multiple of the public integer inputs. -/
-- Sketch: Each named shared integer factor is a fixed product or
-- sum of factors whose widths have already been bounded.
theorem qualityPlan_width (a ell W : ℕ) (hW : 20 ≤ W)
    (ha : NatFits a W) (he : NatFits ell W) :
    NatFits (qualityPlan a ell).value.1 (128 * W) ∧
      NatFits (qualityPlan a ell).value.2 (5 * W) := by
  have hconst (n : ℕ) (hn : n ≤ 2 ^ 20) := NatFits.const n W hn hW
  let logs := 35 * ell + 2
  have hlog : NatFits logs (3 * W) :=
    (((hconst 35 (by decide)).mul he).add (hconst 2 (by decide))).mono (by omega)
  let overlap := 1 + 3 * logs
  have hover : NatFits overlap (5 * W) :=
    ((hconst 1 (by decide)).add ((hconst 3 (by decide)).mul hlog)).mono (by omega)
  let risk := 2 * (a + 1) + 40
  have hrisk : NatFits risk (4 * W) :=
    (((hconst 2 (by decide)).mul (ha.add (hconst 1 (by decide)))).add
      (hconst 40 (by decide))).mono (by omega)
  let rounds := 829440 * (risk + 8) * logs ^ 2
  have ht : NatFits rounds (12 * W) :=
    (((hconst 829440 (by decide)).mul (hrisk.add (hconst 8 (by decide)))).mul
      (hlog.pow 2)).mono (by omega)
  let depth := 36 * rounds * logs
  have hd : NatFits depth (16 * W) :=
    (((hconst 36 (by decide)).mul ht).mul hlog).mono (by omega)
  let K := 4 * rounds + 1
  have hK : NatFits K (14 * W) :=
    (((hconst 4 (by decide)).mul ht).add (hconst 1 (by decide))).mono (by omega)
  let invPhi := 208 * (depth + 1) * rounds
  have hphi : NatFits invPhi (30 * W) :=
    (((hconst 208 (by decide)).mul (hd.add (hconst 1 (by decide)))).mul ht).mono (by omega)
  let alpha := max 1 (depth * (6 * rounds * invPhi))
  have hα : NatFits alpha (59 * W) :=
    ((hconst 1 (by decide)).max (hd.mul (((hconst 6 (by decide)).mul ht).mul hphi))).mono
      (by omega)
  let beta := max 1 (2 * depth * K)
  have hβ : NatFits beta (31 * W) :=
    ((hconst 1 (by decide)).max (((hconst 2 (by decide)).mul hd).mul hK)).mono (by omega)
  refine ⟨?_, hover⟩
  change NatFits (16 * overlap ^ 2 * alpha * beta) _
  exact ((((hconst 16 (by decide)).mul (hover.pow 2)).mul hα).mul hβ).mono (by omega)

/-- The singleton shape dimension fits three times the common
operand width. -/
theorem dim_width {m count W : ℕ} (hW : 20 ≤ W)
    (hm : NatFits m W) (hc : NatFits count W) : NatFits (dim m count) (3 * W) :=
  ((NatFits.const 4 W (by decide) hW).mul hm |>.add hc).mono (by omega)

set_option maxHeartbeats 1000000 in
-- The width proof expands fixed integer blocks.
/-- Every retained field of the fixed fraction parameter block
fits a common width of twenty times the input width. -/
-- Sketch: The numerator and denominator widths add under each
-- product and quotient. The five-way minimum retains one of its
-- input pairs, so no normalization or growth occurs in selection.
theorem paramBlock_width (m count q e H W : ℕ) (hW : 20 ≤ W)
    (hm : NatFits m W) (hc : NatFits count W) (hq : NatFits q W)
    (he : NatFits e W) (hH : NatFits H W) :
    (paramBlock m count q e H).value.Fits (20 * W) := by
  have hn (n : ℕ) (hn : n ≤ 2 ^ 20) := NatFits.const n W hn hW
  have hf (n : ℕ) (hn' : n ≤ 2 ^ 20) := Fraction.fits_ofNat (hn n hn')
  let A := 4 + 4 * q
  let h : Fraction := ofNat 7 / (H : Fraction)
  let α : Fraction := A
  let E : Fraction := e
  let M : Fraction := m
  let N : Fraction := dim m count
  let Q : Fraction := q
  have hA : NatFits A (3 * W) :=
    ((hn 4 (by decide)).add ((hn 4 (by decide)).mul hq)).mono (by omega)
  have hh : h.Fits (2 * W) :=
    ((hf 7 (by decide)).div (Fraction.fits_natCast hH)).mono (by omega)
  have hα : α.Fits (3 * W) := Fraction.fits_natCast hA
  have hE : E.Fits W := Fraction.fits_natCast he
  have hM : M.Fits W := Fraction.fits_natCast hm
  have hN : N.Fits (3 * W) := Fraction.fits_natCast (dim_width hW hm hc)
  have hQ : Q.Fits W := Fraction.fits_natCast hq
  let mu : Fraction := (ofNat 1 / ofNat 10000) / (α * E.cube)
  have hmu : mu.Fits (8 * W) :=
    (((hf 1 (by decide)).div (hf 10000 (by decide))).div (hα.mul hE.cube)).mono (by omega)
  let Γ := M * h.sq / ofNat 4
  have hΓ : Γ.Fits (6 * W) :=
    ((hM.mul hh.sq).div (hf 4 (by decide))).mono (by omega)
  let D := N + ofNat 300 * M
  have hD : D.Fits (6 * W) := (hN.add ((hf 300 (by decide)).mul hM)).mono (by omega)
  have hP : (ofNat 3 * M + h * (ofNat 1300 * M * E)).Fits (8 * W) :=
    (((hf 3 (by decide)).mul hM).add (hh.mul (((hf 1300 (by decide)).mul hM).mul hE))).mono
      (by omega)
  have ht₁ : (mu / ofNat 2).Fits (20 * W) :=
    (hmu.div (hf 2 (by decide))).mono (by omega)
  have ht₂ : (Γ / (ofNat 20 * α * h.sq * D)).Fits (20 * W) :=
    (hΓ.div ((((hf 20 (by decide)).mul hα).mul hh.sq).mul hD)).mono (by omega)
  have ht₃ : (mu / D).Fits (20 * W) :=
    (hmu.div hD).mono (by omega)
  have ht₄ : ((M * h / ofNat 2) / (ofNat 8 * α * h *
      (ofNat 3 * M + h * (ofNat 1300 * M * E)))).Fits (20 * W) :=
    (((hM.mul hh).div (hf 2 (by decide))).div
      ((((hf 8 (by decide)).mul hα).mul hh).mul hP)).mono (by omega)
  have ht₅ : ((ofNat 1 / ofNat 1000000) / (ofNat 4 + ofNat 4 * Q)).Fits (20 * W) :=
    (((hf 1 (by decide)).div (hf 1000000 (by decide))).div
      ((hf 4 (by decide)).add ((hf 4 (by decide)).mul hQ))).mono (by omega)
  refine ⟨hA.mono (by omega), he.mono (by omega), hh.mono (by omega), hmu.mono (by omega), ?_⟩
  exact (ht₁.min (ht₂.min (ht₃.min (ht₄.min ht₅)))).mono (by omega)

end BlockFlow.Impl.Settings
