import BlockFlow.Ipm.Driver.BlockGridCall
import BlockFlow.Rbcd.Scalar.GridColumn
import Engine.FixedGridBlockMetric

/-! Word - size envelope for the full sparse local call. Cached dot and
weight summaries are on the squared grid, so their integer magnitude
is polynomial in the physical denominator and the actual data caps.
Canonical signed parts are required to exclude cancelling encodings. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Ipm.GridTrim
open BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Impl
open Engine Engine.FixedGrid Engine.FixedGrid.Price Formalgo Formalgo.Lib.IR MachineKit

noncomputable def blockMetricCap (R : ℝ) (k g : Nat) : Nat := gridAt R (2 * g + 12 * k + 304)

private theorem cap_pow_le {R : ℝ} {k g a : Nat} (h : a ≤ 2 * g + 12 * k + 304) :
    gridAt R a ≤ blockMetricCap R k g :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

private theorem scalar_fit {R : ℝ} {k g Sg : Nat} {p : Parts} {v e : ℝ}
    (hR : 2 ≤ R) (hS : 0 < Sg) (hgrid : Sg ≤ gridAt R g) (hc : canonical p)
    (hv : |v| ≤ blockMagnitude R k) (hr : |value Sg p - v| ≤ e) (he : e ≤ 1) :
    WordMetric.Fits (blockMetricCap R k g) p := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hs : (0 : ℝ) < Sg := by exact_mod_cast hS
  have hsB : (Sg : ℝ) ≤ B ^ g := by rw [← gridAt_cast]; exact_mod_cast hgrid
  have hm : |value Sg p| ≤ M + 1 := by
    linarith [abs_sub_abs_le_abs_sub (value Sg p) v]
  have hmB : |value Sg p| ≤ B ^ (4 * k + 101) := hm.trans
    (add_le_power_succ hB le_rfl (one_le_pow₀ (by linarith)))
  have hraw : (magnitude p : ℝ) = |value Sg p| * Sg := by
    rw [magnitude_eq_abs p hc]
    unfold value
    rw [abs_div,abs_of_pos hs]
    field_simp
  have hparts : (magnitude p : ℝ) ≤ B ^ (4 * k + 101 + g) := by
    rw [hraw]
    exact mul_le_power (by linarith) hmB hsB hs.le
  have hcap : magnitude p ≤ blockMetricCap R k g := by
    have h' : (magnitude p : ℝ) ≤ B ^ (2 * g + 12 * k + 304) := hparts.trans
      (pow_le_pow_right₀ (by linarith) (by omega))
    rw [← gridAt_cast R] at h'
    exact_mod_cast h'
  exact WordMetric.prod (WordMetric.nat ((Nat.le_add_right _ _).trans hcap))
    (WordMetric.nat ((Nat.le_add_left _ _).trans hcap))

/-- Bounds on a cache's exact squared - grid numerators. -/
private theorem cache_fit {R : ℝ} {k g Sg : Nat} {z : Dot.Totals} (hR : 2 ≤ R)
    (hS : 0 < Sg) (hgrid : Sg ≤ gridAt R g) (hc : canonical z.1)
    (hd : |Dot.dotValue Sg z| ≤ 4 * (blockMagnitude R k) ^ 3)
    (hw : Dot.weightValue Sg z ≤ 6 * (blockMagnitude R k) ^ 3) :
    WordMetric.Fits (blockMetricCap R k g) z := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hs : (0 : ℝ) < Sg := by exact_mod_cast hS
  have hsB : (Sg : ℝ) ≤ B ^ g := by rw [← gridAt_cast]; exact_mod_cast hgrid
  have hsq : (Sg : ℝ) ^ 2 ≤ B ^ (2 * g) := by
    rw [Nat.mul_comm 2 g,pow_mul]
    exact pow_le_pow_left₀ hs.le hsB _
  have hM0 : 0 ≤ M := zero_le_one.trans (blockMagnitude_ge hR k)
  have hmag : 6 * M ^ 3 ≤ B ^ (12 * k + 303) := by
    calc
      _ ≤ B ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_right (constant_le_power hB (by norm_num)) (pow_nonneg hM0 _)
      _ = _ := by
        unfold M blockMagnitude B
        rw [← pow_mul,← pow_add,show 3 + (4 * k + 100) * 3 = 12 * k + 303 by omega]
  have hdot : (magnitude z.1 : ℝ) ≤ B ^ (12 * k + 303 + 2 * g) := by
    have he : (magnitude z.1 : ℝ) = |Dot.dotValue Sg z| * (Sg : ℝ) ^ 2 := by
      rw [magnitude_eq_abs z.1 hc]
      unfold Dot.dotValue
      rw [abs_div,abs_of_nonneg (sq_nonneg (Sg : ℝ))]
      field_simp
    rw [he]
    apply mul_le_power (by linarith) (hd.trans ?_) hsq (by positivity)
    exact (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hM0 3)).trans hmag
  have hweight : (z.2 : ℝ) ≤ B ^ (12 * k + 303 + 2 * g) := by
    have he : (z.2 : ℝ) = Dot.weightValue Sg z * (Sg : ℝ) ^ 2 := by unfold Dot.weightValue; field_simp
    rw [he]
    exact mul_le_power (by linarith) (hw.trans hmag) hsq (by positivity)
  have castFit {n : Nat} (hn : (n : ℝ) ≤ B ^ (12 * k + 303 + 2 * g)) : n ≤ blockMetricCap R k g := by
    have h' := hn.trans (pow_le_pow_right₀ (by linarith : 1 ≤ B)
      (show 12 * k + 303 + 2 * g ≤ 2 * g + 12 * k + 304 by omega))
    rw [← gridAt_cast R] at h'
    exact_mod_cast h'
  have hd' := castFit hdot
  exact WordMetric.prod (WordMetric.prod (WordMetric.nat ((Nat.le_add_right _ _).trans hd'))
    (WordMetric.nat ((Nat.le_add_left _ _).trans hd'))) (WordMetric.nat (castFit hweight))

/-- An actual cache / header approximation, together with the true column
weight cap, implies the required finite word envelope. -/
theorem blockCache_fit {R : ℝ} {k g : Nat} (hR : 2 ≤ R) {p : PriceParams} {x : CachedInput}
    (hgrid : x.2.1.1 ≤ gridAt R g)
    (h : p.Approx (cachedPrepare x) (blockGridError R k)
      (3 * (blockMagnitude R k) ^ 2 * blockGridError R k) (4 * (blockMagnitude R k) ^ 2 * blockGridError R k)
      (blockMagnitude R k) ((blockMagnitude R k) ^ 3))
    (hc : canonical x.2.2.1) (hw : p.weight ≤ 2 * (blockMagnitude R k) ^ 3) :
    WordMetric.Fits (blockMetricCap R k g) x.2.2 := by
  let M := blockMagnitude R k
  let q := blockGridError R k
  have hM := blockMagnitude_ge hR k
  have hM2 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by decide)
  have hM0 : 0 ≤ M := by linarith
  have hq1 : q ≤ 1 := (blockGrid_budget hR k).2.2.2.1
  have he : M ^ 2 * q ≤ M ^ 3 := by
    exact (mul_le_of_le_one_right (sq_nonneg M) hq1).trans hM2
  have hdot : |Dot.dotValue x.2.1.1 x.2.2| ≤ 4 * M ^ 3 := by
    have h₁ := h.dot
    change |Dot.dotValue x.2.1.1 x.2.2 - p.dot| ≤ 3 * M ^ 2 * q at h₁
    linarith [abs_sub_abs_le_abs_sub (Dot.dotValue x.2.1.1 x.2.2) p.dot,h.dot_bound]
  have hweight : Dot.weightValue x.2.1.1 x.2.2 ≤ 6 * M ^ 3 := by
    have h₁ := (abs_le.mp h.weight).2
    change Dot.weightValue x.2.1.1 x.2.2 - p.weight ≤ 4 * M ^ 2 * q at h₁
    linarith
  exact cache_fit hR h.scale_pos hgrid hc hdot hweight

/-- A scalar part of the sparse input fits the same common envelope. -/
theorem blockScalar_fit {R : ℝ} {k g Sg : Nat} {p : Parts} {v : ℝ}
    (hR : 2 ≤ R) (hS : 0 < Sg) (hgrid : Sg ≤ gridAt R g) (hc : canonical p)
    (hv : |v| ≤ blockMagnitude R k) (hr : |value Sg p - v| ≤ blockGridError R k) :
    WordMetric.Fits (blockMetricCap R k g) p :=
  scalar_fit hR hS hgrid hc hv hr (blockGrid_budget hR k).2.2.2.1

/-- All row records, header scalars and the public controls are
bounded in the physical input. This theorem is independent of any
mathematical cache correctness proof. -/
theorem blockCall_metric {R : ℝ} {k g : Nat} {U s Bmin Bmax : ℝ}
    {rows : List BlockData.Row} {h : Header} {B hGrid : Parts}
    (hR : 2 ≤ R) (hg : 106 * k + 3286 ≤ g) (hS : h.1 ≤ gridAt R g)
    (hrows : (rows.length : ℝ) ≤ blockMagnitude R k)
    (hfit : ∀ row ∈ rows, WordMetric.Fits (blockMetricCap R k g) row)
    (hr : WordMetric.Fits (blockMetricCap R k g) h.2)
    (hB : WordMetric.Fits (blockMetricCap R k g) B)
    (hh : WordMetric.Fits (blockMetricCap R k g) hGrid)
    (hUp : ScalarData.upCap (BlockFlow.Rbcd.Budget.cutoff U) ≤ (k + 35) * scaleBits R)
    (hDown : ScalarData.downCap (BlockFlow.Rbcd.Budget.cutoff U) U
      (BlockFlow.Rbcd.Budget.rate U s) Bmin Bmax ≤ (4 * k + 99) * scaleBits R) :
    inputMetric (blockGridCall R k g U s Bmin Bmax rows h B hGrid) ≤ blockMetricCap R k g := by
  let cap := blockMetricCap R k g
  let b := scaleBits R
  let B0 := dyadicScale R
  have hB0 : 2 ≤ B0 := hR.trans (le_dyadicScale R)
  have hb : 1 ≤ b := scaleBits_pos hR
  have hcount {n j : Nat} (hn : n ≤ j * b) (hj : j ≤ 2 * g + 12 * k + 304) : n ≤ cap :=
    (show n < 2 ^ n from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by decide) (hn.trans (Nat.mul_le_mul_right b hj)))
  have hlen : rows.length ≤ cap := by
    have hh : (rows.length : ℝ) ≤ B0 ^ (2 * g + 12 * k + 304) := hrows.trans
      (pow_le_pow_right₀ (by linarith) (by omega))
    rw [← gridAt_cast R] at hh
    exact_mod_cast hh
  have hnU := hcount hUp (by omega : k + 35 ≤ 2 * g + 12 * k + 304)
  have hnD := hcount hDown (by omega : 4 * k + 99 ≤ 2 * g + 12 * k + 304)
  have hnB : scalarGridDepth R k ≤ cap := hcount le_rfl (by omega : 58 * k + 2058 ≤ 2 * g + 12 * k + 304)
  have hpc : blockPriceCap R k ≤ cap := cap_pow_le (by omega)
  have hnc : blockNumeratorCap R k g ≤ cap := cap_pow_le (by omega)
  have hrc : scalarGridPower R k ≤ cap := cap_pow_le (by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.prod (WordMetric.list hlen hfit)
      (WordMetric.prod (WordMetric.prod (WordMetric.nat (hS.trans (cap_pow_le (by omega)))) hr)
        (WordMetric.prod (WordMetric.nat hpc) (WordMetric.nat hnc))))
      (WordMetric.prod hB (WordMetric.prod hh (WordMetric.prod (WordMetric.nat hrc)
        (WordMetric.prod (WordMetric.nat hnU) (WordMetric.prod (WordMetric.nat hnD) (WordMetric.nat hnB))))))
  · rw [BlockSolve.code_length]
    change 9 * rows.length + 18 ≤ cap
    have hm1 := blockMagnitude_ge hR k
    have hcode : ((9 * rows.length + 18 : Nat) : ℝ) ≤ 27 * blockMagnitude R k := by push_cast; linarith
    have h27 : 27 * blockMagnitude R k ≤ B0 ^ (4 * k + 105) := by
      calc
        _ ≤ B0 ^ 5 * blockMagnitude R k := mul_le_mul_of_nonneg_right
          (constant_le_power hB0 (by norm_num)) (by linarith)
        _ = _ := by unfold blockMagnitude B0; rw [← pow_add, show 5 + (4 * k + 100)=4 * k + 105 by omega]
    have h' := hcode.trans (h27.trans (pow_le_pow_right₀ (by linarith : 1 ≤ B0) (by omega : 4 * k + 105≤2 * g + 12 * k + 304)))
    rw [← gridAt_cast R] at h'
    exact_mod_cast h'

/-- Complete local work and chosen TD word - size bound. -/
theorem blockCall_work {R : ℝ} {k g : Nat} {x : BlockSolve.Input}
    (h : inputMetric x ≤ blockMetricCap R k g) :
    Control.total BlockSolve.work x ≤ let b := (2 * g + 12 * k + 304) * scaleBits R
      x.1.1.length * (6 * b + 41) + 8 * b + 67 + (x.2.2.2.2.2.2 + 1) * (12 * b + 31) :=
  BlockSolve.work_le_bits x h

theorem blockCall_wordSize {R : ℝ} {k g : Nat} {x : BlockSolve.Input}
    (h : inputMetric x ≤ blockMetricCap R k g)
    {Instruction : Nat → Type*} {PC : Type*} [Fintype PC]
    (alg : TDAlgorithm Instruction PC BlockSolve.Input Parts) {scale : ℕ}
    (hbits : ∀ y, alg.wordBits y ≤ scale * TDMachine.logInputSize y) :
    alg.wordSize x ≤ alg.width + scale * ((2 * g + 12 * k + 304) * scaleBits R + 1) :=
  WordMetric.wordSize_le alg hbits x h

end BlockFlow.Ipm.Driver
