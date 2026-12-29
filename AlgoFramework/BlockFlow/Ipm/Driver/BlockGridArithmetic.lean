import BlockFlow.Ipm.Driver.BlockGridSettings
import BlockFlow.Rbcd.Scalar.GridBlockCoeffs
import BlockFlow.Gen.BregGrid.BlockWord

/-! The public working grid pays for internally computed cached
predictions, the sparse row sums, and the scalar coefficient row.
All analytical errors are derived from the primitive rounding and
exact finite column - cache relation before the scalar root is called. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Impl Engine.FixedGrid Engine.FixedGrid.Price

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

set_option maxRecDepth 4096 in
-- Public power exponents in the conservative numerical envelope.
/-- Instantiate the per-row arithmetic proof at the public scale. The
cache premise follows from `cachedApprox_of_column` on an exactly
maintained finite column pair. -/
theorem blockGrid_rows {R : ℝ} {k : Nat} (hR : 2 ≤ R)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (i : Fin S.q) (x : BlockData.Input)
    (hlen : x.1.length = d.rowLen (d.coord i))
    (hcoeff : ∀ l : Fin (d.rowLen (d.coord i)),
      |value (BlockData.baseHeader x).1 (BlockData.rowAt x l.val).1 - d.rowVal (d.coord i) l| ≤
        blockGridError R k)
    (hcurrent : ∀ l : Fin (d.rowLen (d.coord i)),
      |value (BlockData.baseHeader x).1 (BlockData.rowAt x l.val).2.1 - v (d.rowCol (d.coord i) l)| ≤
        blockGridError R k)
    (hcache : ∀ l : Fin (d.rowLen (d.coord i)),
      (predictParams S r v (d.rowCol (d.coord i) l)).Approx
        (cachedPrepare (BlockData.predictorInput x (BlockData.rowAt x l.val))) (blockGridError R k)
        (3 * (blockMagnitude R k) ^ 2 * blockGridError R k) (4 * (blockMagnitude R k) ^ 2 * blockGridError R k)
        (blockMagnitude R k) ((blockMagnitude R k) ^ 3))
    (hM : ∀ l : Fin (d.rowLen (d.coord i)), |d.rowVal (d.coord i) l| ≤ blockMagnitude R k ∧
      |v (d.rowCol (d.coord i) l)| ≤ blockMagnitude R k ∧
      |S.predict r v (d.rowCol (d.coord i) l)| ≤ blockMagnitude R k)
    (hcap : blockPriceCap R k ≤ BlockData.priceCap x) :
    GridRows d r v i x (blockGridError R k) (3 * (blockMagnitude R k) ^ 2 * blockGridError R k)
      (4 * (blockMagnitude R k) ^ 2 * blockGridError R k) (blockMagnitude R k) ((blockMagnitude R k) ^ 3)
      (predictedError R k) := by
  let M := blockMagnitude R k
  let q := blockGridError R k
  let ed := 3 * M ^ 2 * q
  let ew := 4 * M ^ 2 * q
  let E := PriceParams.exponentError q ed ew M (M ^ 3)
  have hM1 := blockMagnitude_ge hR k
  have hM0 : 0 ≤ M := by linarith
  have hB0 : 0 ≤ dyadicScale R := by linarith [le_dyadicScale R]
  have hq : 0 ≤ q := div_nonneg zero_le_one (pow_nonneg hB0 _)
  have hbudget := blockGrid_budget hR k
  have hE : E ≤ 4096 * M ^ 5 * q := (PriceParams.error_le_power hM1 hq hbudget.2.2.2.1
    (show ed ≤ 3 * M ^ 2 * q by rfl) (show ew ≤ 4 * M ^ 2 * q by rfl) (by unfold ew; positivity) le_rfl).1
  have hE0 : 0 ≤ E := by unfold E PriceParams.exponentError PriceParams.numError PriceParams.rateError ed ew; positivity
  have hc : 2 * (1 + M) ≤ (BlockData.priceCap x : ℝ) := (blockPriceCap_enough hR k).trans (by exact_mod_cast hcap)
  have hp : 2 * (1 + M) * E ≤ predictedError R k := by
    calc
      _ ≤ (4 * M) * (4096 * M ^ 5 * q) := mul_le_mul (by linarith) hE hE0 (by positivity)
      _ = _ := by unfold predictedError; change _ = 16384 * M ^ 6 * q; ring
  exact ⟨hlen,fun l => (hcoeff l).trans hbudget.2.2.1,fun l => (hcurrent l).trans hbudget.2.2.1,
    hcache,fun l => (hM l).1,fun l => (hM l).2.1,fun l => (hM l).2.2,
    hE.trans hbudget.2.2.2.2,hE0,hc,hp⟩

set_option maxRecDepth 4096 in
-- Public dyadic scale powers in the coefficient precision choice.
/-- The composed finite word input's internally computed scalar
coefficients fit the original root solver's reference accuracy. -/
theorem blockGrid_coefficients (a : ScalarData S) (hd : d.Rep S) {R : ℝ} {k : Nat} (hR : 2 ≤ R)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (i : Fin S.q) (x : BlockSolve.Input)
    (hrows : GridRows d r v i x.1 (blockGridError R k)
      (3 * (blockMagnitude R k) ^ 2 * blockGridError R k) (4 * (blockMagnitude R k) ^ 2 * blockGridError R k)
      (blockMagnitude R k) ((blockMagnitude R k) ^ 3) (predictedError R k))
    (hN : (d.rowLen (d.coord i) : ℝ) ≤ blockMagnitude R k)
    (hgrid : blockGridMin R k ≤ (BlockData.baseHeader x.1).1)
    (hbase : |value (BlockData.baseHeader x.1).1 (BlockData.baseHeader x.1).2.1 - r (d.coord i)| ≤ blockGridError R k)
    (hF0 : |value (BlockData.baseHeader x.1).1 (BlockData.baseHeader x.1).2.2.1 - S.F 0 (d.coord i)| ≤ blockGridError R k)
    (hmu : |value (BlockData.baseHeader x.1).1 (BlockData.baseHeader x.1).2.2.2 - S.mu| ≤ blockGridError R k)
    (hB : |value (BlockData.baseHeader x.1).1 x.2.1 - a.B (d.coord i)| ≤ blockGridError R k)
    (hh : |value (BlockData.baseHeader x.1).1 x.2.2.1 - a.h| ≤ blockGridError R k)
    (hM : |r (d.coord i)| ≤ blockMagnitude R k ∧ |S.F 0 (d.coord i)| ≤ blockMagnitude R k ∧
      |S.mu| ≤ blockMagnitude R k) :
    (a.gridParams r v i d).Rounded (BlockSolve.rootInput x).1 (BlockSolve.rootInput x).2.1
      (blockCoeffsError R k) := by
  let Sg := (BlockData.baseHeader x.1).1
  have hbudget := blockGrid_budget hR k
  have hS : 0 < Sg := (BlockFlow.Ipm.GridTrim.gridAt_pos R _).trans_le hgrid
  have hu := (blockGridError_of_scale hR hgrid).trans hbudget.2.2.1
  exact GridRows.coefficients_round a hd hrows hN hS hu
    (hbase.trans hbudget.2.2.1) (hF0.trans hbudget.2.2.1) (hmu.trans hbudget.2.2.1)
    (hB.trans hbudget.2.2.1) (hh.trans hbudget.2.2.1) hM
    (blockMagnitude_ge hR k) hbudget.2.1 le_rfl

end BlockFlow.Ipm.Driver
