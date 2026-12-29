import BlockFlow.Ipm.Driver.BlockGridArithmetic
import BlockFlow.Ipm.Driver.ScalarGridResponse

/-! Instantiate the composed sparse block word solver at the original
trial's public numerical settings. The computed coefficient error is
supplied by `blockGrid_coefficients`. The resulting primal response
satisfies the original RBCD mathematical predicate and bound. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Impl Engine.FixedGrid Engine.FixedGrid.Price

/-- The complete finite local call uses only row data and cached column
summaries, the scalar barrier data, and public numerical parameters. -/
noncomputable def blockGridCall (R : ℝ) (k g : Nat) (U s Bmin Bmax : ℝ)
    (rows : List BlockData.Row) (h : Header) (B hGrid : Parts) : BlockSolve.Input :=
  ((rows,h,blockPriceCap R k,blockNumeratorCap R k g),B,hGrid,scalarGridPower R k,
    ScalarData.upCap (cutoff U),ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax,
    scalarGridDepth R k)

theorem blockGridCall_rootInput (R : ℝ) (k g : Nat) (U s Bmin Bmax : ℝ)
    (rows : List BlockData.Row) (h : Header) (B hGrid : Parts) :
    let x := blockGridCall R k g U s Bmin Bmax rows h B hGrid
    BlockSolve.rootInput x = scalarGridInput R k h.1 (BlockSolve.rootInput x).2.1
      (ScalarData.upCap (cutoff U)) (ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax) := rfl

variable {S : SaddleSystem} (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}

/-- The actual machine answer, whose scalar coefficients were computed
internally from the sparse cached observations, fits the original
approximate block-response tolerance. The stronger working precision
is independent of the exact response and the selected block. -/
theorem blockGridCall_response (hd : d.Rep S) {R U Bmin Bmax epsilon : ℝ} {s k g : Nat}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R ^ (k + 20))
    (hdim : (S.N : ℝ) + S.p ≤ U) (hs : (s : ℝ) ≤ dyadicScale R ^ (k + 2))
    (hh : 1 / dyadicScale R ^ 85 ≤ a.h) (hhmax : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax) (hmin : 1 / dyadicScale R ^ (k + 10) ≤ Bmin)
    (hmax : Bmax ≤ dyadicScale R ^ 87) (hε : 1 / dyadicScale R ^ (33 * k + 1366) ≤ epsilon)
    (hf : ∀ c, |S.F 0 c| ≤ U) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) (i : Fin S.q)
    (hRle : S.blockRate r v i ≤ rate U s)
    {rows : List BlockData.Row} {h : Header} {B hGrid : Parts} {y : Parts}
    (hgrid : blockGridMin R k ≤ h.1)
    (hround : let x := blockGridCall R k g U s Bmin Bmax rows h B hGrid
      (a.gridParams r v i d).Rounded (BlockSolve.rootInput x).1 (BlockSolve.rootInput x).2.1
        (blockCoeffsError R k))
    (hy : ScalarValid (BlockSolve.rootInput (blockGridCall R k g U s Bmin Bmax rows h B hGrid)) y) :
    let r' := Function.update r (d.coord i) (value h.1 y)
    S.IsApproxBlockResponse r v i (a.rootError (cutoff U) epsilon) r' ∧
      ∀ c, |r' c| ≤ a.responseBound (cutoff U) := by
  let x := blockGridCall R k g U s Bmin Bmax rows h B hGrid
  let c := (BlockSolve.rootInput x).2.1
  have hg := (blockGridMin_finer R k).trans hgrid
  have he := (blockGrid_budget hR k).1
  have hround' : (a.gridParams r v i d).Rounded h.1 c (blockCoeffsError R k) := hround
  have hc := scalarGrid_conditions a hd hR hU hUB hdim hs hh hhmax hb hmin hmax hε hf hreg i
    hRle hg hround' he
  have hy' : ScalarValid (scalarGridInput R k h.1 c (ScalarData.upCap (cutoff U))
      (ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax)) y := hy
  exact scalarGrid_response a hd hr hreg i hy' hc

end BlockFlow.Ipm.Driver
