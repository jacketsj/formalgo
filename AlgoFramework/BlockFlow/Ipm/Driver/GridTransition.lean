import BlockFlow.Ipm.Driver.GridFiniteStep
import Engine.FixedGridBlockTransition
import BlockFlow.Rbcd.Scalar.GridSampler.CacheUpdate

/-! The complete compiled arithmetic transition's sparse row output
is exactly the representation of the finite trial step. Its corrected
price, updated exact column cache and both new leaves are reported per
original supported column; the singleton primal leaf is reported once.
The old state determines the input through primitive sparse reads. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Impl
open BlockFlow.Rbcd.Budget Engine.FixedGrid Engine.FixedGrid.Price Finset
variable {S : SaddleSystem}

noncomputable def finiteTransitionInput (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q) : BlockTransition.Input :=
  (finiteUpdateRows S d n st.1 st.2 i,finiteBlockHeader S d n st.1 i,
    blockPriceCap R k,blockNumeratorCap R k g,truncateReal n (a.B (d.coord i)),truncateReal n a.h,
    scalarGridPower R k,ScalarData.upCap (cutoff U),
    ScalarData.downCap (cutoff U) U (rate U s) Bmin Bmax,scalarGridDepth R k)

theorem transition_solverInput (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q) :
    BlockTransition.solverInput (finiteTransitionInput a d R k g n U s Bmin Bmax st i) =
      finiteBlockCall a d R k g n U s Bmin Bmax st.1 st.2 i := by
  have h : (finiteUpdateRows S d n st.1 st.2 i).map BlockTransition.observedRow =
      finiteSolverRows S d n st.1 st.2 i := by
    unfold finiteUpdateRows finiteSolverRows
    rw [List.map_ofFn]
    rfl
  unfold BlockTransition.solverInput finiteTransitionInput finiteBlockCall blockGridCall
  change BlockTransition.solverInputWith _ (List.map BlockTransition.observedRow
    (finiteUpdateRows S d n st.1 st.2 i)) = _
  rw [h]
  rfl

/-- Exact decoded block output and all new stored finite summaries. -/
theorem finiteTransition_eq (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q) :
    let r'v' := finiteStep a d R k g n U s Bmin Bmax st (Fin.natAdd S.p i)
    let columns := List.ofFn fun l : Fin (d.rowLen (d.coord i)) =>
      let j := d.rowCol (d.coord i) l
      Updates.columnUpdate j.val n (r'v'.2 j) (truncateReal n (S.g j))
        (finiteColumnTotal S n j) (finiteColumnCache S n r'v'.1 j)
    BlockTransition.transition (finiteTransitionInput a d R k g n U s Bmin Bmax st i) =
      (r'v'.1 (d.coord i),columns,
        blockLeaf n (r'v'.1 (d.coord i)) (truncateReal n (S.F 0 (d.coord i)))) := by
  intro next columns
  let r := st.1
  let v := st.2
  let x := finiteBlockCall a d R k g n U s Bmin Bmax r v i
  let y := BlockSolve.solve x
  let rg := finiteBlockRate x
  let c := d.coord i
  let common : Updates.Common := (n,blockPriceCap R k,blockNumeratorCap R k g,r c,y,rg,truncateReal n (S.F 0 c))
  have hnext : next = (Function.update r c y,finiteBlockPrice S d R k g n r v i y rg) := by
    unfold next finiteStep
    rw [Fin.addCases_right]
  have hnext' : next.1 c = y := by
    rw [hnext]
    exact Function.update_self c y r
  have hcall := transition_solverInput a d R k g n U s Bmin Bmax st i
  unfold BlockTransition.transition
  rw [hcall]
  change (y,Updates.blockUpdate (finiteUpdateRows S d n r v i,common)) = _
  rw [hnext']
  unfold Updates.blockUpdate
  apply congrArg (fun cols => (y,cols,blockLeaf n y (truncateReal n (S.F 0 c))))
  unfold finiteUpdateRows columns
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext l
  let j := d.rowCol c l
  let row : Updates.Row := (j.val,truncateReal n (S.M c j),v j,truncateReal n (S.g j),
    finiteColumnTotal S n j,finiteColumnCache S n r j)
  have hsup : S.M c j ≠ 0 := (hd.2.2.2.1 c j).mpr ⟨l,rfl⟩
  have hcache : Updates.newCache common row = finiteColumnCache S n next.1 j := by
    rw [hnext]
    exact finiteColumnCache_update S n r c y j
  have hv' : correctPrice (Updates.correctionInput common row) = next.2 j := by
    rw [hnext]
    change _ = finiteBlockPrice S d R k g n r v i y rg j
    unfold finiteBlockPrice
    rw [if_neg hsup]
    rfl
  change Updates.blockRow common row = Updates.columnUpdate j.val n (next.2 j)
    (truncateReal n (S.g j)) (finiteColumnTotal S n j) (finiteColumnCache S n next.1 j)
  unfold Updates.blockRow Updates.finishRow
  rw [hcache,hv']

/-- On an unsupported column the primal-coordinate write cannot
change the exact column cache. A sparse scatter therefore need not
visit these columns. -/
theorem finiteColumnCache_offSupport (S : SaddleSystem) (n : Nat) (r : Fin S.N → Parts)
    (c : Fin S.N) (y : Parts) (j : Fin S.p) (hm : S.M c j=0) :
    finiteColumnCache S n (Function.update r c y) j = finiteColumnCache S n r j := by
  rw [← finiteColumnCache_update S n r c y j,hm]
  have hz : truncateReal n 0 = (0,0) := by simp [truncateReal]
  rw [hz]
  let z := finiteColumnCache S n r j
  have hc : canonical z.1 := Dot.totals_canonical _ _
  change Dot.replaceTotals n z ((0,0),r c,r c) ((0,0),y,y)=z
  have hdot (p : Parts) : Dot.rowDot ((0,0),p,p) = (0,0) := by
    simp [Dot.rowDot,rawMul,Engine.FixedGrid.normalize]
  have hw (p : Parts) : Dot.rowWeight n ((0,0),p,p) = 0 := by
    simp [Dot.rowWeight,Engine.FixedGrid.normalize,magnitude]
  unfold Dot.replaceTotals
  rw [hdot,hdot,hw,hw]
  exact Prod.ext (by
    change add (sub z.1 (0,0)) (0,0)=z.1
    have h1 : sub z.1 (0,0) = z.1 := by
      unfold sub
      simpa only [Nat.add_zero] using canonical_normalize z.1 hc
    have h2 : add z.1 (0,0) = z.1 := by
      unfold add
      simpa only [Nat.add_zero] using canonical_normalize z.1 hc
    rw [h1,h2]) (by simp)

end BlockFlow.Ipm.Driver
