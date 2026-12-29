import BlockFlow.Ipm.Driver.BlockGridCall
import BlockFlow.Rbcd.Scalar.GridColumnExact
import Engine.FixedGridUpdates

/-! Primitive fixed-grid records for a selected block. Static data are
truncated once; dynamic state and column cache are read exactly. The
reference definitions below state the sparse memory invariant and
do not prescribe a full column scan at every update. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Impl BlockFlow.Ipm.GridTrim Engine.FixedGrid Engine.FixedGrid.Price Finset

variable {S : SaddleSystem} {d : SysData ℝ S.N S.p S.q}

noncomputable def finiteUpdateRows (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (n : Nat) (r : Fin S.N → Parts) (v : Fin S.p → Parts) (i : Fin S.q) : List Updates.Row :=
  List.ofFn fun l : Fin (d.rowLen (d.coord i)) =>
    let j := d.rowCol (d.coord i) l
    (j.val,truncateReal n (S.M (d.coord i) j),v j,truncateReal n (S.g j),
      finiteColumnTotal S n j,finiteColumnCache S n r j)

noncomputable def finiteSolverRows (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (n : Nat) (r : Fin S.N → Parts) (v : Fin S.p → Parts) (i : Fin S.q) : List BlockData.Row :=
  List.ofFn fun l : Fin (d.rowLen (d.coord i)) =>
    let j := d.rowCol (d.coord i) l
    (truncateReal n (S.M (d.coord i) j),v j,truncateReal n (S.g j),finiteColumnCache S n r j)

noncomputable def finiteBlockHeader (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (n : Nat) (r : Fin S.N → Parts) (i : Fin S.q) : Header :=
  (n,r (d.coord i),truncateReal n (S.F 0 (d.coord i)),truncateReal n S.mu)

noncomputable def finiteBlockCall (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (r : Fin S.N → Parts) (v : Fin S.p → Parts)
    (i : Fin S.q) : BlockSolve.Input :=
  blockGridCall R k g U s Bmin Bmax (finiteSolverRows S d n r v i) (finiteBlockHeader S d n r i)
    (truncateReal n (a.B (d.coord i))) (truncateReal n a.h)

/-- The public numerator guard cannot alter a canonical dynamic price
within the true state cap. -/
theorem blockClip_eq {R : ℝ} {k g n : Nat} {p : Parts} (hR : 2≤R) (hn : 0<n)
    (hgrid : n≤gridAt R g) (hc : canonical p) (hp : |value n p| ≤ blockMagnitude R k) :
    BlockData.clip (blockNumeratorCap R k g) p = p := by
  let B := dyadicScale R
  have hB : 2≤B := hR.trans (le_dyadicScale R)
  have hn0 : (0 : ℝ)<n := by exact_mod_cast hn
  have hs : (n : ℝ)≤B^g := by rw [← gridAt_cast]; exact_mod_cast hgrid
  have hraw : (magnitude p : ℝ) = |value n p| * n := by
    rw [magnitude_eq_abs p hc]
    unfold value
    rw [abs_div,abs_of_pos hn0]
    field_simp
  have hm : (magnitude p : ℝ)≤B^(4*k+100+g) := by
    rw [hraw]
    exact mul_le_power (by linarith) hp hs hn0.le
  have hb : magnitude p ≤ blockNumeratorCap R k g := by
    have h := hm.trans (pow_le_pow_right₀ (by linarith : 1≤B)
      (show 4*k+100+g≤g+4*k+101 by omega))
    rw [← gridAt_cast R] at h
    exact_mod_cast h
  unfold BlockData.clip magnitude at *
  rw [min_eq_left ((Nat.le_add_right _ _).trans hb),min_eq_left ((Nat.le_add_left _ _).trans hb)]

private theorem solverRow_at (S : SaddleSystem) (d : SysData ℝ S.N S.p S.q)
    (n : Nat) (r : Fin S.N → Parts) (v : Fin S.p → Parts) (i : Fin S.q)
    (l : Fin (d.rowLen (d.coord i))) (a : Header) (cap nc : Nat) :
    BlockData.rowAt (finiteSolverRows S d n r v i,a,cap,nc) l.val =
      let j := d.rowCol (d.coord i) l
      (truncateReal n (S.M (d.coord i) j),v j,truncateReal n (S.g j),finiteColumnCache S n r j) := by
  unfold BlockData.rowAt finiteSolverRows
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using l.isLt),Option.getD_some]
  simp only [List.getElem_ofFn]

/-- Exact grid records satisfy every approximation premise of the
nested coefficient generator. -/
theorem finiteBlockCall_rounded (a : ScalarData S) (hd : d.Rep S) {R U s Bmin Bmax : ℝ}
    {k g n : Nat} (hR : 2≤R) (hgrid : blockGridMin R k≤n) (hgu : n≤gridAt R g)
    (r : Fin S.N → Parts) (v : Fin S.p → Parts) (hc : ∀ j, canonical (v j)) (i : Fin S.q)
    (hr : ∀ c, |value n (r c)|≤blockMagnitude R k) (hv : ∀ j, |value n (v j)|≤blockMagnitude R k)
    (hg : ∀ j, |S.g j|≤blockMagnitude R k) (hf : ∀ c, |S.F 0 c|≤blockMagnitude R k)
    (hpred : ∀ j, |S.predict (fun c => value n (r c)) (fun j => value n (v j)) j|≤blockMagnitude R k)
    (hN : (S.N : ℝ)≤blockMagnitude R k) (hp : (S.p : ℝ)≤blockMagnitude R k) :
    let x := finiteBlockCall a d R k g n U s Bmin Bmax r v i
    (a.gridParams (fun c => value n (r c)) (fun j => value n (v j)) i d).Rounded
      (BlockSolve.rootInput x).1 (BlockSolve.rootInput x).2.1 (blockCoeffsError R k) := by
  let M := blockMagnitude R k
  let q := blockGridError R k
  let rv := fun c => value n (r c)
  let vv := fun j => value n (v j)
  intro x
  have hn : 0<n := (gridAt_pos R _).trans_le hgrid
  have hunit := blockGridError_of_scale hR hgrid
  have hM := blockMagnitude_ge hR k
  have hq1 := (blockGrid_budget hR k).2.2.2.1
  have hq0 : 0≤q := (by positivity : 0≤1/(n : ℝ)).trans hunit
  have hmu : |S.mu|≤M := by rw [abs_of_pos S.mu_pos]; exact S.mu_le_one.trans hM
  have hlen : x.1.1.length = d.rowLen (d.coord i) := by
    change (finiteSolverRows S d n r v i).length = _
    simp [finiteSolverRows]
  have hrow (l : Fin (d.rowLen (d.coord i))) := solverRow_at S d n r v i l
    (finiteBlockHeader S d n r i) (blockPriceCap R k) (blockNumeratorCap R k g)
  have hrow' (l : Fin (d.rowLen (d.coord i))) :
      BlockData.rowAt x.1 l.val = let j := d.rowCol (d.coord i) l
        (truncateReal n (S.M (d.coord i) j),v j,truncateReal n (S.g j),finiteColumnCache S n r j) := hrow l
  have hMrow (l : Fin (d.rowLen (d.coord i))) : |d.rowVal (d.coord i) l|≤M := by
    rw [(hd.2.2.2.2.1 (d.coord i) l).1]
    exact (entry_abs_le_one S _ _).trans hM
  have hcoeff (l : Fin (d.rowLen (d.coord i))) :
      |value (BlockData.baseHeader x.1).1 (BlockData.rowAt x.1 l.val).1-d.rowVal (d.coord i) l|≤q := by
    rw [hrow',(hd.2.2.2.2.1 (d.coord i) l).1]
    exact (truncateReal_bound hn _).2.le.trans hunit
  have hcurrent (l : Fin (d.rowLen (d.coord i))) :
      |value (BlockData.baseHeader x.1).1 (BlockData.rowAt x.1 l.val).2.1-vv (d.rowCol (d.coord i) l)|≤q := by
    rw [hrow']
    change |vv _-vv _|≤q
    simpa using hq0
  have hcache (l : Fin (d.rowLen (d.coord i))) :
      (predictParams S rv vv (d.rowCol (d.coord i) l)).Approx
      (cachedPrepare (BlockData.predictorInput x.1 (BlockData.rowAt x.1 l.val))) q
        (3*M^2*q) (4*M^2*q) M (M^3) := by
    rw [hrow']
    let j := d.rowCol (d.coord i) l
    have hclip := blockClip_eq hR hn hgu (hc j) (hv j)
    change (predictParams S rv vv j).Approx (cachedPrepare
      (blockPriceCap R k,(n,BlockData.clip (blockNumeratorCap R k g) (v j),truncateReal n (S.g j),
        truncateReal n S.mu),finiteColumnCache S n r j)) q (3*M^2*q) (4*M^2*q) M (M^3)
    rw [hclip]
    exact finiteCached_approx hd hn hunit hM hq1 hN r v hr hv hg j _
  have hrows := blockGrid_rows (d := d) hR i x.1 hlen hcoeff hcurrent hcache
    (fun l => ⟨hMrow l,hv _,hpred _⟩) (by rfl)
  have hrowN : (d.rowLen (d.coord i) : ℝ)≤M := by
    have hle : d.rowLen (d.coord i) ≤ S.p := by
      simpa using Fintype.card_le_of_injective (d.rowCol (d.coord i)) (hd.2.2.1 (d.coord i))
    exact (show (d.rowLen (d.coord i) : ℝ)≤S.p by exact_mod_cast hle).trans hp
  exact blockGrid_coefficients a hd hR i x hrows hrowN hgrid (by change |rv _ - rv _| ≤ q; simpa using hq0)
    ((truncateReal_bound hn _).2.le.trans hunit) ((truncateReal_bound hn _).2.le.trans hunit)
    ((truncateReal_bound hn _).2.le.trans hunit) ((truncateReal_bound hn _).2.le.trans hunit)
    ⟨hr _,hf _,hmu⟩

end BlockFlow.Ipm.Driver
