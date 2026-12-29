import BlockFlow.Ipm.Driver.GridBlockFinite
import BlockFlow.Rbcd.Scalar.GridResponseRegion
import BlockFlow.Rbcd.Budget.Rate

/-! Local contracts discharged for actual finite state and primitive
static truncation, rather than a supplied approximate response map.
The mathematical output functions are the views of the compiled
selected root, predictor and sparse corrected-price kernels. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Impl Engine.FixedGrid Engine.FixedGrid.Price Finset

variable {S : SaddleSystem}

/-- The common finite state view used by the sparse algorithms. -/
abbrev FiniteState (S : SaddleSystem) := (Fin S.N → Parts) × (Fin S.p → Parts)

noncomputable def decoded (n : Nat) (st : FiniteState S) : (Fin S.N → ℝ) × (Fin S.p → ℝ) :=
  (fun c => value n (st.1 c),fun j => value n (st.2 j))

noncomputable def finiteRoot (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (i : Fin S.q) : Parts :=
  BlockSolve.solve (finiteBlockCall a d R k g n U s Bmin Bmax st.1 st.2 i)

noncomputable def finiteStep (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) :
    Fin (S.p + S.q) → FiniteState S := Fin.addCases
      (fun j => (st.1,Function.update st.2 j (cachedPredict (finitePredInput S R k n st.1 st.2 j))))
      (fun i =>
        let x := finiteBlockCall a d R k g n U s Bmin Bmax st.1 st.2 i
        let y := BlockSolve.solve x
        (Function.update st.1 (d.coord i) y,
          finiteBlockPrice S d R k g n st.1 st.2 i y (finiteBlockRate x)))

/-- Every dynamic price remains canonical. -/
theorem finiteStep_canonical (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S)
    (hc : ∀ j, canonical (st.2 j)) (l : Fin (S.p + S.q)) (j : Fin S.p) :
    canonical ((finiteStep a d R k g n U s Bmin Bmax st l).2 j) := by
  refine Fin.addCases (motive := fun l => canonical ((finiteStep a d R k g n U s Bmin Bmax st l).2 j)) ?_ ?_ l
  · intro j'
    simp only [finiteStep,Fin.addCases_left,Function.update_apply]
    split
    · exact Dyadic.inverse_canonical _ _ _
    · exact hc j
  · intro i
    simp only [finiteStep,Fin.addCases_right]
    unfold finiteBlockPrice
    split
    · exact hc j
    · exact Dyadic.inverse_canonical _ _ _

/-- The decoded primal output is exactly the block response used by
the numerical drift proof. Price-only steps retain the current primal. -/
theorem finiteStep_primal (a : ScalarData S) (d : SysData ℝ S.N S.p S.q)
    (R : ℝ) (k g n : Nat) (U s Bmin Bmax : ℝ) (st : FiniteState S) (l : Fin (S.p + S.q)) :
    let approx := fun i => finiteResponse d n st.1 i (finiteRoot a d R k g n U s Bmin Bmax st i)
    (decoded n (finiteStep a d R k g n U s Bmin Bmax st l)).1 =
      (S.optStep approx (decoded n st).1 (decoded n st).2 l).1 := by
  intro approx
  refine Fin.addCases (motive := fun l => (decoded n (finiteStep a d R k g n U s Bmin Bmax st l)).1 =
    (S.optStep approx (decoded n st).1 (decoded n st).2 l).1) ?_ ?_ l
  · intro j; simp only [finiteStep,SaddleSystem.optStep,Fin.addCases_left,SaddleSystem.priceStep]; rfl
  · intro i
    simp only [finiteStep,SaddleSystem.optStep,Fin.addCases_right,SaddleSystem.blockStep]
    funext c
    unfold decoded approx finiteResponse finiteRoot
    simp only [Function.update_apply]
    split <;> rfl

/-- Public scalar local parameters and initial bounds imply the actual
finite response and price contracts at every decoded canonical state
in the stopping region. -/
theorem finiteStep_contracts (a : ScalarData S) {d : SysData ℝ S.N S.p S.q} (hd : d.Rep S)
    {R U Bmin Bmax ε : ℝ} {k g n s : Nat} (hR : 2 ≤ R)
    {rs : Fin S.N → ℝ} {vs : Fin S.p → ℝ} (hu : Initial S rs vs U)
    (hUB : U ≤ dyadicScale R ^ (k+20)) (hs : (s : ℝ) ≤ dyadicScale R ^ (k+2))
    (hrow : ∀ c, ∑ j, |S.M c j| ≤ s)
    (hh : 1/dyadicScale R^85 ≤ a.h) (hhmax : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax) (hmin : 1/dyadicScale R^(k+10) ≤ Bmin)
    (hmax : Bmax ≤ dyadicScale R^87) (hε : 1/dyadicScale R^(33*k+1366) ≤ ε)
    (hgrid : blockGridMin R k ≤ n) (hgu : n ≤ BlockFlow.Ipm.GridTrim.gridAt R g)
    (st : FiniteState S) (hc : ∀ j, canonical (st.2 j))
    (hr : S.Dom (decoded n st).1)
    (hreg : (∑ c, |(decoded n st).1 c|) + ∑ j, |(decoded n st).2 j| < cutoff U)
    (resp : Fin S.q → Fin S.N → ℝ) (hresp : ∀ i, S.IsBlockResponse (decoded n st).1 (decoded n st).2 i (resp i)) :
    let approx := fun i => finiteResponse d n st.1 i (finiteRoot a d R k g n U s Bmin Bmax st i)
    (∀ i, S.IsApproxBlockResponse (decoded n st).1 (decoded n st).2 i (a.rootError (cutoff U) ε) (approx i)) ∧
    (∀ i c, |approx i c| ≤ a.responseBound (cutoff U)) ∧
    (∀ l j, |(decoded n (finiteStep a d R k g n U s Bmin Bmax st l)).2 j -
      (S.optStep approx (decoded n st).1 (decoded n st).2 l).2 j| ≤ priceGridError R k) := by
  classical
  let B := dyadicScale R
  let M := blockMagnitude R k
  let Y := a.priceBound (cutoff U)
  let r := (decoded n st).1
  let v := (decoded n st).2
  intro approx
  have hB : 2≤B := hR.trans (le_dyadicScale R)
  have hY : Y ≤ M := (scalar_priceBound_power a hB hu.one_le hUB hu.dim hh).trans
    (pow_le_pow_right₀ (by linarith) (by omega))
  have hcut : cutoff U ≤ Y := (a.responseBound_cover _).trans (a.responseBound_le_priceBound _)
  have hUY : U≤Y := by unfold cutoff at hcut; linarith [hu.one_le]
  have hUM := hUY.trans hY
  have hN : (S.N : ℝ)≤M := (show (S.N : ℝ)≤U by linarith [hu.dim,Nat.cast_nonneg (α := ℝ) S.p]).trans hUM
  have hp : (S.p : ℝ)≤M := (show (S.p : ℝ)≤U by linarith [hu.dim,Nat.cast_nonneg (α := ℝ) S.N]).trans hUM
  have hrM (c : Fin S.N) : |r c| ≤ M := by
    have h := single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    have hv0 : 0≤∑ j, |v j| := by positivity
    change (∑ c, |r c|) + ∑ j, |v j| < cutoff U at hreg
    linarith
  have hvM (j : Fin S.p) : |v j| ≤ M := by
    have h := single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have hr0 : 0≤∑ c, |r c| := by positivity
    change (∑ c, |r c|) + ∑ j, |v j| < cutoff U at hreg
    linarith
  have hgM (j : Fin S.p) : |S.g j| ≤ M := (single_le_sum (f := fun j => |S.g j|)
    (fun _ _ => abs_nonneg _) (mem_univ j)).trans (hu.price.trans hUM)
  have hf (c : Fin S.N) : |S.F 0 c| ≤ U := (single_le_sum (f := fun c => |S.F 0 c|)
    (fun _ _ => abs_nonneg _) (mem_univ c)).trans hu.primal
  have hfM (c : Fin S.N) := (hf c).trans hUM
  have hpred (j : Fin S.p) : |S.predict r v j| ≤ M := by
    have h := a.grid_price_option_bound hr hreg resp hresp j j
    simpa [SaddleSystem.priceStep] using h.trans ((a.responseBound_le_priceBound _).trans hY)
  have hk : ∀ i, (S.blockDim i : ℝ)≤1 := fun i => by
    simp [SaddleSystem.blockDim,rep_blk_filter_eq_singleton S d hd i]
  have hrate (i : Fin S.q) := hu.blockRate_le hrow (Nat.cast_nonneg _) hk r v hreg i
  have hepos : 0<ε := (by positivity : 0<1/B^(33*k+1366)).trans_le hε
  have hround (i : Fin S.q) := finiteBlockCall_rounded a hd (U := U) (s := s) (Bmin := Bmin) (Bmax := Bmax) hR hgrid hgu st.1 st.2 hc i
    hrM hvM hgM hfM hpred hN hp
  have hroot (i : Fin S.q) : S.IsApproxBlockResponse r v i (a.rootError (cutoff U) ε) (approx i) ∧
      ∀ c, |approx i c| ≤ a.responseBound (cutoff U) := by
    let x := finiteBlockCall a d R k g n U s Bmin Bmax st.1 st.2 i
    have hvalid : ScalarValid (BlockSolve.rootInput x) (BlockSolve.solve x) := scalar_valid _
    exact blockGridCall_response a hd hR hu.one_le hUB hu.dim hs hh hhmax hb hmin hmax hε hf hr hreg i
      (hrate i) hgrid (hround i) hvalid
  have hregion := a.grid_response_region hd hr hreg hepos resp approx hresp (fun i => (hroot i).1)
    (fun i => (hroot i).2)
  refine ⟨fun i => (hroot i).1,fun i => (hroot i).2,?_⟩
  intro l j
  refine Fin.addCases (motive := fun l => |(decoded n (finiteStep a d R k g n U s Bmin Bmax st l)).2 j -
      (S.optStep approx r v l).2 j| ≤ priceGridError R k) ?_ ?_ l
  · intro j'
    simp only [finiteStep,decoded,SaddleSystem.optStep,Fin.addCases_left,SaddleSystem.priceStep,Function.update_apply]
    by_cases he : j=j'
    · subst j'
      simp only [if_pos rfl]
      exact finitePredict_approx hd hR hgrid st.1 st.2 hrM hvM hgM hN hpred j
    · simp only [if_neg he]
      change |v j - v j| ≤ _
      rw [sub_self,abs_zero]
      exact (priceGrid_bounds hR k).2.2.2.2.1
  · intro i
    let x := finiteBlockCall a d R k g n U s Bmin Bmax st.1 st.2 i
    have hrateGrid := finiteBlockRate_approx a hR (x := x) rfl (hround i)
    have hpr (j : Fin S.p) : |(S.blockStep r v i (approx i)).2 j| ≤ M :=
      (hregion.2.2.2.1 i j).trans hY
    have hy : |value n (BlockSolve.solve x)| ≤ M := by
      have h := (hroot i).2 (d.coord i)
      change |Function.update r (d.coord i) (value n (BlockSolve.solve x)) (d.coord i)| ≤ _ at h
      rw [Function.update_self] at h
      exact h.trans ((a.responseBound_le_priceBound _).trans hY)
    simp only [finiteStep,decoded,SaddleSystem.optStep,Fin.addCases_right]
    exact finiteBlockPrice_approx hd hR hgrid hgu st.1 st.2 hc i (BlockSolve.solve x) (finiteBlockRate x)
      (hrM _) hvM hy hrateGrid hpr j

end BlockFlow.Ipm.Driver
