import BlockFlow.Ipm.Nonlinear.Cache.Live.Response
import BlockFlow.Ipm.Nonlinear.Refine.Approx
import Engine.SignedRatio

/-! # Rounding a certified block response to the retained trial grid -/
namespace BlockFlow.Rbcd.BlockSolver.GridResponse
open BlockFlow.Gen Engine.FixedGrid
open SaddleSystem Finset

variable {S : SaddleSystem} {r : Fin S.N→ℝ} {v : Fin S.p→ℝ} {i : Fin S.q}
  {w u : Fin S.N→ℝ} {M ρ L ω k : ℝ}

-- The trial stores untouched coordinates literally. The solver result
-- is rounded only on the selected block, toward zero.
noncomputable def rounded (n : Nat) (r u : Fin S.N→ℝ) (i : Fin S.q) (c : Fin S.N) :=
  if S.blk c=i then value n (truncateReal n (u c)) else r c

theorem rounded_off (n : Nat) (c : Fin S.N) (hc : S.blk c≠i) :
    rounded n r u i c=r c := by simp [rounded,hc]

theorem rounded_bound {n : Nat} (hn : 0 < n) (hr : ∀ c, |r c|≤M) (hu : ∀ c, |u c|≤M) :
    ∀ c, |rounded n r u i c|≤M := by
  intro c
  unfold rounded
  split
  · exact (truncateReal_bound hn _).1.trans (hu c)
  · exact hr c

/-- A common distance cap from domain regularity and the requested
block equation tolerance. -/
noncomputable def distanceCap (ρ L ω : ℝ) := min ρ (ω/(1+L))

noncomputable def solveTolerance (M k ρ L ω : ℝ) :=
  distanceCap ρ L ω / (2*(1+M)*k)

noncomputable def gridBits (ρ L ω : ℝ) := scaleBits (2/distanceCap ρ L ω)

theorem distanceCap_pos (hρ : 0 < ρ) (hL : 0≤L) (hω : 0<ω) :
    0 < distanceCap ρ L ω := by unfold distanceCap; positivity

theorem solveTolerance_pos (hM : 0≤M) (hk : 1≤k) (hρ : 0 < ρ) (hL : 0≤L) (hω : 0<ω) :
    0 < solveTolerance M k ρ L ω := by
  unfold solveTolerance
  positivity [distanceCap_pos hρ hL hω]

theorem gridBits_enough (hρ : 0 < ρ) (hL : 0≤L) (hω : 0<ω) {n : Nat}
    (hn : 2^gridBits ρ L ω ≤ n) :
    0 < n ∧ 1/(n:ℝ) ≤ distanceCap ρ L ω/2 := by
  have hδ := distanceCap_pos hρ hL hω
  have hn0 := Nat.zero_lt_one.trans_le (Nat.one_le_two_pow.trans hn)
  have h := (le_dyadicScale (2/distanceCap ρ L ω)).trans
    (show dyadicScale (2/distanceCap ρ L ω) ≤ (n:ℝ) by change (2:ℝ)^gridBits ρ L ω ≤ n; exact_mod_cast hn)
  have h' := (div_le_iff₀ hδ).mp h
  refine ⟨hn0,(div_le_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn0)).mpr ?_⟩
  linarith only [h',show distanceCap ρ L ω/2*(n:ℝ)=
    (n:ℝ)*distanceCap ρ L ω/2 by ring]

/-- If the selected block is solved to the tightened tolerance and
then rounded toward zero on a sufficiently fine grid, its residual
test holds at the original target. The proof only needs the existing
anchored regularity at the exact response. -/
-- Sketch: the original response-to-distance theorem plus one unit
-- of grid error bounds every selected coordinate's displacement.
-- Restrict both responses, apply the anchored local slope, and
-- compare to the exact block equation.
theorem rounded_response {n : Nat} (hr : S.Dom r) (hw : S.IsBlockResponse r v i w)
    (hreg : Regular S i w ρ L) (hM : 0≤M) (hk : 1≤k) (hkdim : (S.blockDim i : ℝ)≤k)
    (hω : 0<ω) (hn : 2^gridBits ρ L ω≤ n)
    (hu : S.IsApproxBlockResponse r v i (solveTolerance M k ρ L ω) u)
    (hrb : ∀ c, |r c|≤M) (hwb : ∀ c, |w c|≤M) (hub : ∀ c, |u c|≤M) :
    S.IsApproxBlockResponse r v i ω (rounded n r u i) ∧ ∀ c, |rounded n r u i c|≤M := by
  let δ := distanceCap ρ L ω
  let a := rounded n r u i
  have hδ : 0<δ := distanceCap_pos hreg.radius_pos hreg.lip_nonneg hω
  have htol := solveTolerance_pos hM hk hreg.radius_pos hreg.lip_nonneg hω
  obtain ⟨hn0,hnδ⟩ := gridBits_enough hreg.radius_pos hreg.lip_nonneg hω hn
  have hc := Ipm.Nonlinear.Refine.approx_close_one htol.le hM hu hw
    (fun c _=>hub c) (fun c _=>hwb c)
  have hsum : (∑ c with S.blk c=i, |u c-w c|)≤δ/2 := calc
    _ ≤ _ := hc
    _ ≤ (1+M)*k*solveTolerance M k ρ L ω := by gcongr
    _ = _ := by
      unfold solveTolerance δ
      have h : 0<2*(1+M)*k := by positivity
      field_simp [h.ne',show (1+M)≠0 by positivity,show k≠0 by positivity]
  have hclose (c : Fin S.N) (hc : S.blk c=i) : |a c-w c|≤δ := by
    have hu' := (single_le_sum (f:=fun c=>|u c-w c|) (fun _ _=>abs_nonneg _)
      (mem_filter.mpr ⟨mem_univ _,hc⟩)).trans hsum
    have ht : |a c-u c|≤δ/2 := by
      unfold a rounded
      rw [if_pos hc]
      exact (truncateReal_bound hn0 _).2.le.trans hnδ
    exact (abs_sub_le (a c) (u c) (w c)).trans (by linarith)
  have hrest (c : Fin S.N) : |restrict S i a c-restrict S i w c|≤δ := by
    by_cases hc : S.blk c=i
    · simpa [restrict,hc] using hclose c hc
    · simp [restrict,hc,hδ.le]
  have hρ : δ≤ρ := min_le_left _ _
  have hd := hreg.interior (restrict S i a) (fun c=>(hrest c).trans hρ)
  have hf := hreg.lip (restrict S i a) hd (fun c=>(hrest c).trans hρ) δ hrest
  refine ⟨⟨?_,fun c hc=>rounded_off n c hc,?_⟩,rounded_bound hn0 hrb hub⟩
  · intro c
    by_cases hc : S.blk c=i
    · simpa [restrict,hc] using hd c
    · rw [rounded_off n c hc]
      exact hr c
  · intro c hc
    have hrateg := rate_ge_one S i r v ⟨c,hc⟩
    have hrate : 0<S.blockRate r v i := zero_lt_one.trans_le hrateg
    have haF : S.F a c=S.F (restrict S i a) c := S.F_local _ _ c
      (fun j hj=>by simp [restrict,hj.trans hc])
    have hwF : S.F w c=S.F (restrict S i w) c := S.F_local _ _ c
      (fun j hj=>by simp [restrict,hj.trans hc])
    have hF : |S.F a c-S.F w c|≤L*δ := by rw [haF,hwF]; exact hf c
    have hH := (Gen.BregGrid.H_lipschitz (a c) (w c)).trans (hclose c hc)
    have hdiv : |S.F a c/S.blockRate r v i-S.F w c/S.blockRate r v i|≤L*δ := by
      rw [← sub_div,abs_div,abs_of_pos hrate]
      exact (div_le_self (abs_nonneg _) hrateg).trans hF
    have htol' : (1+L)*δ≤ω := by
      have h := (le_div_iff₀ (show 0<1+L by positivity [hreg.lip_nonneg])).mp
        (show δ≤ω/(1+L) from min_le_right _ _)
      simpa [mul_comm] using h
    change |(H (a c)+S.F a c/S.blockRate r v i)-
      (H (r c)+(S.Mv (S.predict r v) c-S.mu*H (r c))/S.blockRate r v i)|≤ω
    rw [← hw.2.2 c hc,add_sub_add_comm]
    exact ((abs_add_le _ _).trans (add_le_add hH hdiv)).trans (by linarith)

-- Sketch: the stored vector writes exactly one canonical numerator
-- per selected coordinate and preserves all other original words.
noncomputable def roundedWords (n : Nat) (old : Fin S.N→Parts)
    (u : Fin S.N→ℝ) (i : Fin S.q) (c : Fin S.N) : Parts :=
  if S.blk c=i then truncateReal n (u c) else old c

theorem roundedWords_eq (n : Nat) (old : Fin S.N→Parts)
    (u : Fin S.N→ℝ) (i : Fin S.q) :
    (fun c=>value n (roundedWords n old u i c))=rounded n (fun c=>value n (old c)) u i := by
  funext c
  unfold roundedWords rounded
  split <;> rfl

theorem roundedWords_canonical (n : Nat) (old : Fin S.N→Parts)
    (u : Fin S.N→ℝ) (i : Fin S.q) (hold : ∀ c, canonical (old c)) :
    ∀ c, canonical (roundedWords n old u i c) := by
  intro c
  unfold roundedWords
  split
  · exact truncateReal_canonical n _
  · exact hold c

-- The actual rational postprocessor uses one signed quotient on
-- each emitted response. No conversion of an arbitrary real is needed.
theorem ratio_round (n : Nat) (u : Fin S.N→ℝ) (nums : Fin S.N→Engine.SignedRatio.Ratio)
    (hrep : ∀ c,S.blk c=i→Engine.SignedRatio.model (nums c)=u c) (old : Fin S.N→Parts) :
    (fun c=>if S.blk c=i then Engine.SignedRatio.convert n (nums c) else old c)=
      roundedWords n old u i := by
  funext c
  unfold roundedWords
  split
  · rw [Engine.SignedRatio.convert_eq,hrep _ (by assumption)]
  · rfl

end BlockFlow.Rbcd.BlockSolver.GridResponse
