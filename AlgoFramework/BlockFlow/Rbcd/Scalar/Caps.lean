import BlockFlow.Rbcd.Scalar.Rate

/-!
# Data-dependent caps for all scalar local searches in a trial

The up cap depends only on the trial cutoff, the down cap on the right-side
and rational coefficient bounds. The bisection cap is chosen after the
requested local error. A bound on both response coordinates uses only the
up cap and the exact-step norm bound, so it is independent of accuracy.
-/

namespace BlockFlow.Rbcd.ScalarData

open BlockFlow BlockFlow.Impl SaddleSystem Finset

variable {S : SaddleSystem} (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}

/-- Uniform downward search cap. -/
noncomputable def downCap (Bcut U Rmax Bmin Bmax : ℝ) : ℕ :=
  Gen.halvingsFor (U + Bmax + Rmax * upCap Bcut) Bmin

/-- Bound for old, exact and approximate primal coordinates, and the exact
updated price. The searched lower and upper endpoints are `-1/h` and
`2^upCap` in absolute value. -/
noncomputable def responseBound (Bcut : ℝ) : ℝ :=
  max Bcut (max (7 * (S.N + S.p + Bcut)) (max (1 / a.h) (2 ^ upCap Bcut)))

/-- Requested scalar error ensures coordinate error at most both `ε` and
one, after dividing by the response magnitude bound. -/
noncomputable def rootError (Bcut ε : ℝ) : ℝ := min ε 1 / (1 + a.responseBound Bcut)

/-- Accuracy of bisection, uniform over all local rates and trial states. -/
noncomputable def bisCap (Bcut U Rmax Bmin Bmax ε : ℝ) : ℕ :=
  Gen.halvingsFor
    ((1 + Bmax * a.h * 4 ^ downCap Bcut U Rmax Bmin Bmax / 200) *
      (2 ^ upCap Bcut + 1 / a.h))
    (a.rootError Bcut ε)

theorem responseBound_nonneg (Bcut : ℝ) : 0 ≤ a.responseBound Bcut := by
  unfold responseBound
  exact (by positivity : (0 : ℝ) ≤ 2 ^ upCap Bcut).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem responseBound_cover (Bcut : ℝ) : Bcut ≤ a.responseBound Bcut := le_max_left _ _

theorem rootError_pos (Bcut : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < a.rootError Bcut ε :=
  div_pos (lt_min hε one_pos) (by linarith [a.responseBound_nonneg Bcut])

/-- Uniform down and bisection caps hold for the current block. -/
theorem search_caps (hd : d.Rep S) {Bcut U Rmax Bmin Bmax ε : ℝ}
    (hb : a.Bounds Bmin Bmax) (hRmax : 0 ≤ Rmax) (hε : 0 < ε)
    (hf : ∀ c, |S.F 0 c| ≤ U) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (i : Fin S.q)
    (hRle : S.blockRate r v i ≤ Rmax) :
    let c := d.coord i
    let R := S.blockRate r v i
    |S.F 0 c + a.B c| + R * |rhs S r v c| ≤
        a.B c * 2 ^ downCap Bcut U Rmax Bmin Bmax ∧
      (1 + a.B c * a.h * 4 ^ downCap Bcut U Rmax Bmin Bmax / R) *
        (2 ^ upCap Bcut + 1 / a.h) / 2 ^ a.bisCap Bcut U Rmax Bmin Bmax ε ≤
          a.rootError Bcut ε := by
  intro c R
  let nu := upCap Bcut
  let nd := downCap Bcut U Rmax Bmin Bmax
  let nb := a.bisCap Bcut U Rmax Bmin Bmax ε
  have hR200 : 200 ≤ R := (rate_lower hd r v i).1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR200
  have hρnat := upCap_spec hd hreg i
  change ⌈|rhs S r v c|⌉₊ + 2 ≤ nu at hρnat
  have hρ : |rhs S r v c| ≤ (nu : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈|rhs S r v c|⌉₊ ≤ nu by omega))
  have hA : |S.F 0 c + a.B c| ≤ U + Bmax := by
    calc _ ≤ |S.F 0 c| + |a.B c| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos (a.B_pos c)]; exact add_le_add (hf c) (hb.upper c)
  have hdown := power_halvingsFor (U + Bmax + Rmax * nu) Bmin hb.min_pos
  have hdown' : U + Bmax + Rmax * nu ≤ Bmin * 2 ^ nd := by
    simpa [nd, downCap, nu] using hdown
  constructor
  · calc _ ≤ U + Bmax + Rmax * nu :=
        add_le_add hA (mul_le_mul hRle hρ (abs_nonneg _) hRmax)
      _ ≤ Bmin * 2 ^ nd := hdown'
      _ ≤ a.B c * 2 ^ nd := mul_le_mul_of_nonneg_right (hb.lower c) (by positivity)
  · have hcoef : a.B c * a.h * 4 ^ nd / R ≤ Bmax * a.h * 4 ^ nd / 200 := by
      calc _ ≤ a.B c * a.h * 4 ^ nd / 200 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg (a.B_pos c).le a.h_pos.le) (by positivity))
              (by norm_num) hR200
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb.upper c) a.h_pos.le)
            (by positivity)) (by norm_num)
    have hnum : (1 + a.B c * a.h * 4 ^ nd / R) * (2 ^ nu + 1 / a.h) ≤
        (1 + Bmax * a.h * 4 ^ nd / 200) * (2 ^ nu + 1 / a.h) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (add_nonneg (by positivity) (div_nonneg (by norm_num) a.h_pos.le))
    have hp := power_halvingsFor
      ((1 + Bmax * a.h * 4 ^ nd / 200) * (2 ^ nu + 1 / a.h))
      (a.rootError Bcut ε) (a.rootError_pos Bcut hε)
    have hnb : (1 + Bmax * a.h * 4 ^ nd / 200) * (2 ^ nu + 1 / a.h) ≤
        a.rootError Bcut ε * 2 ^ nb := by simpa [nb, bisCap, nd, nu] using hp
    exact (div_le_iff₀ (by positivity)).mpr (hnum.trans hnb)

/-- The actual searched response is in the domain, obeys the scalar error,
and is coordinatewise bounded independently of the bisection cap. -/
theorem response_approx (hd : d.Rep S) {Bcut U Rmax Bmin Bmax ε : ℝ}
    (hb : a.Bounds Bmin Bmax) (hRmax : 0 ≤ Rmax) (hε : 0 < ε)
    (hf : ∀ c, |S.F 0 c| ≤ U) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hr : S.Dom r) (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (i : Fin S.q)
    (hRle : S.blockRate r v i ≤ Rmax) :
    let r' := respFun S d (upCap Bcut) (downCap Bcut U Rmax Bmin Bmax)
      (a.bisCap Bcut U Rmax Bmin Bmax ε) r v i
    S.IsApproxBlockResponse r v i (a.rootError Bcut ε) r' ∧
      ∀ c, |r' c| ≤ a.responseBound Bcut := by
  intro r'
  let c := d.coord i
  let nu := upCap Bcut
  let nd := downCap Bcut U Rmax Bmin Bmax
  let nb := a.bisCap Bcut U Rmax Bmin Bmax ε
  let t := respVal (S.phi1 r v c) (S.lo c) nu nd nb
  have hblk : S.blk c = i := hd.1 i
  have hcaps := a.search_caps hd hb hRmax hε hf hreg i hRle
  dsimp only at hcaps
  have hroot := a.search_root hr c nu nd nb (ω := a.rootError Bcut ε)
    (by rw [hblk]; exact lt_of_lt_of_le (by norm_num) (rate_lower hd r v i).1)
    (by rw [hblk]; exact (rate_lower hd r v i).2)
    (upCap_spec hd hreg i) (by rw [hblk]; exact hcaps.1) (by rw [hblk]; exact hcaps.2)
  dsimp only at hroot
  have ht : S.lo c < t := hroot.1
  have hdom : S.Dom r' := by
    intro j
    change S.lo j < Function.update r c t j
    by_cases h : j = c
    · subst j; simpa using ht
    · simpa [Function.update_of_ne h] using hr j
  refine ⟨⟨hdom, ?_, ?_⟩, ?_⟩
  · intro j hj
    have hne : j ≠ c := fun he => hj (he ▸ hblk)
    change Function.update r c t j = r j
    exact Function.update_of_ne hne _ _
  · intro j hj
    have he : j = c := hsingle_coord S d hd i j (hj.trans hblk.symm)
    subst j
    rw [show r' c = t by simp [r', respFun, c, t, nu, nd, nb]]
    -- The response vector is the updated coordinate in the scalar equation.
    simpa only [SaddleSystem.phi1, hblk, r', respFun, c, t, nu, nd, nb] using hroot.2.2
  · intro j
    change |Function.update r c t j| ≤ a.responseBound Bcut
    by_cases h : j = c
    · subst j
      rw [Function.update_self]
      have hl : -1 / a.h ≤ t := by rw [← a.lo_eq c]; exact ht.le
      have hu : t ≤ (2 : ℝ) ^ nu := hroot.2.1
      have hm1 : 1 / a.h ≤ a.responseBound Bcut :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hm2 : (2 : ℝ) ^ nu ≤ a.responseBound Bcut :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      rw [neg_div] at hl
      exact abs_le.mpr ⟨by linarith, hu.trans hm2⟩
    · rw [Function.update_of_ne h]
      exact (abs_r_le hreg j).trans (a.responseBound_cover Bcut)

end BlockFlow.Rbcd.ScalarData
