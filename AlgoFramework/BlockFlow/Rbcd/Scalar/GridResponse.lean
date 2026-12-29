import BlockFlow.Rbcd.Scalar.Caps
import BlockFlow.Gen.BregGrid.ScalarWord

/-! Interpret the output of the finite scalar word solver as the actual
one-coordinate block response of RBCD. The source equation is exactly
`phi1` on the open barrier domain. The mathematical response predicate
and the original response magnitude bound are preserved. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow Impl SaddleSystem Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Equation

variable {S : SaddleSystem} (a : ScalarData S) {d : SysData ℝ S.N S.p S.q}

/-- Scalar equation parameters extracted from the current mathematical
block response data. Their finite encoding has a separate error premise. -/
noncomputable def gridParams (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (i : Fin S.q)
    (d : SysData ℝ S.N S.p S.q) : EquationParams :=
  ⟨S.F 0 (d.coord i) + a.B (d.coord i), a.B (d.coord i), S.blockRate r v i,
    a.h, rhs S r v (d.coord i)⟩

/-- The original analytic search caps and block rate guarantees discharge
the finite bracket signs. The new premises are quantitative rounding,
adequate finite power caps, and the reserved lower-domain precision. -/
theorem grid_bracket_conditions (hd : d.Rep S) {Bcut U Rmax Bmin Bmax ε e : ℝ}
    (hb : a.Bounds Bmin Bmax) (hRmax : 0 ≤ Rmax) (hε : 0 < ε)
    (hf : ∀ c, |S.F 0 c| ≤ U) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (i : Fin S.q)
    (hRle : S.blockRate r v i ≤ Rmax) {x : BracketInput} (hS : 0 < x.1)
    (hx : (a.gridParams r v i d).Rounded x.1 x.2.1 e)
    (heh : e ≤ a.h / 2) (heR : e ≤ 100)
    (hu : up x = upCap Bcut) (hl : down x = downCap Bcut U Rmax Bmin Bmax)
    (hup : 2 ^ up x ≤ powerCap x) (hdown : 2 ^ down x ≤ powerCap x)
    (hprec : a.h * EquationParams.bracketError x.1 e (a.h / 2) ≤ EquationParams.bracketMargin x) :
    (a.gridParams r v i d).BracketConditions x e (a.h / 2) 100 (2 * a.responseBound Bcut) := by
  have hcaps := a.search_caps hd hb hRmax hε hf hreg i hRle
  dsimp only at hcaps
  have hρnat := upCap_spec hd hreg i
  have hρ : |rhs S r v (d.coord i)| + 1 ≤ (upCap Bcut : ℝ) := by
    have hceil := Nat.le_ceil |rhs S r v (d.coord i)|
    have hcast : (⌈|rhs S r v (d.coord i)|⌉₊ : ℝ) + 2 ≤ (upCap Bcut : ℝ) := by
      exact_mod_cast hρnat
    linarith
  have hr := rate_lower hd r v i
  have hh : a.h / 2 ≤ value x.1 x.2.1.2.2.2.1 := by
    have h := (abs_le.mp hx.h).1
    change -e ≤ value x.1 x.2.1.2.2.2.1 - a.h at h
    linarith
  have hRate : 100 ≤ value x.1 x.2.1.2.2.1 := by
    have h := (abs_le.mp hx.R).1
    change -e ≤ value x.1 x.2.1.2.2.1 - S.blockRate r v i at h
    linarith [hr.1]
  have hY := a.responseBound_nonneg Bcut
  have hlo : 1 / a.h ≤ a.responseBound Bcut :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hhi : (2 : ℝ) ^ upCap Bcut ≤ a.responseBound Bcut :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hah : a.h / 2 ≤ a.h := by linarith [a.h_pos]
  have ha0 : 0 < a.h / 2 := by linarith [a.h_pos]
  have hrate0 : 100 ≤ S.blockRate r v i := by linarith [hr.1]
  refine ⟨hS,hx,ha0,hah,hh,by norm_num,hrate0,hRate,(a.B_pos _).le,
    ?_,?_,?_,hup,hdown,hprec,?_,?_⟩
  · change |S.F 0 (d.coord i) + a.B (d.coord i) - a.B (d.coord i)| ≤ S.blockRate r v i
    simpa using hr.2
  · change |rhs S r v (d.coord i)| + 1 ≤ (up x : ℝ)
    rwa [hu]
  · change |S.F 0 (d.coord i) + a.B (d.coord i)| +
      S.blockRate r v i * |rhs S r v (d.coord i)| ≤ a.B (d.coord i) * (2 : ℝ) ^ down x
    rw [hl]
    exact hcaps.1
  · rw [show 1 / (a.h / 2) = 2 * (1 / a.h) by ring]
    linarith
  · rw [hu]
    linarith

/-- A machine answer whose computed residual fits the local tolerance
is an actual RBCD approximate response. Its bound uses the true barrier
and the original up cap, so the magnitude used in the original error
analysis is retained. -/
theorem grid_response (hd : d.Rep S) {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (hr : S.Dom r) {Bcut ε e alpha rate T : ℝ}
    (hreg : (∑ c, |r c|) + ∑ j, |v j| < Bcut) (i : Fin S.q)
    {x : BracketInput} {y : Parts} (hy : ScalarValid x y)
    (hcond : (a.gridParams r v i d).BracketConditions x e alpha rate T)
    (hu : up x = upCap Bcut)
    (herror : (a.gridParams r v i d).autoError x e alpha rate T ≤ a.rootError Bcut ε) :
    let r' := Function.update r (d.coord i) (value x.1 y)
    S.IsApproxBlockResponse r v i (a.rootError Bcut ε) r' ∧
      ∀ c, |r' c| ≤ a.responseBound Bcut := by
  intro r'
  let c := d.coord i
  let t := value x.1 y
  let p := a.gridParams r v i d
  have hblk : S.blk c = i := hd.1 i
  have hv := hy.2 p e alpha rate T hcond
  have hpos : 0 < 1 + a.h * t := by
    have hd0 : 0 < EquationParams.bracketMargin x := by
      unfold EquationParams.bracketMargin
      positivity
    exact hd0.trans_le hv.1
  have ht : S.lo c < t := by
    rw [a.lo_eq,div_lt_iff₀ a.h_pos]
    linarith [mul_comm a.h t]
  have hdom : S.Dom r' := by
    intro j
    change S.lo j < Function.update r c t j
    by_cases h : j = c
    · subst j; simpa using ht
    · simpa [Function.update_of_ne h] using hr j
  have hphi : |S.phi1 r v c t| ≤ a.rootError Bcut ε := by
    rw [a.phi1_eq hr c t ht,hblk]
    exact hv.2.2.trans herror
  refine ⟨⟨hdom,?_,?_⟩,?_⟩
  · intro j hj
    have hne : j ≠ c := fun he => hj (he ▸ hblk)
    change Function.update r c t j = r j
    exact Function.update_of_ne hne _ _
  · intro j hj
    have he : j = c := hsingle_coord S d hd i j (hj.trans hblk.symm)
    subst j
    simpa only [SaddleSystem.phi1, hblk, r', c, t, Function.update_self] using hphi
  · intro j
    change |Function.update r c t j| ≤ _
    by_cases h : j = c
    · subst j
      rw [Function.update_self]
      have hs : value x.1 y ≤ EquationParams.hi (bracket x) := by
        rw [hy.1]
        exact (solve_mem (bracket x)).2
      rw [EquationParams.bracket_hi x hcond.scale_pos hcond.up_power, hu] at hs
      have hm1 : 1 / a.h ≤ a.responseBound Bcut :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hm2 : (2 : ℝ) ^ upCap Bcut ≤ a.responseBound Bcut :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      rw [a.lo_eq,neg_div] at ht
      exact abs_le.mpr ⟨by linarith, hs.trans hm2⟩
    · rw [Function.update_of_ne h]
      exact (abs_r_le hreg j).trans (a.responseBound_cover Bcut)

end BlockFlow.Rbcd.ScalarData
