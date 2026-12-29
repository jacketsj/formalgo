import BlockFlow.Impl.Finite.OuterBuilderMachineCost
import BlockFlow.Impl.Settings.Words.Adequate

/-! A single linear-in-scale public cap for the actual outer machine.
The already conservative builder exponent dominates all the separate
powers required by the initial grids, graph hierarchy, deterministic
settings, point check, header construction and retry guards. Using
its scale-one coefficient gives an exactly linear public exponent. -/

namespace BlockFlow.Impl.Finite.Outer
open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Finite
open BlockFlow.Impl.Finite.Serialization
open BlockFlow.Ipm.Driver BlockFlow.Gen BlockFlow.Approx.Level

def outerCapBits (a ell g : Nat) : Nat := builderCapBits a 1 g*ell

theorem outerCapBits_linear (a ell g : Nat) :
    outerCapBits a ell g = outerCapBits a 1 g*ell := by simp [outerCapBits]

structure OuterCapExponents (a ell g B : Nat) : Prop where
  builder : builderCapBits a ell g  ≤  B
  settings : 40*publicWidth a ell g  ≤  B
  point : pointBits a ell g  ≤  B
  hierarchy : 35*ell  ≤  B
  serializer : serializerWidth a ell g  ≤  B
  retry : localCoeff a*ell  ≤  B
  headerGrid : 2*((106*cutDegree a+3286)*ell)  ≤  B
  outerGrid : g*ell  ≤  B
  staticGrid : 100*ell  ≤  B
  countdown : 169*ell  ≤  B

/-- The actual global cap covers each named caller's magnitude
exponent, including the header's squared grid and both settings
endpoint powers. -/
theorem outerCapBits_bounds (a ell g : Nat) (he : 1 ≤ ell) :
    OuterCapExponents a ell g (outerCapBits a ell g) := by
  have hb : builderCapBits a ell g ≤ outerCapBits a ell g := builderCapBits_linear a ell g he
  have hpub : localCoeff a*ell ≤ publicWidth a ell g := by
    unfold publicWidth
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hgrid : 2*((106*cutDegree a+3286)*ell) ≤ localCoeff a*ell := by
    unfold localCoeff
    ring_nf
    omega
  have houter : g*ell ≤ publicWidth a ell g := by
    unfold publicWidth
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hwidth : 40*publicWidth a ell g ≤ builderCapBits a ell g := by
    unfold builderCapBits builderWordWidth
    omega
  refine ⟨hb,hwidth.trans hb,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply le_trans _ hb
    unfold pointBits builderCapBits builderWordWidth
    omega
  · apply le_trans _ hb
    unfold builderCapBits builderWordWidth
    omega
  · apply le_trans _ hb
    unfold serializerWidth builderPayloadWidth builderCapBits
    omega
  · exact hpub.trans ((show publicWidth a ell g ≤ 40*publicWidth a ell g by omega).trans (hwidth.trans hb))
  · exact hgrid.trans (hpub.trans ((show publicWidth a ell g ≤ 40*publicWidth a ell g by omega).trans (hwidth.trans hb)))
  · exact houter.trans ((show publicWidth a ell g ≤ 40*publicWidth a ell g by omega).trans (hwidth.trans hb))
  · apply le_trans _ hb
    unfold builderCapBits builderWordWidth
    omega
  · apply le_trans _ hb
    unfold builderCapBits builderWordWidth
    omega

/-- Adequacy of the physical settings calculation on any hierarchy
shape allowed by the finite controller's public guards. -/
theorem outerCapBits_settings (a g C : Nat) (s : Sampling.Shape) (he : 1 ≤ s.ell)
    (hm : s.m  ≤  BlockFlow.Impl.Online.bound s.ell) (hl : s.left ≤ 169*s.ell)
    (hc : s.count  ≤  levelCountBound (BlockFlow.Impl.Online.bound s.ell)*BlockFlow.Impl.Online.bound s.ell)
    (hC : 2^(outerCapBits a s.ell g) ≤ C) :
    BlockFlow.Impl.Settings.Words.Adequate ((a,C),s.m,s.ell,s.left,s.count) := by
  let z : BlockFlow.Impl.Settings.Words.Input := ((a,C),s.m,s.ell,s.left,s.count)
  have hw := hierarchy_settings_width a s he hm hl hc
  have hp : settingsWidthCoeff*(112*s.ell+Nat.clog 2 (a+1)) ≤ publicWidth a s.ell g := by
    unfold publicWidth
    omega
  have hfit : (settingsPlan a s).value.Fits (publicWidth a s.ell g) :=
    ⟨hw.param.mono hp,hw.geom.mono hp,hw.trial.mono hp⟩
  have hE : 169*s.ell ≤ 40*publicWidth a s.ell g := by
    unfold publicWidth settingsWidthCoeff
    omega
  have hexp : BlockFlow.Impl.Settings.Words.exponent z ≤ 40*publicWidth a s.ell g := by
    change (169*s.ell-s.left)/2 ≤ _
    omega
  have hpow := (Nat.pow_le_pow_right (by decide) (outerCapBits_bounds a s.ell g he).settings).trans hC
  have hW : 20  ≤  publicWidth a s.ell g := by
    unfold publicWidth settingsWidthCoeff
    nlinarith only [he]
  exact BlockFlow.Impl.Settings.Words.adequate_of_width z _ hW hfit hexp hpow

/-- The header construction's two powers and the squared grid
have bounded magnitude in the same global cap. The raw source
header still uses exactly the original maximum of these fields. -/
theorem outerCapBits_headerPowers (a g C : Nat) (s : Sampling.Shape) (he : 1 ≤ s.ell)
    (hm : s.m  ≤  BlockFlow.Impl.Online.bound s.ell) (hl : s.left ≤ 169*s.ell)
    (hc : s.count  ≤  levelCountBound (BlockFlow.Impl.Online.bound s.ell)*BlockFlow.Impl.Online.bound s.ell)
    (hC : 2^(outerCapBits a s.ell g) ≤ C) :
    let n := 2^((106*cutDegree a+3286)*s.ell)
    let D := 2^(settingsPlan a s).value.trial.bits
    n ≤ C ∧ D ≤ C ∧ max (n*n) D ≤ C := by
  intro n D
  have hb := outerCapBits_bounds a s.ell g he
  have hw := (hierarchy_settings_width a s he hm hl hc).trial.bits
  have hp : settingsWidthCoeff*(112*s.ell+Nat.clog 2 (a+1))  ≤  40*publicWidth a s.ell g := by
    unfold publicWidth
    omega
  have hD : D ≤ C := (Nat.pow_le_pow_right (by decide) (hw.trans (hp.trans hb.settings))).trans hC
  have hn : n ≤ C := (Nat.pow_le_pow_right (by decide)
    (show (106*cutDegree a+3286)*s.ell ≤ outerCapBits a s.ell g by have hh := hb.headerGrid; omega)).trans hC
  have hn2 : n*n ≤ C := by
    unfold n
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by have hh := hb.headerGrid; omega)).trans hC
  exact ⟨hn,hD,max_le hn2 hD⟩

end BlockFlow.Impl.Finite.Outer
