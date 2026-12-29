import BlockFlow.Impl.Finite.OuterLocalWidth
import BlockFlow.Impl.Settings.HierarchyWidth
import BlockFlow.Impl.Finite.RetryCoordinates
import BlockFlow.Impl.Finite.WorkEnvelope

/-! A public logarithmic word envelope for the outer driver. It
combines the exact shape settings and physical scalar solver
widths with the selected outer-grid exponent. The same price
reserve applies at every stage and on every accepted retry. -/

namespace BlockFlow.Impl.Finite.Outer

open BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Ipm.Driver
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.Loop BlockFlow.Gen BlockFlow.Gen.Curvature
open Engine Engine.FixedGrid Engine.FixedGrid.Storage

/-- Common base operand width for the reported scalar settings,
outer grid, physical trial buffer and public loop counters. -/
def publicWidth (a ell g : ℕ) : ℕ :=
  settingsWidthCoeff*(112*ell+Nat.clog 2 (a+1))+(localCoeff a+g+32)*ell

/-- Uniform magnitude of a complete finite price increment. -/
def publicIncrement (a ell g : ℕ) : ℕ := 2^(6*publicWidth a ell g+3)

variable {I : BlockInstance}

/-- Initial schedule rank has at most fifteen bits per scale bit. -/
-- Sketch: The two factors in the rank product are bounded by
-- 32ell and 256ell; bound ell by 2^ell and absorb constants.
theorem schedule_rank_width (d : LinearProblem I) :
    NatFits (d.schedule.rank (.penalty 0) d.schedule.refinements) (15*scaleBits d.R) := by
  let ell := scaleBits d.R
  have he : 1 ≤ ell := scaleBits_pos d.data.two_le
  rw [d.schedule.rank_initial]
  change NatFits ((8*ell+12*ell+2)*(169*ell+1)) (15*ell)
  have h1 : 8*ell+12*ell+2 ≤ 32*ell := by omega
  have h2 : 169*ell+1 ≤ 256*ell := by omega
  have hA : NatFits (32*ell) (5+ell) :=
    (show NatFits 32 5 from by unfold NatFits; decide).mul (NatFits.self ell)
  have hB : NatFits (256*ell) (8+ell) :=
    (show NatFits 256 8 from by unfold NatFits; decide).mul (NatFits.self ell)
  exact ((hA.mul hB).mono (by omega)).of_le (Nat.mul_le_mul h1 h2)

/-- All public settings fields fit the common outer width on the
actual hierarchy shape. -/
-- Sketch: Widen the existing deterministic hierarchy settings
-- bound by adding the scalar-buffer and outer-grid allowances.
theorem settings_fit (a g : ℕ) (s : Sampling.Shape) (he : 1 ≤ s.ell)
    (hm : s.m ≤ BlockFlow.Impl.Online.bound s.ell) (hr : s.left ≤ 169*s.ell)
    (hc : s.count ≤ BlockFlow.Approx.Level.levelCountBound (BlockFlow.Impl.Online.bound s.ell)*
      BlockFlow.Impl.Online.bound s.ell) :
    (settingsPlan a s).value.param.Fits (publicWidth a s.ell g) := by
  exact (hierarchy_settings_width a s he hm hr hc).param.mono (by unfold publicWidth; omega)

/-- The represented outer scale at exponent g fits the public width. -/
-- Sketch: The exponent g times the data scale bits is an explicit
-- summand of the common width.
theorem scale_fit (a ell g S : ℕ) (hs : S ≤ 2^(g*ell)) : NatFits S (publicWidth a ell g) := by
  apply (show NatFits S (g*ell) from hs).mono
  unfold publicWidth
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The hierarchy overlap count also fits that public width. -/
-- Sketch: Its eight-power bound is independent of the risk exponent.
theorem overlap_fit (d : LinearProblem I) (a g D : ℕ) (hD : (D:ℝ) ≤ dyadicScale d.R^8) :
    NatFits D (publicWidth a (scaleBits d.R) g) := by
  have he : D ≤ 2^(8*scaleBits d.R) := by
    rw [dyadicScale_pow] at hD
    exact_mod_cast hD
  apply (show NatFits D (8*scaleBits d.R) from he).mono
  unfold publicWidth
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The physical solver buffer cap is at most the public outer
operand width, including any retained accepted price coordinate. -/
-- Sketch: Use the existing scalar parameter arithmetic bound;
-- the common outer width explicitly includes this local coefficient.
theorem solver_fit (d : LinearProblem I) {t : IpmState I} {hτ : 0 ≤ t.st.tau}
    (c : TrimmedCallInput t d.w d.L d.ε hτ) (a g : ℕ)
    (hs : (trimmedProgram d c (cutDegree a)).Sized) :
    (trimmedProgram d c (cutDegree a)).arithmeticBits  ≤  publicWidth a (scaleBits d.R) g := by
  let z := trimmedProgram d c (cutDegree a)
  have he := z.arithmetic_le hs (by rfl)
  change z.arithmeticBits ≤ _
  change z.arithmeticBits  ≤  3*((2*(106*cutDegree a+3286)+12*cutDegree a+304)*scaleBits d.R)+3 at he
  have hb := scaleBits_pos d.data.two_le
  unfold publicWidth localCoeff
  ring_nf at he ⊢
  omega

/-- The actual stored price increment uses the common public
reserve on a scheduled call whenever its rational parameters and
solver output words satisfy the corresponding width contracts. -/
-- Sketch: Substitute the width product bound into the additive
-- price-growth theorem and spend one unit of schedule rank.
theorem updatePlan_public_bound {V : Type} (d : LinearProblem I) (a g : ℕ)
    {phase : Phase} {r : ℕ} (hr : r+1 ≤ d.schedule.refinements)
    (p : PointData I.n I.m I.J) (cuts : List (Finset (Fin (I.n+I.m))))
    (x : BlockFlow.Impl.IpmIn V I.n I.m I.J cuts.length I.K)
    (hc : ∀ k : Fin cuts.length, (x.cuts k).toFinset=cuts.get k)
    {D S N : ℕ} (ho : CutCoords.Overlap cuts D)
    (hD : (D:ℝ) ≤ dyadicScale d.R^8) (hS : S ≤ 2^(g*scaleBits d.R))
    (α h : Fraction) (hα : α.Fits (publicWidth a (scaleBits d.R) g))
    (hh : h.Fits (publicWidth a (scaleBits d.R) g))
    (rv : Fin (I.m+(I.m+I.J)) → Parts) (vv : Fin (cuts.length+I.J) → Parts)
    (hv : ∀ j, magnitude (vv j) ≤ 2^publicWidth a (scaleBits d.R) g)
    (hp : p.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase (r+1))) :
    (updatePlan p x S N α h rv vv).value.PriceBound
      (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase r) := by
  let W := publicWidth a (scaleBits d.R) g
  let C := publicIncrement a (scaleBits d.R) g
  let M := 2^W
  have hinc : (2*D+1)*((α*h).num*S*S*M) ≤ C :=
    priceIncrement_width (overlap_fit d a g D hD) (scale_fit a _ g S hS)
      (show NatFits M W from le_rfl) hα hh
  have hnew := updatePlan_magnitude p cuts x hc ho hp S N α h rv vv hv
  intro i
  exact (hnew i).trans ((Nat.add_le_add_left hinc _).trans (priceAllowance_refine d.schedule C phase r hr))

/-- The persistent price words have a uniform bit bound at every
valid phase, using the same public width and counter reserve. -/
-- Sketch: Bound the initial rank, total price doublings and
-- single-call increment by the corresponding public envelopes.
theorem priceAllowance_public_width (d : LinearProblem I) (a g : ℕ)
    (phase : Phase) (r : ℕ) (hp : d.schedule.Valid phase) :
    NatFits (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase r)
      (8*publicWidth a (scaleBits d.R) g+3) := by
  let W := publicWidth a (scaleBits d.R) g
  have hR := schedule_rank_width d
  have hw : 15*scaleBits d.R ≤ W := by
    unfold W publicWidth
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have hd : d.schedule.doublings ≤ W := by
    change 12*scaleBits d.R ≤ W
    omega
  exact priceAllowance_width d.schedule _ W phase r hp le_rfl (hR.mono hw) hd

end BlockFlow.Impl.Finite.Outer
