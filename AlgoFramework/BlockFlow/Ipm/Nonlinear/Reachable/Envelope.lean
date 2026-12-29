import BlockFlow.Ipm.Nonlinear.Reachable.Schedule
import BlockFlow.Ipm.Nonlinear.Parameters.FundingWide
import BlockFlow.Ipm.Nonlinear.Raw.Record

/-! # Arithmetic parameter envelopes for guarded raw jobs

Sparse support, nonempty cuts and scheduled accuracy suffice to
fund numerical searches, without a cut-quality certificate. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable

open Driver Loop Gen Saddle Raw

/-- Structural and readiness guards suffice for the parameter
searches. The numeric step and precision guards are checked later. -/
structure NumericJob {I : BlockInstance} (d : Problem I) (a : Nat) where
  state : IpmState I
  ok : Raw.Ready d state
  cuts : Raw.Cuts I
  sparse : CutCoords.Overlap cuts (cutOverlap d.R)
  live : ∀ C ∈ cuts, C.Nonempty

namespace NumericJob

variable {I : BlockInstance} {d : Problem I} {a : Nat}

/-- A fully guarded job carries the required structural guards. -/
def ofJob (c : Raw.Job d a) : NumericJob d a :=
  ⟨c.state,c.ok,c.cuts,c.fits.sparse,c.fits.live⟩

open Driver Loop Gen Saddle Rbcd.Budget Raw Parameters Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat} (c : NumericJob d a)

noncomputable abbrev params := Raw.params d c.state (cutQuality d.R a) c.cuts
noncomputable abbrev initialBound := (config d a c.ok c.cuts).initial
noncomputable abbrev saddle := Raw.saddle d a c.ok c.cuts
noncomputable abbrev progressBound :=
  (params c).alpha * (params c).h^2 * (3 * (initialBound c)^2)
noncomputable abbrev baseCost (_c : NumericJob d a) := 200 * (I.m : ℝ) / d.ε
noncomputable abbrev radius := Local.radius (params c).h d.L (progressBound c)
noncomputable abbrev lip := Local.lip I (params c).alpha d.L (progressBound c) (baseCost c)
noncomputable abbrev trialPlan (k : Nat) := (Raw.settings d c.ok (qualityCert d a)
  c.cuts (cutOverlap d.R) k).b

theorem rawRefineFunded {p : Phase} {r : Nat}
    (hs : GammaInv d.schedule (.active p r c.state)) :
    RefineFunded (rawInput d c.state (cutQuality d.R a) c.cuts)
      (refineFuel (cutDegree a) (scaleBits d.R)) := by
  have hx := d.data.mono (le_dyadicScale d.R)
  have hg := point_gamma_bounds d hs
  have hN := refineDimension_power d.data.two_le d.size
    (cutOverlap_pow d.data.two_le a) c.cuts c.sparse c.live
  exact refineFunded_of_bounds (rawInput d c.state (cutQuality d.R a) c.cuts)
    d.data.two_le d.edges hx.edges_le hg.1 hg.2 d.eps_pos d.eps_le hx.inv_eps_le hN

theorem valid : (params c).Valid I.m (Raw.point d c.state).Γ d.L d.ε
    (cutQuality d.R a) (refineDimension I c.cuts.length) :=
  rounded_refine_parameters_valid (zero_lt_one.trans_le d.edges) c.ok.budget
    d.curvature.1 d.eps_pos (qualityCert d a) (by unfold refineDimension; positivity)

theorem hyp : Hyp I (Raw.point d c.state).X c.cuts (Gen.Curvature.costGrad I.totalCost)
    (params c).h (params c).alpha (params c).mu :=
  Raw.safe d c.ok (qualityCert d a) c.cuts

-- Sketch: The initial budget has the dimension as a summand,
-- and every other term is nonnegative.
theorem initialBound_one : 1 ≤ initialBound c :=
  refinementU_ge_one I d.edges c.cuts.length
    (by linarith [(valid c).ell_lo]) (by positivity)

theorem initialBound_dim : ((saddle c).N : ℝ) + (saddle c).p ≤ initialBound c := by
  change refineDimension I c.cuts.length ≤ _
  change _ ≤ refinementU I c.cuts.length (params c) (2 * cutOverlap d.R + 1)
  unfold refinementU
  have he : 0 ≤ (params c).ell := by linarith [(valid c).ell_lo]
  have h1 : 0 ≤ 1200 * (I.m : ℝ) * (params c).ell := by positivity
  have h2 : 0 ≤ 9 * (I.m : ℝ) * (2 * (cutOverlap d.R : ℝ) + 1) := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) I.m]

/-- Only the numerical premises needed by the count searches. -/
structure Envelope (j : Nat) : Prop where
  parameters : ParameterSizes (params c) (dyadicScale d.R) j
  U_upper : initialBound c ≤ dyadicScale d.R ^ (j + 20)
  rowMass : 2 * (cutOverlap d.R : ℝ) + 1 ≤ dyadicScale d.R ^ (j + 2)

-- Sketch: The public schedule bounds the trimmed accuracy; sparse
-- rows bound the dimension. Apply the general rounded size lemmas.
theorem envelope {p : Phase} {r : Nat}
    (hs : GammaInv d.schedule (.active p r c.state)) : Envelope c (cutDegree a) := by
  have h := d.data.mono (le_dyadicScale d.R)
  have hg := point_gamma_bounds d hs
  have ho := cutOverlap_pow d.data.two_le a
  have hN := refineDimension_power d.data.two_le d.size ho c.cuts c.sparse c.live
  have hp : ParameterSizes (params c) (dyadicScale d.R) (cutDegree a) :=
    rounded_parameter_sizes d.data.two_le d.edges h.edges_le hg.1 hg.2 d.curvature.1
      h.curvature_le d.eps_pos d.eps_le h.inv_eps_le (qualityCert d a)
      (cutQuality_pow d.data.two_le a) (by unfold refineDimension; positivity) hN
  exact ⟨hp,refinementU_power d.data.two_le d.size ho c.cuts c.sparse c.live
    (params c) (by linarith [hp.ell_lower]) hp.ell_upper,sparse_rowMass_power h.two_le ho⟩

end NumericJob

open Parameters

theorem rawRefineFunded {I : BlockInstance} {d : Problem I} {a : Nat} (c : Raw.Job d a)
    {p : Phase} {r : Nat} (hs : GammaInv d.schedule (.active p r c.state)) :
    RefineFunded (rawInput d c.state (cutQuality d.R a) c.cuts)
      (refineFuel (cutDegree a) (scaleBits d.R)) :=
  NumericJob.rawRefineFunded (NumericJob.ofJob c) hs

end BlockFlow.Ipm.Nonlinear.Reachable
