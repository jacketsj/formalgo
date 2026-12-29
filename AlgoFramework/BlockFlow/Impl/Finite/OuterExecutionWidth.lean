import BlockFlow.Impl.Finite.OuterPublicWidth
import BlockFlow.Impl.Finite.ReducedStep

/-! The actual represented refinement execution retains the
schedule price-magnitude invariant, including the natural-flag
retry variant. The scalar settings and cut family supply the
same uniform public operand width as their exact counterparts. -/

namespace BlockFlow.Impl.Finite.Outer

open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Impl BlockFlow.Impl.Settings BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver
open BlockFlow.Ipm.GridTrim BlockFlow.Ipm.PriceRep BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Approx.Level

variable {I : BlockInstance} {V : Type}

/-- Any returned buffer from the natural-flag solver produces a
point satisfying the next scheduled numerator reserve. -/
-- Sketch: Rewrite the actual readout through the identical
-- observed solver answer. Apply the unconditional coordinate cap
-- to this buffer, then the additive price bound.
theorem execute_priceBound (d : LinearProblem I) (a g : ℕ)
    {phase : Phase} {r : ℕ} (hr : r+1 ≤ d.schedule.refinements)
    (p : PointData I.n I.m I.J) (S : ℕ) (hS : S ≤ 2^(g*scaleBits d.R))
    {st : I.Stage} {Γ : ℝ} {hτ : 0 ≤ st.tau}
    (c : TrimmedCallInput (p.model S st Γ) d.w d.L d.ε hτ)
    (hsize : (trimmedProgram d c (cutDegree a)).Sized)
    (x : IpmIn V I.n I.m I.J c.cuts.length I.K)
    (hc : ∀ j : Fin c.cuts.length, (x.cuts j).toFinset=c.cuts.get j)
    (hD : (c.overlap:ℝ) ≤ dyadicScale d.R^8)
    (u : ParameterData) (hu : u.Fits (publicWidth a (scaleBits d.R) g))
    (hp : p.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase (r+1)))
    (retries : ℕ) (xs : List (Fin 2)) (q : PointData I.n I.m I.J) :
    let z := trimmedProgram d c (cutDegree a)
    (execute p x S z.n u (z.retryInput retries xs)).value=some q →
      q.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase r) := by
  intro z he
  have hrun : (execute p x S z.n u (z.retryInput retries xs)).value =
      (z.ownedAnswer retries xs).map (fun t => (unpack p x S z.n u t).value) := readout_value ..
  rw [hrun] at he
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [AttemptSpec.ownedAnswer_eq] at ht
  have hz := z.solve_coordinates hsize retries xs ht
  have hw := solver_fit d c a g hsize
  have hα := Fraction.fits_natCast hu.alpha
  apply updatePlan_public_bound d a g hr p c.cuts x hc c.sparse.overlap hD hS
    u.alpha u.h hα hu.h _ _ _ hp
  intro j
  exact (hz.readPrice j.val).trans (Nat.pow_le_pow_right (by decide) hw)

/-- The reduced refinement settings always have a hierarchy-sized
physical shape when the active graph and cut promises hold. -/
-- Sketch: The split-graph vertex count is at most R, hence at
-- most B^35. Nonempty cuts and overlap bound the family length.
theorem reduced_shape_fit (d : LinearProblem I) {phase : Phase} {r : ℕ} {t : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase r t)
    (sz : (I.n+I.m:ℝ) ≤ d.R)
    (cuts : List (Finset (Fin (I.n+I.m))))
    (ho : CutCoords.Overlap cuts (cutOverlap d.R)) (hne : ∀ C ∈ cuts, C.Nonempty)
    (a g : ℕ) :
    (settingsPlan a (reducedShape d r cuts.length)).value.param.Fits
      (publicWidth a (scaleBits d.R) g) := by
  let ell := scaleBits d.R
  have he := scaleBits_pos d.data.two_le
  have hB := d.data.two_le.trans (le_dyadicScale d.R)
  have hsize : I.n+I.m ≤ Online.bound ell := by
    have h := sz.trans (le_dyadicScale d.R)
    have hh : dyadicScale d.R ≤ dyadicScale d.R^35 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ dyadicScale d.R by linarith) (show 1 ≤ (35:ℕ) by decide)
    have h' := h.trans hh
    rw [dyadicScale_pow] at h'
    change I.n+I.m ≤ 2^(35*ell)
    exact_mod_cast h'
  have hl : cuts.length ≤ levelCountBound (Online.bound ell)*Online.bound ell :=
    (ho.length_le hne).trans (Nat.mul_le_mul_left _ hsize)
  exact settings_fit a g (reducedShape d r cuts.length) he (show I.m ≤ Online.bound ell by omega) hs.refinements_le hl

/-- Specialize the actual price reserve theorem to a reduced
finite solve with the shape-only public settings and retry tape. -/
-- Sketch: Fund the actual post-trim system and widen its
-- deterministic settings to the common shape width. Then apply
-- the same unconditional readout theorem on every tape.
theorem reduced_step_priceBound (d : LinearProblem I) {phase : Phase} {r : ℕ} {s : IpmState I}
    (hJ : I.J=I.m) (hL : d.L=1) (hε : d.ε=1)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε phase (r+1) s)
    (p : PointData I.n I.m I.J) (S : ℕ) (st : I.Stage) (Γ : ℝ)
    (ht : TrimmedInv (costGrad I.totalCost) d.ε (p.model S st Γ))
    (hΓ : Γ=5*s.Γ) (cuts : List (Finset (Fin (I.n+I.m)))) (a g : ℕ)
    (hc : CutCoords.SparseGuarantee (splitGraph I.G) (splitWeights I (p.model S st Γ).X)
      cuts (cutQuality d.R a) (cutOverlap d.R))
    (x : IpmIn V I.n I.m I.J cuts.length I.K)
    (hcuts : ∀ j : Fin cuts.length, (x.cuts j).toFinset=cuts.get j)
    (sz : (I.n+I.m:ℝ) ≤ d.R) (hS : S ≤ 2^(g*scaleBits d.R))
    (hp : p.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase (r+1)))
    (xs : List (Fin 2)) (q : PointData I.n I.m I.J) :
    let c := reducedTrimmedCall d hJ hL hε hs ht hΓ cuts a hc
    let z := trimmedProgram d c (cutDegree a)
    let params := (settingsPlan a (reducedShape d (r+1) cuts.length)).value.param
    (execute p x S z.n params (z.retryInput (chosenRetries d.R a) xs)).value=some q →
      q.PriceBound (priceAllowance d.schedule (publicIncrement a (scaleBits d.R) g) phase r) := by
  intro c z params hq
  obtain ⟨_,_,_,_,hf⟩ := reducedTrimmed_funded d hJ hL hε hs ht hΓ cuts a hc sz
  have hu := reduced_shape_fit d hs sz cuts hc.overlap hc.nonempty a g
  exact execute_priceBound d a g hs.refinements_le p S hS c hf.toSized x hcuts
    (overlap_eight d.data.two_le) params hu hp _ xs q hq

end BlockFlow.Impl.Finite.Outer
