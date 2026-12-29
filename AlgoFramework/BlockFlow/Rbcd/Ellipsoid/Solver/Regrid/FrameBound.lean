import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightRun
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Magnitude

/-! # Bounded frames in the tight search

Every frame handed to the projection is the frame of a state that retains the
target ball. Its center is within the transpose bound of the ball's center and
its shape entries are within the square of that bound, so the projection only
has to be exact on frames with polynomially bounded entries. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Engine BlockFlow.Spec
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : Nat}

/-- The cut frame before regridding, with the same geometric data as
`tightCut_valid`, has bounded entries. -/
theorem tightCut_frame_bounded (b : OrthonormalBasis (Fin n) ℝ E)
    {s : State E} {u a : E} {r W K : ℝ} (hr : 0 < r) (hd : 2 ≤ n)
    (hs : s.Valid u r) (ha : a ≠ 0)
    (hc : Metric.closedBall u r ⊆ {x | ⟪a, x - s.center⟫ ≤ 0})
    (B U M : Nat) (hlo : ((2:ℝ)^B)⁻¹ ≤ r) (hW : 0 ≤ W)
    (hbound : TransposeBound s W) (hupper : W ≤ (2:ℝ)^U) (hM : rootCap n B U ≤ M)
    (hcenter : ‖u‖ + Real.exp (3/((n:ℝ)+1)^2) * W ≤ K)
    (hshape : (Real.exp (3/((n:ℝ)+1)^2) * W)^2 ≤ K) :
    let F := evalExact (tightCutM M (Dense.frame b s) (Dense.coordinates b a))
    (∀ j, |F.1 j| ≤ K) ∧ ∀ j k, |F.2 j k| ≤ K := by
  have hn : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b.toBasis
  have hd' : 2 ≤ Module.finrank ℝ E := hn ▸ hd
  let v := Dense.normalized b a
  have hv : v ≠ 0 := by
    have hh := (Dense.normalized_spec b ha (0:E)).2.1
    intro he
    change 1 ≤ ‖v‖ at hh
    rw [he, norm_zero] at hh
    norm_num at hh
  have hvcut : Metric.closedBall u r ⊆ {x | ⟪v, x - s.center⟫ ≤ 0} := by
    intro x hx
    exact (Dense.normalized_spec b ha (x - s.center)).1.mpr (hc hx)
  have hne := pullback_ne_zero hr hs hv
  let z := evalExact (shortRootM n M (cutMass s.factor s.transpose v))
  have hb' : TransposeBound s ((2:ℝ)^U) := fun x =>
    (hbound x).trans (mul_le_mul_of_nonneg_right hupper (norm_nonneg _))
  have hz : RootClose (Module.finrank ℝ E) (cutMass s.factor s.transpose v) z := by
    rw [hn]
    exact short_root_range b hr hs ha hlo hb' hM
  let t := roundedAdvance s v z
  have ht : t.Valid u r := rounded_valid hr hd' hs hv hvcut hz
  have htb := rounded_spectral (z := z) hd' hne hW hbound
  rw [hn] at htb
  have hW' : TransposeBound t (Real.exp (3/((n:ℝ)+1)^2) * W) := fun x => by
    refine (htb x).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) hW) (norm_nonneg _)
    have hD : (0:ℝ) < ((n:ℝ)+1)^2 := by positivity
    rw [div_le_div_iff₀ (mul_pos two_pos hD) hD]
    linarith
  have hF : evalExact (tightCutM M (Dense.frame b s) (Dense.coordinates b a)) =
      Dense.frame b t := tightCutM_rep b M s a hs.1 hne hd
  intro F
  obtain ⟨h1, h2⟩ := frame_magnitude b hr.le (mul_nonneg (Real.exp_pos _).le hW) ht hW'
  change (∀ j, |(evalExact (tightCutM M (Dense.frame b s) (Dense.coordinates b a))).1 j| ≤ K) ∧
    ∀ j k, |(evalExact (tightCutM M (Dense.frame b s) (Dense.coordinates b a))).2 j k| ≤ K
  rw [hF]
  exact ⟨fun j => (h1 j).trans hcenter, fun j k => (h2 j k).trans hshape⟩

/-- `tightRunM_correct` with the projection specified only on frames whose
entries are at most `K`. -/
theorem tightRunM_correct_bounded (basis : OrthonormalBasis (Fin n) ℝ E)
    {u : E} {r K : ℝ} {good : E → Prop} (hr : 0 < r) (hd : 2 ≤ n)
    (probe : Dense.DomainCall ℝ n) (probeRef : E → Option E)
    (hp : ∀ x, evalExact (probe (Dense.coordinates basis x)) =
      (probeRef x).map (Dense.coordinates basis))
    (hgood : ∀ x, ProbeSpec u r good x (probeRef x))
    (project : Dense.Frame ℝ n → Method (OpRet ℝ) (Dense.Frame ℝ n))
    (B b M : Nat) (hlo : ((2:ℝ)^B)⁻¹ ≤ r)
    (hcenter : ‖u‖ + (2:ℝ)^upperBits B b ≤ K) (hshape : ((2:ℝ)^upperBits B b)^2 ≤ K)
    (hj : ∀ s : Dense.Frame ℝ n, (∀ j, |s.1 j| ≤ K) → (∀ j k, |s.2 j k| ≤ K) →
      evalExact (project s) = decode (grid n B) (frameWords (grid n B) (gamma n) s))
    (k i : Nat) (s : State E) (hs : s.Valid u r)
    (hbound : TransposeBound s (growth n i ((2:ℝ)^B)))
    (hi : i + k ≤ fuel n b) (hM : tightRootCap n B b ≤ M) :
    ∃ z : Solver.Result E,
      evalExact (tightRunM probe project M k (Dense.frame basis s)) = Dense.observe basis z ∧
      Post u r good n k s z := by
  induction k generalizing i s with
  | zero => refine ⟨(none, s), rfl, hs, ?_⟩; simp [decay]
  | succ k ih =>
    rw [tightRunM, evalExact_bind]
    have hcenter' : (Dense.frame basis s).1 = Dense.coordinates basis s.center := rfl
    rw [hcenter', hp]
    have hcut := hgood s.center
    cases ha : probeRef s.center with
    | none =>
      rw [ha] at hcut
      exact ⟨(some s.center, s), rfl, hs, hcut⟩
    | some a =>
      rw [ha] at hcut
      have hW : 0 ≤ growth n i ((2:ℝ)^B) := by unfold growth; positivity
      have hWU := growth_le n B b i (by omega)
      have hnext : Real.exp (3/((n:ℝ)+1)^2) * growth n i ((2:ℝ)^B) ≤ (2:ℝ)^upperBits B b := by
        rw [growth_succ]
        exact growth_le n B b (i+1) (by omega)
      have hnext0 : 0 ≤ Real.exp (3/((n:ℝ)+1)^2) * growth n i ((2:ℝ)^B) :=
        mul_nonneg (Real.exp_pos _).le hW
      obtain ⟨hc1, hc2⟩ := tightCut_frame_bounded basis hr hd hs hcut.1 hcut.2
        B (upperBits B b) M hlo hW hbound hWU hM
        (le_trans (add_le_add le_rfl hnext) hcenter)
        (le_trans (pow_le_pow_left₀ hnext0 hnext 2) hshape)
      obtain ⟨t, ht, hframe, hdet, htb⟩ := tightCut_valid basis hr hd hs hcut.1 hcut.2
        B (upperBits B b) M hlo hW hbound hWU hM
      rw [growth_succ] at htb
      change ∃ z : Solver.Result E, evalExact (tightCutM M (Dense.frame basis s)
        (Dense.coordinates basis a) >>= fun w => project w >>= tightRunM probe project M k) =
          Dense.observe basis z ∧ Post u r good n (k+1) s z
      rw [evalExact_bind, evalExact_bind, hj _ hc1 hc2, ← hframe]
      obtain ⟨out, he, hpost⟩ := ih (i+1) t ht htb (by omega)
      refine ⟨out, he, hpost.1, ?_⟩
      rcases ho : out.1 with _ | x
      · have hp' := hpost.2
        rw [ho] at hp'
        change |LinearMap.det out.2.factor| ≤ decay n k * |LinearMap.det t.factor| at hp'
        have hh := hp'.trans (mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le)
        rw [← mul_assoc, decay_succ] at hh
        exact hh
      · simpa only [ho] using hpost.2

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
