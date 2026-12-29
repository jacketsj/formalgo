import Jacobians.H1Genus
import Jacobians.ProperDegree

/-!
# The retained one-pole Riemann-inequality adapter

The upstream theorem `exists_nonconstant_meromorphic` existentially hides the
divisor chosen in its proof.  The graph argument needs that divisor itself.
This file repeats only the finite-dimensional selection step, retaining the
one-point divisor `(genus X + 1)P`.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds.LowPole

open Jacobians
open Jacobians.Dolbeault

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- Riemann's inequality with the one-point divisor retained: there is a
nonconstant meromorphic function whose only possible pole is at `P`, with
order at most `genus X + 1`. -/
theorem exists_nonconstant_mem_onePoint (P : X) :
    ∃ f : MeromorphicFunction X,
      f ∈ linearSystem (X := X)
        (Finsupp.single P ((genus X : ℤ) + 1)) ∧
      ¬ IsGermConstant f := by
  classical
  obtain ⟨𝔘, _hL, hR⟩ := exists_realizableLerayCover (X := X)
  let D : Divisor X := Finsupp.single P ((𝔘.h1Dim 0 : ℤ) + 1)
  have hDnn : ∀ x, 0 ≤ D x := by
    intro x
    simp only [D, Finsupp.single_apply]
    split <;> positivity
  let q1 : lSysModule (X := X) D :=
    Submodule.Quotient.mk
      ⟨constOneMero (X := X), constOneMero_mem_linearSystem hDnn⟩
  have hq1_ne : q1 ≠ 0 := constOneMero_class_ne_zero hDnn
  have hfr : 1 < Module.finrank ℂ (lSysModule (X := X) D) := by
    have h := two_le_lDim_largeEffective hR P
    change 2 ≤ Module.finrank ℂ (lSysModule (X := X) D) at h
    omega
  obtain ⟨y, hy⟩ :=
    exists_linearIndependent_pair_of_one_lt_finrank hfr hq1_ne
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hnot : ¬ IsGermConstant (g : MeromorphicFunction X) := by
    rintro ⟨c, hc⟩
    have hgclass :
        (Submodule.Quotient.mk g : lSysModule (X := X) D) = c • q1 := by
      dsimp only [q1]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        Submodule.submoduleOf, Submodule.mem_comap]
      intro x
      rw [MeromorphicFunction.orderW_eq_top_iff]
      filter_upwards [hc x] with z hz
      show ((g : MeromorphicFunction X) -
        c • constOneMero (X := X)).toFun z = 0
      simp only [MeromorphicFunction.sub_toFun,
        MeromorphicFunction.smul_toFun, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [hz]
      change c - c * (1 : ℂ) = 0
      ring
    have hrel :
        c • q1 + (-1 : ℂ) •
          (Submodule.Quotient.mk g : lSysModule (X := X) D) = 0 := by
      rw [hgclass]
      module
    exact one_ne_zero
      (neg_eq_zero.mp
        ((LinearIndependent.pair_iff.mp hy c (-1) hrel).2))
  refine ⟨g, ?_, hnot⟩
  have hgenus := FiniteCover.h1Dim_zero_eq_genus 𝔘 hR
  simpa only [D, hgenus] using g.2

/-- Global version of the retained one-pole result. -/
theorem exists_nonconstant_mem_onePoint_somewhere [Nonempty X] :
    ∃ (P : X) (f : MeromorphicFunction X),
      f ∈ linearSystem (X := X)
        (Finsupp.single P ((genus X : ℤ) + 1)) ∧
      ¬ IsGermConstant f := by
  let P : X := Classical.choice ‹Nonempty X›
  obtain ⟨f, hf, hnc⟩ := exists_nonconstant_mem_onePoint P
  exact ⟨P, f, hf, hnc⟩

/-- Membership in the retained one-point linear system bounds the total pole
multiplicity by `genus X + 1`. -/
theorem polesCount_le_genus_add_one (P : X) (f : MeromorphicFunction X)
    (hf : f ∈ linearSystem (X := X)
      (Finsupp.single P ((genus X : ℤ) + 1)))
    (hnc : ¬ IsGermConstant f) :
    polesCount f ≤ (genus X : ℤ) + 1 := by
  classical
  let D : Divisor X := Finsupp.single P ((genus X : ℤ) + 1)
  have hfD : f ∈ linearSystem (X := X) D := by simpa only [D] using hf
  have hex : ∃ x, f.orderW x ≠ ⊤ := by
    by_contra h
    simp only [not_exists, not_ne_iff] at h
    apply hnc
    refine ⟨0, fun x => ?_⟩
    exact (MeromorphicFunction.orderW_eq_top_iff f x).mp (h x)
  have hfinite (x : X) : f.orderW x ≠ ⊤ :=
    MeromorphicFunction.orderW_ne_top_of_exists f hex x
  have horder (x : X) :
      f.orderW x = (f.orderAtPoint x : WithTop ℤ) := by
    have hu : (f.orderW x).untop₀ = f.orderAtPoint x := by
      rw [← div_apply f x,
        MeromorphicFunction.div_apply_eq_untop₀]
    simpa only [hu] using
      (WithTop.coe_untop₀_of_ne_top (hfinite x)).symm
  have hcoeff (x : X) : -(D x) ≤ f.orderAtPoint x := by
    have hx := hfD x
    rw [horder x] at hx
    exact WithTop.coe_le_coe.mp hx
  let S : Finset X :=
    (f.div : Divisor X).support.filter
      (fun x => f.orderAtPoint x < 0)
  have hsubset : S ⊆ {P} := by
    intro x hx
    have hxneg : f.orderAtPoint x < 0 := by
      have hx' :
          x ∈ (f.div : Divisor X).support.filter
            (fun z => f.orderAtPoint z < 0) := by
        simpa only [S] using hx
      exact (Finset.mem_filter.mp hx').2
    by_contra hxp
    have hxpne : x ≠ P := by simpa using hxp
    have hxnonneg : 0 ≤ f.orderAtPoint x := by
      have := hcoeff x
      simpa only [D, Finsupp.single_apply, if_neg (Ne.symm hxpne),
        neg_zero] using this
    exact (not_lt_of_ge hxnonneg) hxneg
  have hPbound :
      -f.orderAtPoint P ≤ (genus X : ℤ) + 1 := by
    have h := hcoeff P
    simp only [D, Finsupp.single_eq_same] at h
    omega
  rw [polesCount]
  change (∑ x ∈ S, -f.orderAtPoint x) ≤ (genus X : ℤ) + 1
  by_cases hPS : P ∈ S
  · have hSeq : S = {P} :=
      Finset.Subset.antisymm hsubset
        (Finset.singleton_subset_iff.mpr hPS)
    rw [hSeq]
    simpa using hPbound
  · have hSempty : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hxP : x = P := Finset.mem_singleton.mp (hsubset hx)
      exact hPS (hxP ▸ hx)
    rw [hSempty]
    simp
    omega

/-- Away from the prescribed point, membership in the one-point linear
system says directly that the meromorphic function has no pole. -/
theorem orderAtPoint_nonneg_of_mem_onePoint
    (P : X) (f : MeromorphicFunction X)
    (hf : f ∈ linearSystem (X := X)
      (Finsupp.single P ((genus X : ℤ) + 1)))
    {x : X} (hx : x ≠ P) :
    0 ≤ f.orderAtPoint x := by
  apply Jacobians.untop₀_nonneg_iff.mpr
  have h := hf x
  simp [Finsupp.single_apply, hx.symm] at h
  exact h

/-- Complete one-pole adapter at a prescribed point: a nonconstant
meromorphic sphere map together with its proper-map degree, bounded by
`genus X + 1`.  Prescribing the point lets the polygonal construction put
the only possible pole in a cap interior, away from every energy cell. -/
theorem exists_nonconstant_degree_le_at (P : X) :
    ∃ (f : MeromorphicFunction X) (d : ℕ),
      f ∈ linearSystem (X := X)
          (Finsupp.single P ((genus X : ℤ) + 1)) ∧
      ¬ IsGermConstant f ∧
      polesCount f = (d : ℤ) ∧
      d ≤ genus X + 1 := by
  obtain ⟨f, hf, hnc⟩ :=
    exists_nonconstant_mem_onePoint P
  obtain ⟨d, _hz, hp⟩ :=
    Jacobians.ProperMapDegreeSheets.exists_properMapDegree_proven f
  refine ⟨f, d, hf, hnc, hp, ?_⟩
  have hle := polesCount_le_genus_add_one P f hf hnc
  rw [hp] at hle
  exact_mod_cast hle

/-- Complete one-pole adapter: a nonconstant meromorphic sphere map together
with its proper-map degree, bounded by `genus X + 1`. -/
theorem exists_nonconstant_degree_le [Nonempty X] :
    ∃ (P : X) (f : MeromorphicFunction X) (d : ℕ),
      f ∈ linearSystem (X := X)
          (Finsupp.single P ((genus X : ℤ) + 1)) ∧
      ¬ IsGermConstant f ∧
      polesCount f = (d : ℤ) ∧
      d ≤ genus X + 1 := by
  let P : X := Classical.choice ‹Nonempty X›
  obtain ⟨f, d, hf, hnc, hp, hd⟩ :=
    exists_nonconstant_degree_le_at P
  exact ⟨P, f, d, hf, hnc, hp, hd⟩

end SdpBounds.LowPole
