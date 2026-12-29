import SdpBounds.Proofs.LowPole
import Jacobians.ProperDegree.ProperMapDegreeSheets

/-!
# Ordinary fibre bounds from proper-map degree

The proper-map development records degree as a sum of positive local
multiplicities.  The area estimate needs the immediate unweighted
consequence: the number of points in every fibre is no larger than that
degree.  This file supplies that adapter without adding it to the pinned
dependency.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds
namespace LowPoleDegreeFibres

open Filter Set
open Jacobians Jacobians.Dolbeault
open Jacobians.ProperMapDegreeConstruct
open Jacobians.ProperMapDegreeSheets
open Jacobians.MultiplicityPatching
open Jacobians.MultiplicityPatchingConstruct

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

/-- At a point of a genuine fibre of a nonconstant meromorphic sphere map,
the integer local degree is positive. -/
theorem localDeg_pos_of_mem_fibre
    (f : MeromorphicFunction X)
    (hdiv : (f.div : Divisor X) ≠ 0)
    (w : RiemannSphere) (x : X)
    (hx : x ∈ f.toRiemannSphere ⁻¹' {w}) :
    0 < localDeg f w x := by
  classical
  cases w with
  | none =>
      have hpole : f.orderAtPoint x < 0 := by
        have hx' :
            x ∈ f.toRiemannSphere ⁻¹' {OnePoint.infty} := hx
        rw [f.toRiemannSphere_preimage_infty] at hx'
        exact hx'
      change 0 < localDeg f OnePoint.infty x
      rw [localDeg_infty]
      omega
  | some c =>
      have hx_fib :
          f.toRiemannSphere x = ((c : ℂ) : RiemannSphere) := hx
      have hnonpole : 0 ≤ f.orderAtPoint x := by
        by_contra h
        have hpole : f.orderAtPoint x < 0 := not_le.mp h
        rw [f.toRiemannSphere_of_pole hpole] at hx_fib
        exact (OnePoint.coe_ne_infty c) hx_fib.symm
      have hrepr : f.holoRepr x = c := by
        have hvalue := f.toRiemannSphere_of_nonneg hnonpole
        rw [hvalue] at hx_fib
        exact OnePoint.coe_injective hx_fib
      let e := chartAt (H := ℂ) x
      let g : ℂ → ℂ := f.holoRepr ∘ e.symm
      have hg_an : AnalyticAt ℂ g (e x) :=
        f.analyticAt_holoRepr_chartPullback_of_orderNonneg hnonpole
      have hg_val : g (e x) = c := by
        show f.holoRepr (e.symm (e x)) = c
        rw [e.left_inv (mem_chart_source ℂ x), hrepr]
      have hgc_an : AnalyticAt ℂ (fun z => g z - c) (e x) :=
        hg_an.sub analyticAt_const
      have hval0 : (fun z => g z - c) (e x) = 0 := by
        change g (e x) - c = 0
        rw [hg_val, sub_self]
      have hne_zero :
          analyticOrderAt (fun z => g z - c) (e x) ≠ 0 :=
        (hgc_an.analyticOrderAt_ne_zero).mpr hval0
      have hfib_fin :=
        fibre_finite_of_div_ne_zero f hdiv
          (((c : ℂ) : RiemannSphere))
      have hne_top :
          analyticOrderAt (fun z => g z - c) (e x) ≠ ⊤ := by
        intro htop
        rw [analyticOrderAt_eq_top] at htop
        have hge : ∀ᶠ y in 𝓝 x, f.holoRepr y = c := by
          have hpre :
              e ⁻¹' {z | g z - c = 0} ∈ 𝓝 x :=
            (e.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
              htop
          have hsrc : ∀ᶠ y in 𝓝 x, y ∈ e.source :=
            e.open_source.mem_nhds (mem_chart_source ℂ x)
          filter_upwards [hpre, hsrc] with y hy hysrc
          simp only [Set.mem_preimage, Set.mem_setOf_eq,
            sub_eq_zero] at hy
          show f.holoRepr y = c
          rw [show f.holoRepr y = g (e y) by
            show f.holoRepr y =
              f.holoRepr (e.symm (e y))
            rw [e.left_inv hysrc], hy]
        have hFe :
            ∀ᶠ y in 𝓝 x,
              f.toRiemannSphere y =
                ((c : ℂ) : RiemannSphere) := by
          filter_upwards
            [f.toRiemannSphere_eventuallyEq_coe_holoRepr hnonpole,
              hge] with y hy₁ hy₂
          rw [hy₁]
          exact congrArg (fun z : ℂ => (z : RiemannSphere)) hy₂
        rw [Filter.eventually_iff, _root_.mem_nhds_iff] at hFe
        obtain ⟨U, hUsub, hUopen, hxU⟩ := hFe
        exact
          (Jacobians.infinite_of_isOpen_nonempty hUopen ⟨x, hxU⟩)
            (hfib_fin.subset (fun y hy => hUsub hy))
      let m : ℕ :=
        (analyticOrderAt (fun z => g z - c) (e x)).toNat
      have hm_eq :
          analyticOrderAt (fun z => g z - c) (e x) =
            (m : ℕ∞) :=
        (ENat.coe_toNat hne_top).symm
      have hm_pos : 0 < m := by
        rw [Nat.pos_iff_ne_zero]
        intro hm
        apply hne_zero
        rw [hm_eq, hm]
        rfl
      have hlocal :
          localDeg f ((c : ℂ) : RiemannSphere) x = (m : ℤ) := by
        rw [localDeg_coe_eq_chartPullback_order f c e
          (chart_mem_atlas ℂ x) (mem_chart_source ℂ x),
          ← meromorphicOrderAt_holoRepr_sub_eq f x c
            (e.map_source (mem_chart_source ℂ x)),
          show (fun z => f.holoRepr (e.symm z) - c) =
              (fun z => g z - c) by rfl,
          hgc_an.meromorphicOrderAt_eq, hm_eq]
        simp
      change 0 < localDeg f ((c : ℂ) : RiemannSphere) x
      rw [hlocal]
      exact_mod_cast hm_pos

/-- The conserved fibre-multiplicity function equals the pole count at
every target value. -/
theorem fibreMult_eq_polesCount
    (f : MeromorphicFunction X)
    (hdiv : (f.div : Divisor X) ≠ 0)
    (w : RiemannSphere) :
    fibreMult f w = polesCount f := by
  let sheets : ∀ w₀ : RiemannSphere,
      LocalMultiplicitySheets f w₀ :=
    fun w₀ => localMultiplicitySheets_of_nonconstant f hdiv w₀
  have hloc : IsLocallyConstant (N f) :=
    isLocallyConstant_N_of_pointwiseMultiplicityPatching f
      (fun w₀ => (sheets w₀).toPatchingData)
  calc
    fibreMult f w = N f w :=
      (N_eq_fibreMult_everywhere f w).symm
    _ = N f OnePoint.infty :=
      hloc.apply_eq_of_preconnectedSpace _ _
    _ = polesCount f := N_infty_eq f

/-- Every ordinary fibre has cardinality at most the proper-map degree
recorded by `polesCount`. -/
theorem fibre_encard_le_polesCount
    (f : MeromorphicFunction X)
    (hdiv : (f.div : Divisor X) ≠ 0)
    (d : ℕ) (hpoles : polesCount f = (d : ℤ))
    (w : RiemannSphere) :
    (f.toRiemannSphere ⁻¹' {w}).encard ≤ d := by
  classical
  let S : Set X := f.toRiemannSphere ⁻¹' {w}
  have hSfinite : S.Finite :=
    fibre_finite_of_div_ne_zero f hdiv w
  have hsum :
      fibreMult f w =
        ∑ x ∈ hSfinite.toFinset, localDeg f w x := by
    rw [fibreMult,
      finsum_mem_eq_finite_toFinset_sum _ hSfinite]
  have hcard :
      (hSfinite.toFinset.card : ℤ) ≤
        ∑ x ∈ hSfinite.toFinset, localDeg f w x := by
    calc
      (hSfinite.toFinset.card : ℤ) =
          ∑ _x ∈ hSfinite.toFinset, (1 : ℤ) := by simp
      _ ≤ ∑ x ∈ hSfinite.toFinset, localDeg f w x := by
        apply Finset.sum_le_sum
        intro x hx
        have hxS : x ∈ S := by
          simpa only [Set.Finite.mem_toFinset] using hx
        exact localDeg_pos_of_mem_fibre f hdiv w x hxS
  have hcard_d : hSfinite.toFinset.card ≤ d := by
    exact_mod_cast hcard.trans_eq
      (hsum ▸ (fibreMult_eq_polesCount f hdiv w).trans hpoles)
  simpa [S, hSfinite.encard_eq_coe_toFinset_card] using hcard_d

end LowPoleDegreeFibres
end SdpBounds
