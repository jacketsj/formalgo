import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Mediating analytic chart transitions through a third chart
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace AtlasLocalMediation

/-- If every overlap point of two charts lies in a third chart, and both
charts have analytic changes of coordinates to that third chart, then their
mutual change of coordinates is analytic. -/
theorem mem_of_mem_via
    {M : Type*} [TopologicalSpace M]
    (e e' k : OpenPartialHomeomorph M ℂ)
    (hcover : e.source ∩ e'.source ⊆ k.source)
    (he :
      e.symm.trans k ∈ contDiffGroupoid ω 𝓘(ℂ))
    (he' :
      e'.symm.trans k ∈ contDiffGroupoid ω 𝓘(ℂ)) :
    e.symm.trans e' ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  let t := e.symm.trans e'
  let a := e.symm.trans k
  let b := e'.symm.trans k
  let q := a.trans b.symm
  have hq : q ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).trans he
      ((contDiffGroupoid ω 𝓘(ℂ)).symm he')
  apply (contDiffGroupoid ω 𝓘(ℂ)).mem_of_eqOnSource hq
  change t ≈ q
  constructor
  · ext z
    simp only [t, q, a, b,
      OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hz, hz'⟩
      have hxk : e.symm z ∈ k.source :=
        hcover ⟨e.map_target hz, hz'⟩
      refine ⟨⟨hz, hxk⟩, ?_⟩
      constructor
      · exact k.map_source hxk
      · change
          k.symm ((e.symm.trans k) z) ∈ e'.source
        rw [OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, k.leftInvOn hxk]
        exact hz'
    · rintro ⟨⟨hz, hxk⟩, _hk, hz'⟩
      refine ⟨hz, ?_⟩
      change
        k.symm ((e.symm.trans k) z) ∈ e'.source at hz'
      rw [OpenPartialHomeomorph.coe_trans,
        Function.comp_apply, k.leftInvOn hxk] at hz'
      exact hz'
  · intro z hz
    simp only [t, q, a,
      OpenPartialHomeomorph.coe_trans,
      Function.comp_apply]
    have hz' :
        z ∈ e.target ∧ e.symm z ∈ e'.source := by
      simpa only [t,
        OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source,
        Set.mem_inter_iff, Set.mem_preimage] using hz
    have hxk : e.symm z ∈ k.source :=
      hcover ⟨e.map_target hz'.1, hz'.2⟩
    have hy :
        e' (e.symm z) ∈ b.source := by
      change
        e' (e.symm z) ∈
          (e'.symm.trans k).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨e'.map_source hz'.2, ?_⟩
      change e'.symm (e' (e.symm z)) ∈ k.source
      rw [e'.leftInvOn hz'.2]
      exact hxk
    have hb := b.leftInvOn hy
    have hbeq :
        b (e' (e.symm z)) =
          k (e.symm z) := by
      dsimp only [b]
      simp only [OpenPartialHomeomorph.coe_trans,
        Function.comp_apply]
      rw [e'.leftInvOn hz'.2]
    rw [hbeq] at hb
    exact hb.symm

/-- Local form of `mem_of_mem_via`: it is enough that the mediating chart
contain the one overlap point under consideration. -/
theorem exists_restr_mem_via
    {M : Type*} [TopologicalSpace M]
    (e e' k : OpenPartialHomeomorph M ℂ)
    {z : ℂ}
    (hz : z ∈ (e.symm.trans e').source)
    (hxk : e.symm z ∈ k.source)
    (he :
      e.symm.trans k ∈ contDiffGroupoid ω 𝓘(ℂ))
    (he' :
      e'.symm.trans k ∈ contDiffGroupoid ω 𝓘(ℂ)) :
    ∃ s : Set ℂ, IsOpen s ∧ z ∈ s ∧
      (e.symm.trans e').restr s ∈
        contDiffGroupoid ω 𝓘(ℂ) := by
  let t := e.symm.trans e'
  let a := e.symm.trans k
  let b := e'.symm.trans k
  let q := a.trans b.symm
  let s : Set ℂ := e.target ∩ e.symm ⁻¹' k.source
  have hs : IsOpen s :=
    e.isOpen_inter_preimage_symm k.open_source
  have hzt :
      z ∈ e.target ∧ e.symm z ∈ e'.source := by
    simpa only [t,
      OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage] using hz
  have hzs : z ∈ s := ⟨hzt.1, hxk⟩
  refine ⟨s, hs, hzs, ?_⟩
  have hq : q ∈ contDiffGroupoid ω 𝓘(ℂ) :=
    (contDiffGroupoid ω 𝓘(ℂ)).trans he
      ((contDiffGroupoid ω 𝓘(ℂ)).symm he')
  apply (contDiffGroupoid ω 𝓘(ℂ)).mem_of_eqOnSource hq
  change t.restr s ≈ q
  constructor
  · ext w
    simp only [t, q, a, b, s,
      t.restr_source' s hs,
      OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hw, hw'⟩, _, hwk⟩
      refine ⟨⟨hw, hwk⟩, ?_⟩
      constructor
      · exact k.map_source hwk
      · change
          k.symm ((e.symm.trans k) w) ∈ e'.source
        rw [OpenPartialHomeomorph.coe_trans,
          Function.comp_apply, k.leftInvOn hwk]
        exact hw'
    · rintro ⟨⟨hw, hwk⟩, _hk, hw'⟩
      change
        k.symm ((e.symm.trans k) w) ∈ e'.source at hw'
      rw [OpenPartialHomeomorph.coe_trans,
        Function.comp_apply, k.leftInvOn hwk] at hw'
      exact ⟨⟨hw, hw'⟩, hw, hwk⟩
  · intro w hw
    have hwt :
        w ∈ t.source := by
      rw [t.restr_source' s hs] at hw
      exact hw.1
    have hw' :
        w ∈ e.target ∧ e.symm w ∈ e'.source := by
      simpa only [t,
        OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source,
        Set.mem_inter_iff, Set.mem_preimage] using hwt
    have hwk :
        e.symm w ∈ k.source := by
      rw [t.restr_source' s hs] at hw
      exact hw.2.2
    have hy :
        e' (e.symm w) ∈ b.source := by
      change
        e' (e.symm w) ∈
          (e'.symm.trans k).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨e'.map_source hw'.2, ?_⟩
      change e'.symm (e' (e.symm w)) ∈ k.source
      rw [e'.leftInvOn hw'.2]
      exact hwk
    have hb := b.leftInvOn hy
    have hbeq :
        b (e' (e.symm w)) =
          k (e.symm w) := by
      dsimp only [b]
      simp only [OpenPartialHomeomorph.coe_trans,
        Function.comp_apply]
      rw [e'.leftInvOn hw'.2]
    rw [hbeq] at hb
    simp only [OpenPartialHomeomorph.restr_apply, t, q, a,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact hb.symm

/-- A transition belongs to the analytic groupoid if every point of its
source admits a chart through which both original charts have analytic
transitions. -/
theorem mem_of_locally_via
    {M : Type*} [TopologicalSpace M]
    (e e' : OpenPartialHomeomorph M ℂ)
    (h :
      ∀ z ∈ (e.symm.trans e').source,
        ∃ k : OpenPartialHomeomorph M ℂ,
          e.symm z ∈ k.source ∧
          e.symm.trans k ∈ contDiffGroupoid ω 𝓘(ℂ) ∧
          e'.symm.trans k ∈ contDiffGroupoid ω 𝓘(ℂ)) :
    e.symm.trans e' ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  apply (contDiffGroupoid ω 𝓘(ℂ)).locality
  intro z hz
  obtain ⟨k, hxk, he, he'⟩ := h z hz
  exact exists_restr_mem_via e e' k hz hxk he he'

end AtlasLocalMediation
end SdpBounds
