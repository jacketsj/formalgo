import SdpBounds.Proofs.PathPrimitiveAlgebra
import Jacobians.SphereTopology.GenusZeroOfSphere

/-!
# Linearity and the zero-period primitive theorem

The primitive-continuation integral supplied by the Jacobians development
is defined by choosing local primitives along a continuous path.  This file
proves that it is complex-linear in the holomorphic one-form.  For addition
we use one common subdivision and add the two block primitives; thus the
proof does not assume regularity of the path.

We also record the precise monodromy statement needed below: if every loop
at one base point has zero primitive-continuation integral, then the form
has a global holomorphic primitive and hence vanishes on a compact connected
Riemann surface.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set

set_option backward.isDefEq.respectTransparency false

namespace SdpBounds
namespace PathPrimitiveLinearity

open Jacobians
open PathPrimitiveAlgebra

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

private theorem isLocalPrimitiveOn_zero :
    IsLocalPrimitiveOn (0 : HolomorphicOneForms X) (fun _ => 0) Set.univ := by
  intro x _
  constructor
  · exact mdifferentiableAt_const
  · intro v
    rw [mfderiv_const]
    rfl

private theorem isLocalPrimitiveOn_add
    {η θ : HolomorphicOneForms X}
    {F H : X → ℂ} {U : Set X}
    (hF : IsLocalPrimitiveOn η F U)
    (hH : IsLocalPrimitiveOn θ H U) :
    IsLocalPrimitiveOn (η + θ) (F + H) U := by
  intro x hx
  have hFx := hF x hx
  have hHx := hH x hx
  constructor
  · exact hFx.1.add hHx.1
  · intro v
    change
      η.toFun x v + θ.toFun x v =
        mfderiv 𝓘(ℂ) 𝓘(ℂ) (F + H) x v
    rw [mfderiv_add hFx.1 hHx.1]
    rw [hFx.2 v, hHx.2 v]
    rfl

private theorem isLocalPrimitiveOn_smul
    (a : ℂ) {η : HolomorphicOneForms X}
    {F : X → ℂ} {U : Set X}
    (hF : IsLocalPrimitiveOn η F U) :
    IsLocalPrimitiveOn (a • η) (a • F) U := by
  intro x hx
  have hFx := hF x hx
  constructor
  · exact hFx.1.const_smul a
  · intro v
    change
      a * η.toFun x v =
        mfderiv 𝓘(ℂ) 𝓘(ℂ) (a • F) x v
    rw [const_smul_mfderiv hFx.1 a]
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, hFx.2 v]
    rfl

/-- The primitive-continuation integral of the zero form is zero along
every continuous path. -/
@[simp] theorem pathPrimValue_zero
    {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    pathPrimValue (0 : HolomorphicOneForms X) γ hγ = 0 := by
  let C : PrimitiveChain (0 : HolomorphicOneForms X) γ :=
    { n := 1
      t := fun k => if k = 0 then 0 else 1
      t_zero := by simp
      t_stab := fun k hk => by rw [if_neg (by omega)]
      mono := by
        intro i j hij
        by_cases hi : i = 0
        · subst i
          by_cases hj : j = 0
          · simp [hj]
          · simp [hj]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      U := fun _ => Set.univ
      F := fun _ _ => 0
      isOpen := fun _ => isOpen_univ
      prim := fun _ => isLocalPrimitiveOn_zero
      covers := fun _ _ _ => Set.mem_univ _ }
  rw [pathPrimValue_eq _ hγ C]
  change
    (∑ i ∈ Finset.range 1,
      ((fun _ _ => (0 : ℂ)) i (γ ((fun k => if k = 0 then 0 else 1) (i + 1))) -
        (fun _ _ => (0 : ℂ)) i (γ ((fun k => if k = 0 then 0 else 1) i)))) = 0
  simp

/-- Scalar multiplication passes through primitive-continuation
integration along an arbitrary continuous path. -/
theorem pathPrimValue_smul
    (a : ℂ) (η : HolomorphicOneForms X)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    pathPrimValue (a • η) γ hγ =
      a * pathPrimValue η γ hγ := by
  obtain ⟨C⟩ := exists_primitiveChain η hγ
  let Ca : PrimitiveChain (a • η) γ :=
    { n := C.n
      t := C.t
      t_zero := C.t_zero
      t_stab := C.t_stab
      mono := C.mono
      U := C.U
      F := fun i => a • C.F i
      isOpen := C.isOpen
      prim := fun i => isLocalPrimitiveOn_smul a (C.prim i)
      covers := C.covers }
  rw [pathPrimValue_eq _ hγ Ca, pathPrimValue_eq _ hγ C]
  simp only [PrimitiveChain.value]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change
    a * C.F i (γ (C.t (i + 1))) -
        a * C.F i (γ (C.t i)) =
      a * (C.F i (γ (C.t (i + 1))) -
        C.F i (γ (C.t i)))
  ring

/-- Two forms have primitive chains on one common subdivision, with
block primitives whose sums are primitives of the sum form. -/
private theorem exists_common_primitiveChains
    (η θ : HolomorphicOneForms X)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    ∃ (Cη : PrimitiveChain η γ)
      (Cθ : PrimitiveChain θ γ)
      (Csum : PrimitiveChain (η + θ) γ),
      Cη.n = Cθ.n ∧ Cη.n = Csum.n ∧
      Cη.t = Cθ.t ∧ Cη.t = Csum.t ∧
      ∀ i, Csum.F i = Cη.F i + Cθ.F i := by
  classical
  have hdata :
      ∀ x : X,
        ∃ (U : Set X) (F H : X → ℂ),
          IsOpen U ∧ x ∈ U ∧
          IsLocalPrimitiveOn η F U ∧
          IsLocalPrimitiveOn θ H U := by
    intro x
    obtain ⟨Uη, F, hUη, hxη, _, hF⟩ :=
      exists_isLocalPrimitiveOn η x
    obtain ⟨Uθ, H, hUθ, hxθ, _, hH⟩ :=
      exists_isLocalPrimitiveOn θ x
    exact
      ⟨Uη ∩ Uθ, F, H, hUη.inter hUθ, ⟨hxη, hxθ⟩,
        hF.mono inter_subset_left, hH.mono inter_subset_right⟩
  choose U F H hUo hxU hF hH using hdata
  let γ' : Set.Icc (0 : ℝ) 1 → X := fun s => γ s
  have hγ'c : Continuous γ' := hγ.restrict
  let cover : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) :=
    fun τ => γ' ⁻¹' U (γ' τ)
  have hcoverOpen : ∀ τ, IsOpen (cover τ) :=
    fun τ => (hUo _).preimage hγ'c
  have hcoverAll :
      (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆
        ⋃ τ, cover τ := by
    intro τ _
    exact Set.mem_iUnion.mpr ⟨τ, hxU _⟩
  obtain ⟨t, ht0, htmono, ⟨m, hm⟩, hblocks⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc
      zero_le_one hcoverOpen hcoverAll
  choose τ hτ using hblocks
  let n := m + 1
  let tr : ℕ → ℝ := fun k => (t k : ℝ)
  have htr0 : tr 0 = 0 := by exact_mod_cast ht0
  have htrStab : ∀ k, n ≤ k → tr k = 1 := by
    intro k hk
    exact_mod_cast hm k (le_trans (Nat.le_succ m) hk)
  have htrMono : Monotone tr :=
    fun _ _ hij => Subtype.coe_le_coe.mpr (htmono hij)
  have hcovers :
      ∀ i, ∀ s ∈ Set.Icc (tr i) (tr (i + 1)),
        γ s ∈ U (γ' (τ i)) := by
    intro i s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (t i).2.1 hs.1,
        le_trans hs.2 (t (i + 1)).2.2⟩
    have hsblock :
        (⟨s, hs01⟩ : Set.Icc (0 : ℝ) 1) ∈
          Set.Icc (t i) (t (i + 1)) :=
      ⟨hs.1, hs.2⟩
    exact hτ i hsblock
  let Cη : PrimitiveChain η γ :=
    { n := n
      t := tr
      t_zero := htr0
      t_stab := htrStab
      mono := htrMono
      U := fun i => U (γ' (τ i))
      F := fun i => F (γ' (τ i))
      isOpen := fun i => hUo _
      prim := fun i => hF _
      covers := hcovers }
  let Cθ : PrimitiveChain θ γ :=
    { n := n
      t := tr
      t_zero := htr0
      t_stab := htrStab
      mono := htrMono
      U := fun i => U (γ' (τ i))
      F := fun i => H (γ' (τ i))
      isOpen := fun i => hUo _
      prim := fun i => hH _
      covers := hcovers }
  let Csum : PrimitiveChain (η + θ) γ :=
    { n := n
      t := tr
      t_zero := htr0
      t_stab := htrStab
      mono := htrMono
      U := fun i => U (γ' (τ i))
      F := fun i => F (γ' (τ i)) + H (γ' (τ i))
      isOpen := fun i => hUo _
      prim := fun i => isLocalPrimitiveOn_add (hF _) (hH _)
      covers := hcovers }
  exact ⟨Cη, Cθ, Csum, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Addition passes through primitive-continuation integration along an
arbitrary continuous path. -/
theorem pathPrimValue_add
    (η θ : HolomorphicOneForms X)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    pathPrimValue (η + θ) γ hγ =
      pathPrimValue η γ hγ + pathPrimValue θ γ hγ := by
  obtain ⟨Cη, Cθ, Csum, hnηθ, hnηsum, htηθ, htηsum, hF⟩ :=
    exists_common_primitiveChains η θ hγ
  rw [pathPrimValue_eq _ hγ Csum,
    pathPrimValue_eq _ hγ Cη,
    pathPrimValue_eq _ hγ Cθ]
  simp only [PrimitiveChain.value]
  rw [← hnηsum, ← hnηθ, ← htηsum, ← htηθ]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hF i]
  change
    (Cη.F i (γ (Cη.t (i + 1))) +
          Cθ.F i (γ (Cη.t (i + 1)))) -
        (Cη.F i (γ (Cη.t i)) +
          Cθ.F i (γ (Cη.t i))) =
      (Cη.F i (γ (Cη.t (i + 1))) -
          Cη.F i (γ (Cη.t i))) +
        (Cθ.F i (γ (Cη.t (i + 1))) -
          Cθ.F i (γ (Cη.t i)))
  ring

/-- Integration along a fixed continuous path is a complex-linear
functional on holomorphic one-forms. -/
noncomputable def pathPrimLinearMap
    {x y : X} (p : Path x y) :
    HolomorphicOneForms X →ₗ[ℂ] ℂ where
  toFun η :=
    pathPrimValue η p.extend p.continuous_extend.continuousOn
  map_add' η θ :=
    pathPrimValue_add η θ p.continuous_extend.continuousOn
  map_smul' a η := by
    simpa using
      pathPrimValue_smul a η p.continuous_extend.continuousOn

/-- If all loops at `x₀` have zero integral, any two paths from `x₀`
to the same endpoint have equal integrals. -/
theorem pathPrimValue_eq_of_all_based_loops_zero
    (η : HolomorphicOneForms X) (x₀ : X)
    (hloop :
      ∀ q : Path x₀ x₀,
        pathPrimValue η q.extend
          q.continuous_extend.continuousOn = 0)
    {y : X} (p q : Path x₀ y) :
    pathPrimValue η p.extend p.continuous_extend.continuousOn =
      pathPrimValue η q.extend q.continuous_extend.continuousOn := by
  have h :=
    hloop (p.trans q.symm)
  rw [pathPrimValue_trans, pathPrimValue_symm] at h
  linear_combination h

/-- Vanishing of every loop integral at one base point produces a global
holomorphic primitive.  This is the monodromy construction with the
period-zero hypothesis replacing simple connectivity. -/
theorem exists_globalPrimitive_of_all_based_loops_zero
    [Nonempty X]
    (η : HolomorphicOneForms X) (x₀ : X)
    (hloop :
      ∀ q : Path x₀ x₀,
        pathPrimValue η q.extend
          q.continuous_extend.continuousOn = 0) :
    ∃ F : X → ℂ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ∀ (x : X) (v : TangentSpace 𝓘(ℂ) x),
        η.toFun x v =
          mfderiv 𝓘(ℂ) 𝓘(ℂ) F x v := by
  letI : LocPathConnectedSpace X :=
    ChartedSpace.locPathConnectedSpace (H := ℂ) X
  letI : PathConnectedSpace X :=
    PathConnectedSpace.of_locPathConnectedSpace
  let F : X → ℂ := fun z =>
    pathPrimValue η (PathConnectedSpace.somePath x₀ z).extend
      (PathConnectedSpace.somePath x₀ z).continuous_extend.continuousOn
  have hkey :
      ∀ (B : Set X) (G : X → ℂ),
        IsOpen B → IsPathConnected B →
        IsLocalPrimitiveOn η G B →
        ∀ x ∈ B, ∀ z ∈ B,
          F z = G z + (F x - G x) := by
    intro B G hBo hBpc hG x hxB z hzB
    obtain hjoin := hBpc.joinedIn x hxB z hzB
    let q : Path x z := hjoin.somePath
    have hqB : ∀ τ : Set.Icc (0 : ℝ) 1, q τ ∈ B :=
      hjoin.somePath_mem
    have hchoice :
        pathPrimValue η
            ((PathConnectedSpace.somePath x₀ x).trans q).extend
            _ =
          pathPrimValue η
            (PathConnectedSpace.somePath x₀ z).extend
            _ :=
      pathPrimValue_eq_of_all_based_loops_zero
        η x₀ hloop _ _
    have hblock :=
      pathPrimValue_trans_primitive_block η
        (PathConnectedSpace.somePath x₀ x)
        hBo hG q hqB
    change
      pathPrimValue η
          (PathConnectedSpace.somePath x₀ z).extend
          _ =
        G z +
          (pathPrimValue η
            (PathConnectedSpace.somePath x₀ x).extend _ - G x)
    rw [← hchoice, hblock]
    ring
  refine ⟨F, ?_, ?_⟩
  · intro x
    obtain ⟨B, G, hBo, hxB, hBpc, hG⟩ :=
      exists_isLocalPrimitiveOn η x
    have hloc :
        F =ᶠ[𝓝 x] (G + fun _ => (F x - G x)) := by
      filter_upwards [hBo.mem_nhds hxB] with z hz
      exact hkey B G hBo hBpc hG x hxB z hz
    exact MDifferentiableAt.congr_of_eventuallyEq
      ((hG x hxB).1.add mdifferentiableAt_const) hloc
  · intro x v
    obtain ⟨B, G, hBo, hxB, hBpc, hG⟩ :=
      exists_isLocalPrimitiveOn η x
    have hloc :
        F =ᶠ[𝓝 x] (G + fun _ => (F x - G x)) := by
      filter_upwards [hBo.mem_nhds hxB] with z hz
      exact hkey B G hBo hBpc hG x hxB z hz
    have hmf :
        mfderiv 𝓘(ℂ) 𝓘(ℂ) F x =
          mfderiv 𝓘(ℂ) 𝓘(ℂ)
            (G + fun _ => (F x - G x)) x :=
      hloc.mfderiv_eq
    have hmfG :
        mfderiv 𝓘(ℂ) 𝓘(ℂ)
            (G + fun _ => (F x - G x)) x =
          mfderiv 𝓘(ℂ) 𝓘(ℂ) G x := by
      rw [mfderiv_add (hG x hxB).1 mdifferentiableAt_const,
        mfderiv_const]
      exact add_zero _
    rw [hmf, hmfG]
    exact (hG x hxB).2 v

/-- A holomorphic one-form whose integrals vanish on all loops at one
base point is zero. -/
theorem holomorphicOneForm_eq_zero_of_all_based_loops_zero
    [Nonempty X]
    (η : HolomorphicOneForms X) (x₀ : X)
    (hloop :
      ∀ q : Path x₀ x₀,
        pathPrimValue η q.extend
          q.continuous_extend.continuousOn = 0) :
    η = 0 := by
  obtain ⟨F, hF, hprim⟩ :=
    exists_globalPrimitive_of_all_based_loops_zero η x₀ hloop
  exact
    Jacobians.holomorphicOneForm_eq_zero_of_hasPrimitive
      η F hF hprim

end PathPrimitiveLinearity
end SdpBounds
