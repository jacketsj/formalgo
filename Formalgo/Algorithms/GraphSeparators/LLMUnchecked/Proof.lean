import Formalgo.Algorithms.GraphSeparators.LLMUnchecked.GraphClasses
import Formalgo.Algorithms.GraphSeparators.LLMUnchecked.Codec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordApplications

set_option linter.all false

/-! # Unchecked proof bridge for `Formalgo.Algorithms.GraphSeparators`

LLM-generated; not checked by a human.

Connects `tMasterUnifiedVertexCut` (via `preSepProg`, `Certificate.prependList`, `postCutProg`,
and `MachineKit.ChannelWord.solvableMonteCarlo_of_certificate`) and
`Math.inducedMinorFree_separatingDecomp_logLog` to all top-level theorems in
`Formalgo.Algorithms.GraphSeparators.Statement`.
-/

set_option linter.style.longLine false

namespace Formalgo.Algorithms.GraphSeparators.LLMUnchecked

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open Formalgo.Algorithms.GraphSeparators
open Formalgo.Algorithms.GraphSeparators.LLMUnchecked.Codec
open BlockFlow.Word.DirectedSpectral

/-! ## 1. Local copies of `GraphSeparators.Statement` definitions (definitionally identical) -/

def boundary' {n : ℕ} (Γ : SimpleGraph (Fin n)) (S : Set (Fin n)) : Set (Fin n) :=
  {v | v ∉ S ∧ ∃ u ∈ S, Γ.Adj u v}

noncomputable def deg' {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  open Classical in (Finset.univ.filter fun u => Γ.Adj v u).card

def IsProbMeasure' {n : ℕ} (π : Fin n → ℝ) : Prop :=
  (∀ v, 0 < π v) ∧ ∑ v : Fin n, π v = 1

noncomputable def measure' {n : ℕ} (π : Fin n → ℝ) (S : Set (Fin n)) : ℝ :=
  open Classical in ∑ v : Fin n, if v ∈ S then π v else 0

noncomputable def unifMeasure' (n : ℕ) : Fin n → ℝ :=
  fun _ => 1 / (n : ℝ)

def ball' {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) : Set (Fin n) :=
  (fun S => S ∪ {u | ∃ w ∈ S, Γ.Adj w u})^[r] {v}

noncomputable def ballEntropyProfile' {n : ℕ} (π : Fin n → ℝ)
    (Γ : SimpleGraph (Fin n)) : ℝ :=
  sInf { x : ℝ | ∃ r : ℕ, 1 ≤ r ∧
    x = ((∑ v : Fin n, π v * Real.log (measure' π (ball' Γ v r) / π v)) +
          (1 / 2 + Real.log 2) * (r : ℝ)) /
        (∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ)) }

def HasComponentSeparator' {k : ℕ} (Γ : SimpleGraph (Fin k)) (μ : Fin k → ℝ)
    (s θ : ℝ) : Prop :=
  ∃ Z : Set (Fin k), (Z.ncard : ℝ) ≤ s ∧
    ∀ comp : (Γ.induce {v : Fin k | v ∉ Z}).ConnectedComponent,
      measure' μ {v | ∃ hv : v ∉ Z,
        (Γ.induce {x : Fin k | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ = comp} ≤ θ

noncomputable def lambda2Star' {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
    (∀ j, ∑ v, π v * f v j = 0) ∧ (∑ v, π v * ∑ j, (f v j) ^ 2 = 1) ∧
    r = sSup { q : ℝ | ∃ w : Fin n → Fin n → ℝ,
      (∀ u v, 0 ≤ w u v) ∧ (∀ u v, w u v = w v u) ∧ (∀ u v, ¬ Γ.Adj u v → w u v = 0) ∧
      (∀ v, ∑ u, w u v ≤ π v) ∧
      q = (1 / 2 : ℝ) * ∑ u, ∑ v, w u v * ∑ j, (f u j - f v j) ^ 2 } }

noncomputable def invDegSpectralExpansion' {n : ℕ} (Γ : SimpleGraph (Fin n)) : ℝ :=
  let π := unifMeasure' n
  sInf { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
    (∀ j, ∑ v, π v * f v j = 0) ∧ (∑ v, π v * ∑ j, (f v j) ^ 2 = 1) ∧
    (∀ v, ∑ j, (f v j) ^ 2 ≤ 5 / 3) ∧
    r = sSup { q : ℝ | ∃ x : Fin n → Fin n → ℝ,
      (∀ u v, 0 ≤ x u v) ∧ (∀ u v, ¬ Γ.Adj u v → x u v = 0) ∧
      (∀ v, ∑ u, x u v = ∑ u, x v u) ∧
      (∀ v, ∑ u, x u v ≤ ((deg' Γ v : ℝ) + 1)⁻¹) ∧
      q = ∑ u, ∑ v, x u v * ∑ j, (f u j - f v j) ^ 2 } }

def UniversalSeparator' (C c : ℝ) : IOSpec PubInput PubOutput where
  valid := fun ⟨n, Γ⟩ output =>
    2 ≤ n →
    ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
      let π := unifMeasure' n
      let δ : ℝ := (1 : ℝ) / n
      let m : ℝ := Γ.edgeSet.ncard
      let bnd : ℝ := min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ)
      c * (n : ℝ) ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) ∧
      (4 ≤ n → IsPlanar Γ →
        let B := C * Real.sqrt (n : ℝ) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (4 ≤ n → ∀ {g : ℕ}, g ≤ n → OrientableGenusAtMost Γ g →
        let B := C * Real.sqrt (((g : ℝ) + 1) * (n : ℝ)) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (4 ≤ n → ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
        let B := C * ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (n : ℝ)) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (∀ {lam : ℝ}, 0 ≤ lam →
        (∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : Fin k → ℝ),
          IsProbMeasure' μ → (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
          lambda2Star' (Γ.comap ι) μ ≤ lam) →
        let B := C * (n : ℝ) * Real.sqrt (lam * ballEntropyProfile' π Γ) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (∀ {d s : ℝ}, 0 ≤ d → 0 ≤ s →
        (∑ v : Fin n, (deg' Γ v : ℝ)) ≤ 2 * d * (n : ℝ) →
        (∀ (k : ℕ) (ι : Fin k ↪ Fin n) (μ : Fin k → ℝ),
          IsProbMeasure' μ → HasComponentSeparator' (Γ.comap ι) μ s (2 / 3)) →
        let B := C * Real.sqrt (s * (1 + Real.log (1 + 2 * d)) * (n : ℝ)) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (4 ≤ n → ∀ {d : ℕ}, 2 ≤ d → IsMixedBallSphereGraph d Γ →
        let D : ℝ := ∑ v : Fin n, ((deg' Γ v : ℝ) + 1)
        let B := C * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (IsMixedBallSphereGraph 2 Γ →
        let B := C * Real.sqrt (m + (n : ℝ)) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (∀ {d k : ℕ}, 2 ≤ d → IsKNNGraph d k Γ →
        let B := C * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
            ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (∀ {d p : ℕ}, 2 ≤ d → IsPlyBallGraph d p Γ →
        let B := C * Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
            ((p : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) + C * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (∀ {h : ℕ} (H : SimpleGraph (Fin h)), IsInducedMinorFree H Γ →
        let logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeSet.ncard : ℝ) 2))
        let B := C * Real.sqrt ((h : ℝ) + (H.edgeSet.ncard : ℝ) + 1) * logM ^ 2 *
            Real.sqrt (m + (n : ℝ)) + C * logM * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (∀ {N h : ℕ}, 2 ≤ h → ∀ (H_host : SimpleGraph (Fin N)),
        IsKhMinorFree H_host h → IsRegionIntersectionGraph H_host Γ →
        let B := C * (h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2 *
            Real.sqrt (m + (n : ℝ)) + C * Real.log (4 * (h : ℝ)) * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (4 ≤ n → ∀ {β γ_ub : ℝ}, 0 < β → 1 ≤ γ_ub →
        invDegSpectralExpansion' Γ ≤ γ_ub →
        (∀ (ℓ : Fin n → ℝ), (∀ v, 0 ≤ ℓ v) → HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
        let B := C * max β 1 * Real.sqrt γ_ub * Real.sqrt (m + (n : ℝ)) +
          C * max β 1 * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (4 ≤ n → ∀ {σ γ_ub : ℝ} {τ : ℕ}, 1 ≤ σ → 1 ≤ τ → 1 ≤ γ_ub →
        invDegSpectralExpansion' Γ ≤ γ_ub →
        (∀ (ℓ : Fin n → ℝ), (∀ v, 0 ≤ ℓ v) → HasSparseCover Γ ℓ (1 / 10) σ τ) →
        let α := σ * Real.log (4 * (τ : ℝ))
        let B := C * α * Real.sqrt γ_ub * Real.sqrt (m + (n : ℝ)) +
          C * α * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c)) ∧
      (4 ≤ n → ∀ {α γ_ub : ℝ}, 0 < α → 1 ≤ γ_ub →
        invDegSpectralExpansion' Γ ≤ γ_ub →
        (∀ (ℓ : Fin n → ℝ), (∀ v, 0 ≤ ℓ v) → HasPaddedDecomp Γ ℓ (1 / 10) α) →
        let B := C * max α 1 * Real.sqrt γ_ub * Real.sqrt (m + (n : ℝ)) +
          C * max α 1 * (n : ℝ) * δ
        bnd ≤ B ∧ HasComponentSeparator' Γ π B (1 - c))

/-! ## 2. Exact bridges (`GraphClasses` / local `Statement` defs ↔ `DirectedSpectralCuts.Math`) -/

private def toMathRotation {V : Type*} {G : SimpleGraph V} (R : RotationSystem G) :
    Math.RotationSystem G :=
  ⟨R.rotation, R.stays_at_vertex, R.one_vertex_cycle⟩

private def ofMathRotation {V : Type*} {G : SimpleGraph V} (R : Math.RotationSystem G) :
    RotationSystem G :=
  ⟨R.rotation, R.stays_at_vertex, R.one_vertex_cycle⟩

private theorem orientableGenusAtMost_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (g : ℕ) :
    OrientableGenusAtMost G g ↔ Math.OrientableGenusAtMost G g := by
  constructor
  · rintro ⟨R, h, hle, heuler⟩; exact ⟨toMathRotation R, h, hle, heuler⟩
  · rintro ⟨R, h, hle, heuler⟩; exact ⟨ofMathRotation R, h, hle, heuler⟩

private theorem isPlanar_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsPlanar G ↔ Math.IsPlanar G := orientableGenusAtMost_iff G 0

private theorem isKhMinorFree_iff {V : Type*} (G : SimpleGraph V) (h : ℕ) :
    IsKhMinorFree G h ↔ Math.IsKhMinorFree G h := Iff.rfl

private theorem isInducedMinorFree_iff {k n : ℕ} (H : SimpleGraph (Fin k)) (Γ : SimpleGraph (Fin n)) :
    IsInducedMinorFree H Γ ↔ Math.IsInducedMinorFree H Γ := Iff.rfl

private theorem isRegionIntersectionGraph_iff {n N : ℕ} (H_host : SimpleGraph (Fin N))
    (Γ : SimpleGraph (Fin n)) :
    IsRegionIntersectionGraph H_host Γ ↔ Math.IsRegionIntersectionGraph H_host Γ := Iff.rfl

private theorem isMixedBallSphereGraph_iff {n d : ℕ} (Γ : SimpleGraph (Fin n)) :
    IsMixedBallSphereGraph d Γ ↔ Math.IsMixedBallSphereGraph d Γ := Iff.rfl

private theorem isKNNGraph_iff {n d k : ℕ} (Γ : SimpleGraph (Fin n)) :
    IsKNNGraph d k Γ ↔ Math.IsKNNGraph d k Γ := Iff.rfl

private theorem isPlyBallGraph_iff {n d p : ℕ} (Γ : SimpleGraph (Fin n)) :
    IsPlyBallGraph d p Γ ↔ Math.IsPlyBallGraph d p Γ := Iff.rfl

private theorem vertexPathLen_eq {n : ℕ} {Γ : SimpleGraph (Fin n)} (ℓ : Fin n → ℝ) :
    ∀ {u v : Fin n} (p : Γ.Walk u v), vertexPathLen ℓ p = Math.vertexPathLen ℓ p
  | _, _, .nil => rfl
  | _, _, .cons _ p => by simp only [vertexPathLen, Math.vertexPathLen, vertexPathLen_eq ℓ p]

private theorem vertexDist_eq {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ) (u v : Fin n) :
    vertexDist Γ ℓ u v = Math.vertexDist Γ ℓ u v := by
  unfold vertexDist Math.vertexDist; congr 1; ext r; simp only [Set.mem_setOf_eq, vertexPathLen_eq]

private theorem hasWeakDiamSeparatingDecomp_iff {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ β : ℝ) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ β ↔ Math.HasWeakDiamSeparatingDecomp Γ ℓ Δ β := by
  classical unfold HasWeakDiamSeparatingDecomp Math.HasWeakDiamSeparatingDecomp; simp only [vertexDist_eq]

private theorem hasSparseCover_iff {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ σ : ℝ) (τ : ℕ) :
    HasSparseCover Γ ℓ Δ σ τ ↔ Math.HasSparseCover Γ ℓ Δ σ τ := by
  unfold HasSparseCover Math.HasSparseCover; simp only [vertexDist_eq]

private theorem hasPaddedDecomp_to_math {n : ℕ} (Γ : SimpleGraph (Fin n)) (ℓ : Fin n → ℝ)
    (Δ α : ℝ) (h : HasPaddedDecomp Γ ℓ Δ α) :
    Math.HasPaddedDecompDist Γ ℓ Δ α 0 := by
  classical
  obtain ⟨M, K, p, P, hp0, hp1, hdiam, hpad⟩ := h
  refine ⟨M, K, p, P, hp0, hp1, ?_, fun z => Finset.sum_nonneg fun ω _ => hp0 ω, ?_⟩
  · simpa only [vertexDist_eq] using hdiam
  · simpa only [vertexDist_eq] using hpad

private theorem measure'_coe {n : ℕ} (π : Math.ProbMeasure n) (S : Finset (Fin n)) :
    measure' π.weight (S : Set (Fin n)) = π.measure S := by
  classical
  unfold measure' Math.ProbMeasure.measure
  simp [Finset.sum_ite_mem]

private theorem ball'_eq {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    ∀ r : ℕ, ball' Γ v r = (Math.ball Γ v r : Set (Fin n))
  | 0 => by classical ext u; simp [ball', Math.ball]
  | r + 1 => by
    classical
    ext u
    have hstep : ball' Γ v (r + 1) = ball' Γ v r ∪ {u | ∃ w ∈ ball' Γ v r, Γ.Adj w u} :=
      Function.iterate_succ_apply' (fun S : Set (Fin n) => S ∪ {u | ∃ w ∈ S, Γ.Adj w u}) r {v}
    rw [hstep]
    simp only [Math.ball, Finset.coe_union, Finset.coe_filter, Set.mem_union,
      Set.mem_setOf_eq, Finset.mem_univ, true_and, ball'_eq Γ v r, Finset.mem_coe]

private theorem ballEntropyProfile'_eq {n : ℕ} (π : Math.ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile' π.weight Γ = Math.ballEntropyProfile π Γ := by
  unfold ballEntropyProfile' Math.ballEntropyProfile Math.profileTerm Math.ballEntropy Math.harmonicNum
  congr 1; ext x; simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨r, hr, rfl⟩ <;> refine ⟨r, hr, ?_⟩ <;>
    simp only [ball'_eq, measure'_coe]

private theorem hasComponentSeparator'_iff {k : ℕ} (Γ : SimpleGraph (Fin k))
    (μ : Math.ProbMeasure k) (s θ : ℝ) :
    HasComponentSeparator' Γ μ.weight s θ ↔ Math.HasComponentSeparator Γ μ s θ := by
  classical
  have hcomp_eq : ∀ {P Q : Fin k → Prop} (hPQ : P = Q),
      (∀ c : (Γ.induce {v : Fin k | P v}).ConnectedComponent,
        measure' μ.weight {v : Fin k | ∃ hv : P v, (Γ.induce {x : Fin k | P x}).connectedComponentMk ⟨v, hv⟩ = c} ≤ θ) ↔
      (∀ c : (Γ.induce {v : Fin k | Q v}).ConnectedComponent,
        measure' μ.weight {v : Fin k | ∃ hv : Q v, (Γ.induce {x : Fin k | Q x}).connectedComponentMk ⟨v, hv⟩ = c} ≤ θ) := by
    intro P Q hPQ; subst hPQ; rfl
  constructor
  · rintro ⟨Z, hZs, hcomp⟩
    refine ⟨Z.toFinite.toFinset, ?_, ?_⟩
    · rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    · have hPQ : (fun v : Fin k => v ∉ Z.toFinite.toFinset) = (fun v : Fin k => v ∉ Z) := by
        funext v; simp
      have h1 := (hcomp_eq hPQ).mpr hcomp
      intro c
      rw [← measure'_coe]
      have hset : (Math.compVerts Γ Z.toFinite.toFinset c : Set (Fin k)) =
          {v : Fin k | ∃ hv : v ∉ Z.toFinite.toFinset,
            (Γ.induce {x : Fin k | x ∉ Z.toFinite.toFinset}).connectedComponentMk ⟨v, hv⟩ = c} := by
        ext v; simp [Math.compVerts]
      rw [hset]; exact h1 c
  · rintro ⟨Z, hZs, hcomp⟩
    refine ⟨(Z : Set (Fin k)), by rwa [Set.ncard_coe_finset], ?_⟩
    have hPQ : (fun v : Fin k => v ∉ (Z : Set (Fin k))) = (fun v : Fin k => v ∉ Z) := by
      funext v; simp
    refine (hcomp_eq hPQ).mpr fun c => ?_
    have hc := hcomp c
    rw [← measure'_coe] at hc
    have hset : (Math.compVerts Γ Z c : Set (Fin k)) =
        {v : Fin k | ∃ hv : v ∉ Z,
          (Γ.induce {x : Fin k | x ∉ Z}).connectedComponentMk ⟨v, hv⟩ = c} := by
      ext v; simp [Math.compVerts]
    rwa [← hset]

private theorem lambda2Star'_eq {n : ℕ} (Γ : SimpleGraph (Fin n)) (π : Math.ProbMeasure n) :
    lambda2Star' Γ π.weight = Math.lambda2Star Γ π := by
  unfold lambda2Star' Math.lambda2Star Math.supDirichletEnergy Math.AdmissibleWeights
    Math.IsUnitEmbedding Math.IsCentred Math.normSq Math.vecNormSq Math.dirichletEnergy Math.sqDist
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, h1, h2, rfl⟩
    refine ⟨f, ⟨h1, h2⟩, ?_⟩
    congr 1; ext q; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, hw1, hw2, hw3, hw4, rfl⟩; exact ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩
    · rintro ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩; exact ⟨w, hw1, hw2, hw3, hw4, rfl⟩
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨f, h1, h2, ?_⟩
    congr 1; ext q; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩; exact ⟨w, hw1, hw2, hw3, hw4, rfl⟩
    · rintro ⟨w, hw1, hw2, hw3, hw4, rfl⟩; exact ⟨w, ⟨hw1, hw2, hw3, hw4⟩, rfl⟩

private theorem invDegSpectralExpansion'_eq {n U delta : ℕ} (hn : 2 ≤ n) (Γ : SimpleGraph (Fin n)) :
    invDegSpectralExpansion' Γ =
      Math.gammaKappa (mkSepData Γ U delta).toDigraph
        (BlockFlow.Word.DirectedSpectral.unifProbMeasure n (by omega))
        (Math.vertexCostCapacities (mkSepData Γ U delta).toDigraph
          (fun v => ((Math.deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity)) (5 / 3) := by
  classical
  have hbi := mkSepData_isBidirected Γ U delta
  set G := (mkSepData Γ U delta).toDigraph
  unfold invDegSpectralExpansion' Math.gammaKappa Math.IsBalanced Math.IsUnitEmbedding
    Math.IsCentred Math.normSq Math.vecNormSq Math.embedCost Math.circCost Math.sqDist
  dsimp only
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  have hsup : ∀ f : Fin n → Fin n → ℝ,
      sSup { q : ℝ | ∃ x : Fin n → Fin n → ℝ,
        (∀ u v, 0 ≤ x u v) ∧ (∀ u v, ¬ Γ.Adj u v → x u v = 0) ∧
        (∀ v, ∑ u, x u v = ∑ u, x v u) ∧
        (∀ v, ∑ u, x u v ≤ ((deg' Γ v : ℝ) + 1)⁻¹) ∧
        q = ∑ u, ∑ v, x u v * ∑ j, (f u j - f v j) ^ 2 } =
      sSup { q : ℝ | ∃ x ∈ Math.Circulations G (Math.vertexCostCapacities G
          (fun v => ((Math.deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity)),
        q = ∑ e : Fin (mkSepData Γ U delta).m,
          x e * ∑ j, (f (G.tail e) j - f (G.head e) j) ^ 2 } := by
    intro f; congr 1; ext q; simp only [Set.mem_setOf_eq]
    -- Bijection between edge-indexed `x : Fin m → ℝ` and pair-indexed `X : Fin n → Fin n → ℝ` zero off `Γ.Adj`
    let arcOf : ∀ u v : Fin n, Γ.Adj u v → Fin (mkSepData Γ U delta).m :=
      fun u v h => Classical.choose (hbi.exists_arc u v h)
    have harcOf : ∀ u v h, G.tail (arcOf u v h) = u ∧ G.head (arcOf u v h) = v :=
      fun u v h => Classical.choose_spec (hbi.exists_arc u v h)
    constructor
    · rintro ⟨X, hX0, hXoff, hXbal, hXcap, rfl⟩
      let x : Fin (mkSepData Γ U delta).m → ℝ := fun e => X (G.tail e) (G.head e)
      have hin : ∀ v, ∑ e ∈ G.inArcs v, x e = ∑ u : Fin n, X u v := by
        intro v
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u => Γ.Adj u v))
          (fun u _ hu => hXoff u v (by simpa using hu))]
        refine Finset.sum_bij (fun e _ => G.tail e) ?_ ?_ ?_ (fun e he => by
          simp only [x, (Finset.mem_filter.mp he).2])
        · intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha := hbi.adj_of_arc e; rwa [(Finset.mem_filter.mp he).2] at ha
        · intro e₁ he₁ e₂ he₂ ht
          exact hbi.injective e₁ e₂ ht ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
        · intro u hu; have huv := (Finset.mem_filter.mp hu).2
          exact ⟨arcOf u v huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (harcOf u v huv).2⟩, (harcOf u v huv).1⟩
      have hout : ∀ v, ∑ e ∈ G.outArcs v, x e = ∑ u : Fin n, X v u := by
        intro v
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u => Γ.Adj v u))
          (fun u _ hu => hXoff v u (by simpa using hu))]
        refine Finset.sum_bij (fun e _ => G.head e) ?_ ?_ ?_ (fun e he => by
          simp only [x, (Finset.mem_filter.mp he).2])
        · intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha := hbi.adj_of_arc e; rwa [(Finset.mem_filter.mp he).2] at ha
        · intro e₁ he₁ e₂ he₂ hh
          exact hbi.injective e₁ e₂ ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) hh
        · intro u hu; have hvu := (Finset.mem_filter.mp hu).2
          exact ⟨arcOf v u hvu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (harcOf v u hvu).1⟩, (harcOf v u hvu).2⟩
      refine ⟨x, ⟨fun e => hX0 _ _, fun _ => trivial, fun v => by
          show ∑ e ∈ G.inArcs v, x e = ∑ e ∈ G.outArcs v, x e; rw [hin, hout]; exact hXbal v,
        fun v => by show ∑ e ∈ G.inArcs v, x e ≤ _; rw [hin]; exact hXcap v⟩, ?_⟩
      symm
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun p : Fin n × Fin n => Γ.Adj p.1 p.2))
        (fun p _ hp => by rw [hXoff p.1 p.2 (by simpa using hp), zero_mul])]
      refine Finset.sum_bij (fun e _ => (G.tail e, G.head e)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi.adj_of_arc e⟩
      · intro e₁ _ e₂ _ hp
        exact hbi.injective e₁ e₂ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
      · intro p hp; have hadj := (Finset.mem_filter.mp hp).2
        exact ⟨arcOf p.1 p.2 hadj, Finset.mem_univ _, Prod.ext (harcOf p.1 p.2 hadj).1 (harcOf p.1 p.2 hadj).2⟩
    · rintro ⟨x, ⟨hx0, _, hxbal, hxcap⟩, rfl⟩
      let X : Fin n → Fin n → ℝ := fun u v => if h : Γ.Adj u v then x (arcOf u v h) else 0
      have hxX : ∀ e, X (G.tail e) (G.head e) = x e := fun e => by
        have ha := hbi.adj_of_arc e
        simp only [X, dif_pos ha]
        congr 1; exact hbi.injective _ _ (harcOf _ _ ha).1 (harcOf _ _ ha).2
      have hin : ∀ v, ∑ u : Fin n, X u v = ∑ e ∈ G.inArcs v, x e := fun v => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u => Γ.Adj u v))
          (fun u _ hu => by simp [X, show ¬ Γ.Adj u v by simpa using hu])]
        symm
        refine Finset.sum_bij (fun e _ => G.tail e) ?_ ?_ ?_ (fun e he => by
          rw [← (Finset.mem_filter.mp he).2, hxX])
        · intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha := hbi.adj_of_arc e; rwa [(Finset.mem_filter.mp he).2] at ha
        · intro e₁ he₁ e₂ he₂ ht
          exact hbi.injective e₁ e₂ ht ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
        · intro u hu; have huv := (Finset.mem_filter.mp hu).2
          exact ⟨arcOf u v huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (harcOf u v huv).2⟩, (harcOf u v huv).1⟩
      have hout : ∀ v, ∑ u : Fin n, X v u = ∑ e ∈ G.outArcs v, x e := fun v => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun u => Γ.Adj v u))
          (fun u _ hu => by simp [X, show ¬ Γ.Adj v u by simpa using hu])]
        symm
        refine Finset.sum_bij (fun e _ => G.head e) ?_ ?_ ?_ (fun e he => by
          rw [← (Finset.mem_filter.mp he).2, hxX])
        · intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have ha := hbi.adj_of_arc e; rwa [(Finset.mem_filter.mp he).2] at ha
        · intro e₁ he₁ e₂ he₂ hh
          exact hbi.injective e₁ e₂ ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) hh
        · intro u hu; have hvu := (Finset.mem_filter.mp hu).2
          exact ⟨arcOf v u hvu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (harcOf v u hvu).1⟩, (harcOf v u hvu).2⟩
      refine ⟨X, fun u v => by dsimp only [X]; split_ifs; exact hx0 _; exact le_rfl,
        fun u v h => by simp [X, h], fun v => by rw [hin, hout]; exact hxbal v,
        fun v => by rw [hin]; exact hxcap v, ?_⟩
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun p : Fin n × Fin n => Γ.Adj p.1 p.2))
        (fun p _ hp => by simp [X, show ¬ Γ.Adj p.1 p.2 by simpa using hp])]
      refine Finset.sum_bij (fun e _ => (G.tail e, G.head e)) ?_ ?_ ?_ (fun e _ => by rw [hxX])
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi.adj_of_arc e⟩
      · intro e₁ _ e₂ _ hp
        exact hbi.injective e₁ e₂ (congrArg Prod.fst hp) (congrArg Prod.snd hp)
      · intro p hp; have hadj := (Finset.mem_filter.mp hp).2
        exact ⟨arcOf p.1 p.2 hadj, Finset.mem_univ _, Prod.ext (harcOf p.1 p.2 hadj).1 (harcOf p.1 p.2 hadj).2⟩
  constructor
  · rintro ⟨f, h1, h2, h3, rfl⟩; exact ⟨f, ⟨⟨h1, h2⟩, h3⟩, hsup f⟩
  · rintro ⟨f, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨f, h1, h2, h3, (hsup f).symm⟩

private theorem boundary'_eq_outBoundary {n U delta : ℕ} (Γ : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    let B : Finset (Fin n) := (mkSepData Γ U delta).toDigraph.outBoundary S
    boundary' Γ (S : Set (Fin n)) = (B : Set (Fin n)) := by
  classical
  intro B
  have hbi := mkSepData_isBidirected Γ U delta
  ext v
  have hmem : v ∈ B ↔ v ∉ S ∧ ∃ e, (mkSepData Γ U delta).toDigraph.tail e ∈ S ∧
      (mkSepData Γ U delta).toDigraph.head e = v := by
    change v ∈ (Sᶜ : Finset (Fin n)).filter (fun w : Fin n =>
      ∃ e, (mkSepData Γ U delta).toDigraph.tail e ∈ S ∧ (mkSepData Γ U delta).toDigraph.head e = w) ↔ _
    simp
  simp only [boundary', Set.mem_setOf_eq, Finset.mem_coe, hmem]
  constructor
  · rintro ⟨hv, u, hu, huv⟩
    obtain ⟨e, ht, hh⟩ := hbi.exists_arc u v huv
    exact ⟨hv, e, ht ▸ hu, hh⟩
  · rintro ⟨hv, e, ht, hh⟩
    exact ⟨hv, (mkSepData Γ U delta).toDigraph.tail e, ht, hh ▸ hbi.adj_of_arc e⟩

private theorem boundary'_compl_eq_outBoundary {n U delta : ℕ} (Γ : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    let B : Finset (Fin n) := (mkSepData Γ U delta).toDigraph.outBoundary Sᶜ
    boundary' Γ (S : Set (Fin n))ᶜ = (B : Set (Fin n)) := by
  intro B
  convert boundary'_eq_outBoundary (U := U) (delta := delta) Γ Sᶜ using 1
  · simp [Finset.coe_compl]
  · rfl

/-! ## 3. Unconditional `O(log h + log log n)` separating decomposition export -/

theorem inducedMinorFree_separatingDecomp :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n h : ℕ} (H : SimpleGraph (Fin h)) (Γ : SimpleGraph (Fin n)),
        IsInducedMinorFree H Γ →
        ∀ (ℓ : Fin n → ℝ), (∀ v, 0 ≤ ℓ v) →
        ∀ {Δ : ℝ}, 0 < Δ →
          HasWeakDiamSeparatingDecomp Γ ℓ Δ
            (C * (Real.log (max (h : ℝ) 2) +
              Real.log (Real.log (max (n : ℝ) 2) + 2) + 1)) := by
  refine ⟨250000, by norm_num, fun {_ _} H Γ hfree ℓ hℓ {_} hΔ => ?_⟩
  exact (hasWeakDiamSeparatingDecomp_iff Γ ℓ _ _).mpr
    (Math.inducedMinorFree_separatingDecomp_logLog ((isInducedMinorFree_iff H Γ).mp hfree) hℓ hΔ)

/-! ## 4. Universal separator constants and 14-clause proof from `MasterCutAccepts` -/

private noncomputable def rawSepConst : ℝ :=
  max (max (max ((1 : ℝ) * 10 ^ 20) masterMixConst) masterMixDeltaConst)
    (2 * Word.cutExpansionConst * Real.sqrt (48 * Math.minorFreeUncondLamConst) +
     7 * Word.cutExpansionConst * Real.sqrt (4032 * Real.pi) +
     2560 * Word.cutExpansionConst + 4200000 * 28)

/-- Leading constant in `UniversalSeparator` (factor 2 absorbs `√(4 m + n) ≤ 2 √(m + n)`). -/
private noncomputable def universalSepConst : ℝ := 2 * rawSepConst

/-- Universal balance fraction `c = 3 / 838860800 > 0`. -/
private noncomputable def universalBalConst : ℝ := 3 / 838860800

private theorem rawSepConst_le : rawSepConst ≤ universalSepConst := by
  have hpos : 0 < rawSepConst :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 : ℝ) * 10 ^ 20)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  unfold universalSepConst; linarith

private theorem universalSepConst_pos : 0 < universalSepConst := by
  have hpos : 0 < rawSepConst :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 : ℝ) * 10 ^ 20)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  unfold universalSepConst; linarith

private theorem universalBalConst_pos : 0 < universalBalConst := by
  unfold universalBalConst; norm_num

private theorem le_raw_10e20 : (1 : ℝ) * 10 ^ 20 ≤ rawSepConst :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

private theorem le_raw_mix : masterMixConst ≤ rawSepConst :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

private theorem le_raw_mixDelta : masterMixDeltaConst ≤ rawSepConst :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private theorem le_raw_minor :
    2 * Word.cutExpansionConst * Real.sqrt (48 * Math.minorFreeUncondLamConst) ≤ rawSepConst := by
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 0 ≤ 7 * Word.cutExpansionConst * Real.sqrt (4032 * Real.pi) := by
    have : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    positivity
  have h2 : (0 : ℝ) ≤ 2560 * Word.cutExpansionConst + 4200000 * 28 := by
    norm_num [Word.cutExpansionConst]
  linarith

private theorem le_raw_genus :
    7 * Word.cutExpansionConst * Real.sqrt (4032 * Real.pi) ≤ rawSepConst := by
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 0 ≤ 2 * Word.cutExpansionConst * Real.sqrt (48 * Math.minorFreeUncondLamConst) := by
    have : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    positivity
  have h2 : (0 : ℝ) ≤ 2560 * Word.cutExpansionConst + 4200000 * 28 := by
    norm_num [Word.cutExpansionConst]
  linarith

private theorem le_raw_2560 : 2560 * Word.cutExpansionConst ≤ rawSepConst := by
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 0 ≤ 2 * Word.cutExpansionConst * Real.sqrt (48 * Math.minorFreeUncondLamConst) := by
    have : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    positivity
  have h2 : 0 ≤ 7 * Word.cutExpansionConst * Real.sqrt (4032 * Real.pi) := by
    have : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
    positivity
  linarith

private theorem le_raw_ce : Word.cutExpansionConst ≤ rawSepConst :=
  le_trans (by norm_num [Word.cutExpansionConst]) le_raw_2560

private theorem degOut_eq_deg {u : UnifiedVertexCutData} {Γ : SimpleGraph (Fin u.n)}
    (hbi : Math.IsBidirectedOf u.toDigraph Γ) (v : Fin u.n) :
    u.degOut v = Math.deg Γ v := by
  classical
  unfold UnifiedVertexCutData.degOut Math.deg
  refine Finset.card_bij (fun e _ => u.head e) ?_ ?_ ?_
  · intro e he; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hadj := hbi.adj_of_arc e; change Γ.Adj (u.tail e) (u.head e) at hadj
    rwa [(Finset.mem_filter.mp he).2] at hadj
  · intro e₁ he₁ e₂ he₂ hh
    exact hbi.injective e₁ e₂ ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) hh
  · intro w hw
    obtain ⟨e, ht, hh⟩ := hbi.exists_arc v w (Finset.mem_filter.mp hw).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hh⟩

private theorem toUniform_kappa (x : UnifiedVertexCutInput) :
    x.toUniformCutInput.1.kappaNum ≠ 0 ∧ x.toUniformCutInput.1.κ = 5 / 3 := by
  refine ⟨by change (5 : ℕ) ≠ 0; decide, ?_⟩
  unfold Word.DirectedCutData.κ UnifiedVertexCutInput.toUniformCutInput
    UnifiedVertexCutData.toUniformCutData
  norm_num

private theorem toUniform_delta_eq (x : UnifiedVertexCutInput) :
    x.toUniformCutInput.1.δ = x.1.δEff := by
  unfold Word.DirectedCutData.δ UnifiedVertexCutData.δEff UnifiedVertexCutInput.toUniformCutInput
    UnifiedVertexCutData.toUniformCutData
  have hn : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by have := x.2.n_ge_two; omega : x.1.n ≠ 0)
  dsimp only; push_cast; field_simp [hn]

private theorem deltaEff_nonneg (x : UnifiedVertexCutInput) : 0 ≤ x.1.δEff := by
  unfold UnifiedVertexCutData.δEff; positivity

private theorem deltaEff_le_one (x : UnifiedVertexCutInput) : x.1.δEff ≤ 1 := by
  unfold UnifiedVertexCutData.δEff UnifiedVertexCutData.K
  have hK : 1 ≤ max 3 x.1.U := by omega
  rw [div_le_one (by exact_mod_cast hK)]
  exact_mod_cast le_trans x.2.delta_le (le_max_right 3 x.1.U)

private theorem deltaEff_le_delta (x : UnifiedVertexCutInput) :
    x.1.δEff ≤ (x.1.delta : ℝ) / x.1.U := by
  unfold UnifiedVertexCutData.δEff UnifiedVertexCutData.K
  have hU : (0 : ℝ) < x.1.U := by exact_mod_cast x.2.U_pos
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hU (by exact_mod_cast le_max_right 3 x.1.U)

private theorem card_subdiv1Pair_mul_two (h : ℕ) :
    2 * Fintype.card (Math.Subdiv1Pair h) ≤ h * (h - 1) := by
  classical
  let S₁ : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.1 < p.2
  let S₂ : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.2 < p.1
  let offDiag : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : S₁ ∪ S₂ ⊆ offDiag := by
    intro p hp; rw [Finset.mem_union] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hp with h1 | h2
    · exact ne_of_lt (Finset.mem_filter.mp h1).2
    · exact ne_of_gt (Finset.mem_filter.mp h2).2
  have hswap : S₁.card = S₂.card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
  have hoff : offDiag.card + h = h * h := by
    let diag : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.1 = p.2
    have hd : Disjoint offDiag diag := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hu : offDiag ∪ diag = Finset.univ := by ext p; simp [offDiag, diag, ne_eq, em']
    have hdiag : diag.card = h := by
      have : diag.card = (Finset.univ : Finset (Fin h)).card :=
        Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p hp q hq heq => Prod.ext heq ((Finset.mem_filter.mp hp).2.symm.trans
            (heq.trans (Finset.mem_filter.mp hq).2)))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      simpa using this
    have htot := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
    exact htot.symm
  have hS1 : Fintype.card (Math.Subdiv1Pair h) = S₁.card := by simp [Math.Subdiv1Pair, S₁, Fintype.card_subtype]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hswap, ← hS1] at hle
  have hmul : h * h = h * (h - 1) + h := by
    cases h with | zero => simp | succ k => simp [Nat.mul_succ, Nat.add_comm]
  omega

private theorem subdiv1Card_le_sq {h : ℕ} (hh : 2 ≤ h) : Math.subdiv1Card h ≤ h ^ 2 := by
  have hcard : Math.subdiv1Card h = h + Fintype.card (Math.Subdiv1Pair h) := by
    unfold Math.subdiv1Card Math.Subdiv1Vert; rw [Fintype.card_sum, Fintype.card_fin]
  have hp := card_subdiv1Pair_mul_two h
  have hsq : h ^ 2 = h * h := by ring
  have hhm : h * (h - 1) + h = h * h := by
    cases h with | zero => omega | succ k => simp [Nat.mul_succ, Nat.add_comm]
  omega

private theorem subdiv1Clique_edges_le_sq (h : ℕ) [DecidableRel (Math.subdiv1Clique h).Adj] :
    (Math.subdiv1Clique h).edgeFinset.card ≤ h ^ 2 := by
  classical
  have hcard_eq : (Math.subdiv1Clique h).edgeFinset.card =
      (Math.subdiv1CliqueRaw h).edgeFinset.card := by
    refine Finset.card_bij (fun e _ => e.map (Math.subdiv1Equiv h).symm) ?_ ?_ ?_
    · intro e he; rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ u v => simpa [Math.subdiv1Clique] using he
    · intro e₁ _ e₂ _ hmap
      simpa [Sym2.map_map, Function.comp_def] using congrArg (Sym2.map (Math.subdiv1Equiv h)) hmap
    · intro e he
      refine ⟨e.map (Math.subdiv1Equiv h), ?_, by simp [Sym2.map_map]⟩
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with | _ u v => simpa [Math.subdiv1Clique] using he
  rw [hcard_eq]
  let img : Finset (Sym2 (Math.Subdiv1Vert h)) :=
    (Finset.univ.image fun p : Math.Subdiv1Pair h => s(Sum.inl p.1.1, Sum.inr p)) ∪
    (Finset.univ.image fun p : Math.Subdiv1Pair h => s(Sum.inl p.1.2, Sum.inr p))
  have hsub : (Math.subdiv1CliqueRaw h).edgeFinset ⊆ img := by
    intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | inl a =>
        cases v with
        | inl _ => exact False.elim he
        | inr p =>
          rcases he with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      | inr p =>
        cases v with
        | inl a =>
          rcases he with rfl | rfl
          · rw [Sym2.eq_swap]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
          · rw [Sym2.eq_swap]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
        | inr _ => exact False.elim he
  have h1 := Finset.card_le_card hsub
  have h2 : img.card ≤ 2 * Fintype.card (Math.Subdiv1Pair h) := by
    have hu := Finset.card_union_le
      (Finset.univ.image fun p : Math.Subdiv1Pair h => s(Sum.inl p.1.1, Sum.inr p))
      (Finset.univ.image fun p : Math.Subdiv1Pair h => s(Sum.inl p.1.2, Sum.inr p))
    have ha := Finset.card_image_le (s := (Finset.univ : Finset (Math.Subdiv1Pair h)))
      (f := fun p : Math.Subdiv1Pair h => s(Sum.inl p.1.1, Sum.inr p))
    have hb := Finset.card_image_le (s := (Finset.univ : Finset (Math.Subdiv1Pair h)))
      (f := fun p : Math.Subdiv1Pair h => s(Sum.inl p.1.2, Sum.inr p))
    simp only [Finset.card_univ] at ha hb; dsimp only [img]; omega
  have hp := card_subdiv1Pair_mul_two h
  have hsq : h * (h - 1) ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left h (Nat.sub_le h 1)
  omega

private theorem log_max_n_add_two_le_clog_sq {n : ℕ} (hn4 : 4 ≤ n) :
    Real.log (max (n : ℝ) 2) + 2 ≤ (max 4 ((Nat.clog 2 n) ^ 2) : ℝ) := by
  rw [max_eq_left (by exact_mod_cast (by omega : 2 ≤ n))]
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide) n
  have hlog_le : Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
    rw [Real.log_pow] at h1
    nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]
  have hnat : Nat.clog 2 n + 2 ≤ max 4 ((Nat.clog 2 n) ^ 2) := by
    set c := Nat.clog 2 n
    by_cases hc : c ≤ 2
    · omega
    · have : c + 2 ≤ c ^ 2 := by rw [sq]; nlinarith
      exact le_trans this (le_max_right _ _)
  have hnatR : (Nat.clog 2 n : ℝ) + 2 ≤ (max 4 ((Nat.clog 2 n) ^ 2) : ℝ) := by exact_mod_cast hnat
  linarith

private theorem sqrt_two_m_add_n_le {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    Real.sqrt (2 * ((adjPairs Γ).length : ℝ) + (n : ℝ)) ≤
      2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
  have hm : ((adjPairs Γ).length : ℝ) = 2 * (Γ.edgeSet.ncard : ℝ) := by
    exact_mod_cast adjPairs_length_eq_two_mul_edgeCard Γ
  rw [hm]
  calc Real.sqrt (2 * (2 * (Γ.edgeSet.ncard : ℝ)) + (n : ℝ))
      ≤ Real.sqrt (4 * ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = 2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

set_option maxHeartbeats 1600000 in
/-- Core mathematical transfer: any output `y` accepted by `MasterCutAccepts (sepInputOf x) y`
decodes via `postCutOut` to a set `S : Set (Fin n)` satisfying all 14 clauses of
`UniversalSeparator' universalSepConst universalBalConst`. -/
private theorem masterAccepts_to_universal
    (x : PubInput) (y : BlockConvexFlow.Word.Output)
    (hval : isValidSep x = true)
    (hflag : y.1 = 1) (hacc : MasterCutAccepts (sepInputOf x) y) :
    (UniversalSeparator' universalSepConst universalBalConst).valid x
      (postCutOut (sepMetaOf x, y)) := by
  classical
  rcases x with ⟨n, Γ⟩
  intro hn2
  have hxi : (sepInputOf ⟨n, Γ⟩).1 = mkSepData Γ n 1 := by
    simp only [sepInputOf, sepDataOf, hval, ↓reduceIte]
  have hmk_valid : (mkSepData Γ n 1).Valid := hxi ▸ (sepInputOf ⟨n, Γ⟩).2
  let xi : UnifiedVertexCutInput := ⟨mkSepData Γ n 1, hmk_valid⟩
  have hxi_eq : sepInputOf ⟨n, Γ⟩ = xi := Subtype.ext hxi
  rw [hxi_eq] at hacc
  have hxn : xi.1.n = n := rfl
  have hxm : xi.1.m = (adjPairs Γ).length := rfl
  have hxU : xi.1.U = n := rfl
  have hxdel : xi.1.delta = 1 := rfl
  have hbi : Math.IsBidirectedOf xi.1.toDigraph Γ := mkSepData_isBidirected Γ n 1
  have hlen : y.2.2.1.length = n := hacc.1
  have hmeta : sepMetaOf ⟨n, Γ⟩ = [1, n] := by unfold sepMetaOf; rw [if_pos hval]
  let Sfin : Finset (Fin n) := Output.cutSet (n := n) y
  let S : Set (Fin n) := (Sfin : Set (Fin n))
  have hpost : postCutOut (sepMetaOf ⟨n, Γ⟩, y) = ⟨n, S⟩ := by
    rcases y with ⟨flag, D, flows, prices⟩
    dsimp only at hflag hlen Sfin S
    rw [hmeta, hflag]
    simp only [postCutOut, hlen, ↓reduceIte]
    congr 1
    ext v
    simp [S, Sfin, Output.cutSet]
  have hS_ncard : S.ncard = Sfin.card := Set.ncard_coe_finset Sfin
  have hSc_ncard : Sᶜ.ncard = Sfinᶜ.card := by
    rw [show Sᶜ = ((Sfinᶜ : Finset (Fin n)) : Set (Fin n)) by simp [S, Finset.coe_compl]]
    exact Set.ncard_coe_finset Sfinᶜ
  have hGeq : xi.1.toDigraph = (mkSepData Γ n 1).toDigraph := rfl
  have hbnd_eq : (boundary' Γ S).ncard = (xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)).card := by
    let B : Finset (Fin n) := (mkSepData Γ n 1).toDigraph.outBoundary Sfin
    have h1 : boundary' Γ S = (B : Set (Fin n)) := boundary'_eq_outBoundary (U := n) (delta := 1) Γ Sfin
    rw [h1, Set.ncard_coe_finset]; rfl
  have hbndc_eq : (boundary' Γ Sᶜ).ncard = (xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)ᶜ).card := by
    let Bc : Finset (Fin n) := (mkSepData Γ n 1).toDigraph.outBoundary Sfinᶜ
    have h1 : boundary' Γ Sᶜ = (Bc : Set (Fin n)) := boundary'_compl_eq_outBoundary (U := n) (delta := 1) Γ Sfin
    rw [h1, Set.ncard_coe_finset]; rfl
  have hxnR : (xi.1.n : ℝ) = (n : ℝ) := by rw [hxn]
  have hxnR' : (xi.toUniformCutInput.1.n : ℝ) = (n : ℝ) := by rw [← hxn]; rfl
  have hce_nn : (0 : ℝ) ≤ Word.cutExpansionConst := by norm_num [Word.cutExpansionConst]
  have hraw_nn : (0 : ℝ) ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
  have hbal_raw : 3 * n ≤ 838860800 * min Sfin.card Sfinᶜ.card := hacc.2.1
  have hbal : universalBalConst * (n : ℝ) ≤ min (S.ncard : ℝ) (Sᶜ.ncard : ℝ) := by
    rw [hS_ncard, hSc_ncard]
    unfold universalBalConst
    have h : (3 : ℝ) * (n : ℝ) ≤ 838860800 * min (Sfin.card : ℝ) (Sfinᶜ.card : ℝ) := by
      rw [← Nat.cast_min]; exact_mod_cast hbal_raw
    linarith
  have hδ_nn : 0 ≤ (1 : ℝ) / n := by positivity
  have hδeff_le : xi.1.δEff ≤ (1 : ℝ) / n := by simpa [hxdel, hxU] using deltaEff_le_delta xi
  -- Helper: boundary upper bound implies `HasComponentSeparator'`
  have to_sep : ∀ {B : ℝ},
      min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤ B →
      HasComponentSeparator' Γ (unifMeasure' n) B (1 - universalBalConst) := by
    intro B hcut
    rw [hbnd_eq, hbndc_eq] at hcut
    let πu : Math.ProbMeasure n := BlockFlow.Word.DirectedSpectral.unifProbMeasure n (by omega)
    have hsep_m : Math.HasComponentSeparator Γ πu B (1 - universalBalConst) := by
      unfold universalBalConst
      have hcut' : min (((mkSepData Γ n 1).toDigraph.outBoundary Sfin).card : ℝ)
            (((mkSepData Γ n 1).toDigraph.outBoundary Sfinᶜ).card : ℝ) ≤ B := hcut
      rcases le_total (((mkSepData Γ n 1).toDigraph.outBoundary Sfin).card : ℝ)
          (((mkSepData Γ n 1).toDigraph.outBoundary Sfinᶜ).card : ℝ) with hle | hle
      · exact outBoundary_to_componentSep hn2 (by decide : 1 ≤ 838860800)
          (mkSepData_isBidirected Γ n 1) Sfin hbal_raw (by rwa [min_eq_left hle] at hcut')
      · have hbal' : 3 * n ≤ 838860800 * min Sfinᶜ.card (Sfinᶜ)ᶜ.card := by
          simpa [compl_compl, min_comm] using hbal_raw
        exact outBoundary_to_componentSep hn2 (by decide : 1 ≤ 838860800)
          (mkSepData_isBidirected Γ n 1) Sfinᶜ hbal' (by rwa [min_eq_right hle] at hcut')
    exact (hasComponentSeparator'_iff Γ πu B (1 - universalBalConst)).mpr hsep_m
  -- Helper: branch 1 bound
  have branch1_le : ∀ {B : ℝ},
      (∀ y1 : BlockConvexFlow.Word.Output,
        UnifiedVertexCutInput.accepts BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual xi y1 →
        min ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y1)).card : ℝ)
            ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y1)ᶜ).card : ℝ) ≤ B) →
      min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤ B := by
    intro B h1
    rw [hbnd_eq, hbndc_eq]
    obtain ⟨_, _, ⟨y1, hy1, hle1⟩, _, _, _⟩ := hacc
    have hcast : min ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)).card : ℝ)
          ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)ᶜ).card : ℝ) ≤
        min ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y1)).card : ℝ)
            ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y1)ᶜ).card : ℝ) := by
      rw [← Nat.cast_min, ← Nat.cast_min]; exact_mod_cast hle1
    exact hcast.trans (h1 y1 hy1)
  have uniform_branch_le : ∀ {B : ℝ},
      (∀ y1 : BlockConvexFlow.Word.Output, Word.DirectedCutInput.accepts xi.toUniformCutInput y1 →
        min ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y1)).card : ℝ)
            ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y1)ᶜ).card : ℝ) ≤ B) →
      min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤ B :=
    fun h1 => branch1_le fun y1 hy1 => unified_accepts_of_uniform_branch xi y1 hy1 h1
  -- Helper: TA branch bound
  have ta_cut_le : ∀ {β γ_ub : ℝ}, 0 < β → 1 ≤ γ_ub →
      xi.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid xi.2) ≤ γ_ub →
      (∀ (ℓ : Fin n → ℝ), (∀ v, 0 ≤ ℓ v) → Math.HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
      min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        2100000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) +
          600000 * max β 1 * (n : ℝ) * ((1 : ℝ) / n) := by
    intro β γ_ub hβ hγ_ub hgam hsep
    rw [hbnd_eq, hbndc_eq]
    obtain ⟨_, _, _, _, ⟨y3, hy3, hle3⟩, _⟩ := hacc
    have hy3' : ∀ (Γ' : SimpleGraph (Fin xi.1.n)), Math.IsBidirectedOf xi.1.toDigraph Γ' →
        ∀ β' > 0, (∀ (ℓ : Fin xi.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
          Math.HasWeakDiamSeparatingDecomp Γ' ℓ (1 / 10) β') → _ := hy3
    obtain ⟨hl3, hbal3, hcut3, _⟩ := hy3' Γ hbi β hβ hsep
    have hcast : min ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)).card : ℝ)
          ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)ᶜ).card : ℝ) ≤
        ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y3)).card : ℝ) := by
      have h1 := (hle3 ⟨hl3, hbal3⟩).trans (Nat.min_le_left _ _)
      rw [← Nat.cast_min]; exact_mod_cast h1
    have hδ1 : xi.1.δEff ≤ 1 := deltaEff_le_one xi
    have hδ0 : 0 ≤ xi.1.δEff := deltaEff_nonneg xi
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
    have hrad : Real.sqrt ((xi.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid xi.2) + xi.1.δEff) *
          ((xi.1.m : ℝ) + (xi.1.n : ℝ))) ≤
        (3 / 2 : ℝ) * Real.sqrt γ_ub * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
      have h1 : (xi.1.toInvDegCutData.targetGamma
            (UnifiedVertexCutData.toInvDegCutData_valid xi.2) + xi.1.δEff) *
            ((xi.1.m : ℝ) + (xi.1.n : ℝ)) ≤
          (2 * γ_ub) * (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
        rw [hxn]
        exact mul_le_mul (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) xi.1.m])
          (by positivity) (by positivity)
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      calc Real.sqrt _
          ≤ Real.sqrt ((2 * γ_ub) * (2 * (xi.1.m : ℝ) + (n : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 2 * Real.sqrt γ_ub * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        _ ≤ (3 / 2 : ℝ) * Real.sqrt γ_ub * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hrad (by positivity : (0 : ℝ) ≤ 1400000 * max β 1)
    have h2 : 600000 * max β 1 * xi.1.δEff ≤ 600000 * max β 1 * (n : ℝ) * ((1 : ℝ) / n) := by
      have hle : xi.1.δEff ≤ (n : ℝ) * ((1 : ℝ) / n) :=
        hδeff_le.trans (le_mul_of_one_le_left hδ_nn hn1)
      nlinarith
    linarith
  -- Helper: induced-minor-free raw bound
  have inducedMinor_raw : ∀ {h : ℕ} (H : SimpleGraph (Fin h)), IsInducedMinorFree H Γ →
      let logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeSet.ncard : ℝ) 2))
      min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        (1 : ℝ) * 10 ^ 18 * Real.sqrt ((h : ℝ) + (H.edgeSet.ncard : ℝ) + 1) * logM ^ 2 *
          Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) +
        (2 : ℝ) * 10 ^ 12 * logM * (n : ℝ) * ((1 : ℝ) / n) := by
    intro h H hfree
    have hEcard : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset H.edgeFinset, SimpleGraph.coe_edgeFinset]
    rw [← hEcard]
    have hfree' := (isInducedMinorFree_iff H Γ).mp hfree
    set logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
    set M_edge : ℝ := (h : ℝ) + (H.edgeFinset.card : ℝ) + 1
    have hlog4 : (1 : ℝ) < Real.log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
    have hmax2 : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hlogM_gt1 : (1 : ℝ) < logM := lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by linarith))
    have hM1 : (1 : ℝ) ≤ M_edge := by
      dsimp only [M_edge]; linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) H.edgeFinset.card]
    have hsqM1 : (1 : ℝ) ≤ Real.sqrt M_edge := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hM1)
    have hsqMN : (1 : ℝ) ≤ Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith [Nat.cast_nonneg (α := ℝ) xi.1.m])
    by_cases hn4 : 4 ≤ n
    · set G_sq : ℝ := (620000 * logM * Real.sqrt M_edge) ^ 2
      have hG_ge1 : (1 : ℝ) ≤ G_sq := by
        dsimp only [G_sq]; have : (1 : ℝ) ≤ 620000 * logM * Real.sqrt M_edge := by nlinarith
        nlinarith
      have hsqG : Real.sqrt G_sq = 620000 * logM * Real.sqrt M_edge := Real.sqrt_sq (by positivity)
      have hgam : xi.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid xi.2) ≤ G_sq := by
        rw [stInvDeg_targetGamma_eq_vertexCost xi.1 xi.2]
        have h1 := Math.inducedMinorFree_gamma_balanced_le hbi hfree'
          (BlockFlow.Word.DirectedSpectral.unifProbMeasure xi.1.n (by omega))
          (stUnif_le_quarter hn4) (stInvDeg_cV_pos xi.1 xi.2) (by norm_num : (0 : ℝ) < 2)
          (stInvDeg_cV_bounds xi.1 xi.2 hbi).2.2
        have h2 : 80000 * (1536 * logM) ^ 2 * M_edge * 2 ≤ G_sq := by
          dsimp only [G_sq]; rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
          have : 0 ≤ logM ^ 2 * M_edge := by positivity
          nlinarith
        exact h1.trans h2
      by_cases hsmall : h ≤ max 4 ((Nat.clog 2 n) ^ 2) ∧ H.edgeFinset.card ≤ max 4 ((Nat.clog 2 n) ^ 2)
      · rw [hbnd_eq, hbndc_eq]
        obtain ⟨_, _, _, _, _, ⟨y4, hy4, hle4⟩⟩ := hacc
        obtain ⟨hl4, hcl1, _⟩ := hy4 Γ hbi
        obtain ⟨hbal4, hcut4, _⟩ := hcl1 H hfree' hsmall.1 hsmall.2
        have hcast : min ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)).card : ℝ)
              ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)ᶜ).card : ℝ) ≤
            ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y4)).card : ℝ) := by
          have h1 := (hle4 ⟨hl4, by omega⟩).trans (Nat.min_le_left _ _)
          rw [← Nat.cast_min]; exact_mod_cast h1
        have hδ1 : xi.1.δEff ≤ 1 := deltaEff_le_one xi
        have hδ0 : 0 ≤ xi.1.δEff := deltaEff_nonneg xi
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hLub : Real.sqrt (6 * (xi.1.toInvDegCutData.targetGamma
              (UnifiedVertexCutData.toInvDegCutData_valid xi.2) + xi.1.δEff)) *
              Real.sqrt ((xi.1.m : ℝ) + (xi.1.n : ℝ)) + xi.1.δEff ≤
            4 * (620000 * logM * Real.sqrt M_edge) * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) +
              (n : ℝ) * ((1 : ℝ) / n) := by
          have hrad1 : Real.sqrt (6 * (xi.1.toInvDegCutData.targetGamma
                (UnifiedVertexCutData.toInvDegCutData_valid xi.2) + xi.1.δEff)) ≤ 4 * Real.sqrt G_sq := by
            calc Real.sqrt _ ≤ Real.sqrt (16 * G_sq) := Real.sqrt_le_sqrt (by linarith)
              _ = 4 * Real.sqrt G_sq := by
                  rw [Real.sqrt_mul (by norm_num), show Real.sqrt (16 : ℝ) = 4 by
                    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          rw [hsqG] at hrad1
          have hrad2 : Real.sqrt ((xi.1.m : ℝ) + (xi.1.n : ℝ)) ≤
              Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
            rw [hxn]; exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) xi.1.m])
          have hmul := mul_le_mul hrad1 hrad2 (Real.sqrt_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (by linarith : (0 : ℝ) < logM))) (Real.sqrt_nonneg _)))
          have hdel : xi.1.δEff ≤ (n : ℝ) * ((1 : ℝ) / n) :=
            hδeff_le.trans (le_mul_of_one_le_left hδ_nn hn1)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hLub (by positivity : (0 : ℝ) ≤ 180000000 * logM)
        have hnn1 : 0 ≤ Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)
        have hnn2 : 0 ≤ logM * (n : ℝ) * ((1 : ℝ) / n) :=
          mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hδ_nn
        nlinarith
      · have hbig : max 4 ((Nat.clog 2 n) ^ 2) < max h H.edgeFinset.card := by
          by_contra hle; push Not at hle
          exact hsmall ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
        have hbigR : (max 4 ((Nat.clog 2 n) ^ 2) : ℝ) ≤
            4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) := by
          have h1 : (max 4 ((Nat.clog 2 n) ^ 2) : ℝ) ≤ (max h H.edgeFinset.card : ℝ) := by
            exact_mod_cast le_of_lt hbig
          have h2 : (max h H.edgeFinset.card : ℝ) ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
            max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
          linarith
        have hloglog_le : Real.log (Real.log (max (n : ℝ) 2) + 2) ≤ logM := by
          have hpos : (0 : ℝ) < Real.log (max (n : ℝ) 2) + 2 := by
            have := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right (n : ℝ) 2))
            linarith
          exact Real.log_le_log hpos ((log_max_n_add_two_le_clog_sq hn4).trans hbigR)
        have hlogh_le : Real.log (max (h : ℝ) 2) ≤ logM :=
          Real.log_le_log (by positivity) (by
            have h1 : max (h : ℝ) 2 ≤ max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2) :=
              max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith)
        set β : ℝ := 250000 * (Real.log (max (h : ℝ) 2) + Real.log (Real.log (max (n : ℝ) 2) + 2) + 1)
        have hβ_ge1 : (1 : ℝ) ≤ β := by
          dsimp only [β]
          have h1 := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right (h : ℝ) 2))
          have h2 := Real.log_nonneg (by
            have := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right (n : ℝ) 2))
            linarith : (1 : ℝ) ≤ Real.log (max (n : ℝ) 2) + 2)
          linarith
        have hβ_le : β ≤ 750000 * logM := by dsimp only [β]; linarith
        have hta := ta_cut_le (by linarith : 0 < β) hG_ge1 hgam
          (fun ℓ hℓ => Math.inducedMinorFree_separatingDecomp_logLog hfree' hℓ (by norm_num))
        rw [max_eq_left hβ_ge1, hsqG] at hta
        have hterm1 : 2100000 * β * (620000 * logM * Real.sqrt M_edge) *
            Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
            (1 : ℝ) * 10 ^ 18 * Real.sqrt M_edge * logM ^ 2 *
              Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
          have h1 : 2100000 * β * (620000 * logM * Real.sqrt M_edge) ≤
              2100000 * (750000 * logM) * (620000 * logM * Real.sqrt M_edge) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) (by positivity)
          have h2 : 2100000 * (750000 * logM) * (620000 * logM * Real.sqrt M_edge) ≤
              (1 : ℝ) * 10 ^ 18 * Real.sqrt M_edge * logM ^ 2 := by
            have hnn : 0 ≤ Real.sqrt M_edge * logM ^ 2 := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.sqrt_nonneg _)
        have hterm2 : 600000 * β * (n : ℝ) * ((1 : ℝ) / n) ≤
            (2 : ℝ) * 10 ^ 12 * logM * (n : ℝ) * ((1 : ℝ) / n) := by
          have hnn : 0 ≤ (n : ℝ) * ((1 : ℝ) / n) := mul_nonneg (Nat.cast_nonneg _) hδ_nn
          have h2 := mul_le_mul_of_nonneg_right (by linarith : 600000 * β ≤ (2 : ℝ) * 10 ^ 12 * logM) hnn
          linarith
        linarith
    · have hcard : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤ 3 := by
        rw [hbnd_eq, hbndc_eq]
        have h1 : (xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)).card ≤ n := by
          rw [← hxn]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        have h2 : ((xi.1.toDigraph.outBoundary (Output.cutSet (n := xi.1.n) y)).card : ℝ) ≤ 3 := by
          exact_mod_cast (by omega : (xi.1.toDigraph.outBoundary _).card ≤ 3)
        exact (min_le_left _ _).trans h2
      have hprod : (1 : ℝ) ≤ Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by
        have : (1 : ℝ) ≤ Real.sqrt M_edge * logM ^ 2 := by nlinarith
        nlinarith
      have hdel_nn : 0 ≤ (2 : ℝ) * 10 ^ 12 * logM * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hδ_nn
      nlinarith
  -- Helper: `2 * rawSepConst * √(m + n)` dominates `rawSepConst * √(2 * xi.m + n)`
  have hsqrt_mn : Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
      2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
    rw [hxm]; exact sqrt_two_m_add_n_le Γ
  -- Helper: targetGamma ≤ 2 * invDegSpectralExpansion'
  have hgam_of_invDeg : ∀ (hn4 : 4 ≤ n) {γ_ub : ℝ}, invDegSpectralExpansion' Γ ≤ γ_ub →
      xi.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid xi.2) ≤ 2 * γ_ub := by
    intro hn4 γ_ub hγ
    rw [invDegSpectralExpansion'_eq (U := n) (delta := 1) hn2 Γ] at hγ
    have h1 : xi.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid xi.2) ≤
        2 * Math.gammaKappa xi.1.toDigraph
          (BlockFlow.Word.DirectedSpectral.unifProbMeasure xi.1.n (by omega))
          (Math.vertexCostCapacities xi.1.toDigraph
            (fun v => ((Math.deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity)) (5 / 3) := by
      rw [stInvDeg_targetGamma_eq_vertexCost xi.1 xi.2]
      exact stGammaKappa_vertexCost_le_mul xi.1.toDigraph _
        (stInvDeg_cV_pos xi.1 xi.2) (fun _ => by positivity) (by norm_num : (0 : ℝ) < 2)
        (stInvDeg_cV_bounds xi.1 xi.2 hbi).2.1
        (stExists_balanced_five_thirds hn4 _ (fun _ => rfl))
    have hγ' : Math.gammaKappa xi.1.toDigraph
        (BlockFlow.Word.DirectedSpectral.unifProbMeasure xi.1.n (by omega))
        (Math.vertexCostCapacities xi.1.toDigraph
          (fun v => ((Math.deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity)) (5 / 3) ≤ γ_ub := hγ
    linarith
  -- Assemble all 14 clauses!
  refine ⟨S, hpost, hbal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Planar
    intro hn4 hΓ
    have hbnd0 := branch1_le fun y1 hy1 =>
      unified_accepts_planar_unconditional xi y1 hy1 hn4 hbi ((isPlanar_iff Γ).mp hΓ)
    have hsq : Real.sqrt (4032 * Real.pi * (n : ℝ)) = Real.sqrt (4032 * Real.pi) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * Real.sqrt (n : ℝ) + universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 := mul_le_mul_of_nonneg_right (le_raw_genus.trans rawSepConst_le) (Real.sqrt_nonneg (n : ℝ))
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      rw [hxnR, hsq] at hbnd0; linarith
    exact ⟨hB, to_sep hB⟩
  · -- 2. Bounded orientable genus
    intro hn4 g hgn hΓ
    have hbnd0 := branch1_le fun y1 hy1 =>
      unified_accepts_boundedGenus_unconditional xi y1 hy1 hn4 hbi hgn ((orientableGenusAtMost_iff Γ g).mp hΓ)
    have hsq : Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (n : ℝ)) =
        Real.sqrt (4032 * Real.pi) * Real.sqrt (((g : ℝ) + 1) * (n : ℝ)) := by
      rw [mul_assoc (4032 * Real.pi), Real.sqrt_mul (by positivity)]
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * Real.sqrt (((g : ℝ) + 1) * (n : ℝ)) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 := mul_le_mul_of_nonneg_right (le_raw_genus.trans rawSepConst_le)
        (Real.sqrt_nonneg (((g : ℝ) + 1) * (n : ℝ)))
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      rw [hxnR, hsq] at hbnd0; linarith
    exact ⟨hB, to_sep hB⟩
  · -- 3. `K_h`-minor-free
    intro hn4 h hh hΓ
    have hbnd0 := branch1_le fun y1 hy1 =>
      unified_accepts_minorFree_unconditional xi y1 hy1 hn4 hbi hh ((isKhMinorFree_iff Γ h).mp hΓ)
    have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ h))
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (n : ℝ)) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 := mul_le_mul_of_nonneg_right (le_raw_minor.trans rawSepConst_le)
        (by positivity : 0 ≤ (h : ℝ) * Real.log (h : ℝ) * Real.sqrt (n : ℝ))
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      rw [hxnR] at hbnd0; linarith
    exact ⟨hB, to_sep hB⟩
  · -- 4. Hereditary `λ₂* ≤ lam`
    intro lam hlam hhered
    let πu : Math.ProbMeasure n := BlockFlow.Word.DirectedSpectral.unifProbMeasure n (by omega)
    have hbnd0 : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        2 * Word.cutExpansionConst * (n : ℝ) * Real.sqrt (lam * Math.ballEntropyProfile πu Γ) +
          Word.cutExpansionConst * (n : ℝ) * xi.1.δEff :=
      uniform_branch_le fun y1 hy1 => by
        have hπ_unif := UnifiedVertexCutData.toUniformCutData_toMeasure xi.2
        have hπ_eq : xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2 =
            BlockFlow.Word.DirectedSpectral.unifProbMeasure xi.1.n (by rw [hxn]; omega) := by
          have hExt : ∀ a b : Math.ProbMeasure xi.1.n, a.weight = b.weight → a = b := by
            rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
          exact hExt _ _ (funext hπ_unif)
        have hhalf : ∀ v : Fin xi.toUniformCutInput.1.n,
            (xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2) v ≤ 1 / 2 := fun v => by
          have hv : (xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2) v = 1 / (xi.1.n : ℝ) := hπ_unif v
          rw [hv]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast xi.2.n_ge_two)
        obtain ⟨hbal1, hexp1⟩ := Word.DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
          xi.toUniformCutInput y1 hy1 hbi
          (UnifiedVertexCutData.toUniformCutData_toCapacities xi.2) hhalf
          (toUniform_kappa xi).1 (toUniform_kappa xi).2 hlam
          (fun k ι μ hμ => by
            have hle := hhered k ι μ.weight ⟨μ.pos, μ.sum_eq_one⟩ (fun i => by
              have := hμ i; rw [hπ_eq] at this; exact this)
            rwa [lambda2Star'_eq] at hle)
        have hsh : Math.shadowGraph xi.toUniformCutInput.1.toDigraph
            (Math.vertexCapacities xi.toUniformCutInput.1.toDigraph
              (xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2)) = Γ :=
          Math.shadowGraph_vertexCapacities_bidirected hbi _
        rw [hsh] at hexp1
        have hbal_pos : 0 < min
            ((xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2).measure
              (Output.cutSet (n := xi.1.n) y1))
            ((xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2).measure
              (Output.cutSet (n := xi.1.n) y1)ᶜ) :=
          lt_of_lt_of_le (by norm_num [Word.cutBalanceConst]) hbal1
        have hcard := Math.min_outBoundary_card_le_of_directedVertexExpansion hπ_unif
          (Output.cutSet (n := xi.1.n) y1) hexp1 hbal_pos
        rw [toUniform_delta_eq xi, hπ_eq] at hcard
        refine hcard.trans_eq ?_
        change (xi.1.n : ℝ) * (2 * Word.cutExpansionConst * Real.sqrt (lam * Math.ballEntropyProfile πu Γ) +
            Word.cutExpansionConst * xi.1.δEff) = _
        rw [hxnR]; ring
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * (n : ℝ) * Real.sqrt (lam * ballEntropyProfile' (unifMeasure' n) Γ) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have hbe : ballEntropyProfile' (unifMeasure' n) Γ = Math.ballEntropyProfile πu Γ :=
        ballEntropyProfile'_eq πu Γ
      rw [hbe]
      have h2c : 2 * Word.cutExpansionConst ≤ universalSepConst :=
        (le_trans (by norm_num [Word.cutExpansionConst]) le_raw_2560).trans rawSepConst_le
      have h1 := mul_le_mul_of_nonneg_right h2c
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.sqrt_nonneg (lam * Math.ballEntropyProfile πu Γ)))
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 5. Sparse hereditary-`s`-separable
    intro d s hd hs hedge hsep
    have hbnd0 : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        14 * Word.cutExpansionConst * Real.sqrt (s * (1 + Real.log (1 + 2 * d)) * (n : ℝ)) +
          Word.cutExpansionConst * (n : ℝ) * xi.1.δEff :=
      uniform_branch_le fun y1 hy1 => by
        have hπ_unif := UnifiedVertexCutData.toUniformCutData_toMeasure xi.2
        obtain ⟨hbal1, hexp1⟩ := Math.accepts_hereditarySeparator_sparse xi.toUniformCutInput y1 hy1
          hbi hπ_unif (UnifiedVertexCutData.toUniformCutData_toCapacities xi.2)
          (toUniform_kappa xi).1 (toUniform_kappa xi).2 hd hs hedge
          (fun k ι μ =>
            (hasComponentSeparator'_iff (Γ.comap ι) μ s (2 / 3)).mp
              (hsep k ι μ.weight ⟨μ.pos, μ.sum_eq_one⟩))
        have hbal_pos : 0 < min
            ((xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2).measure
              (Output.cutSet (n := xi.1.n) y1))
            ((xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2).measure
              (Output.cutSet (n := xi.1.n) y1)ᶜ) :=
          lt_of_lt_of_le (by norm_num [Word.cutBalanceConst]) hbal1
        have hcard := Math.min_outBoundary_card_le_of_directedVertexExpansion hπ_unif
          (Output.cutSet (n := xi.1.n) y1) hexp1 hbal_pos
        rw [toUniform_delta_eq xi, hxnR'] at hcard
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_nn : 0 ≤ 1 + Real.log (1 + 2 * d) := by
          linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 2 * d)]
        have hrew : (n : ℝ) * Real.sqrt (s * (1 + Real.log (1 + 2 * d)) / (n : ℝ)) =
            Real.sqrt (s * (1 + Real.log (1 + 2 * d)) * (n : ℝ)) := by
          rw [Real.sqrt_div (mul_nonneg hs hlog_nn), Real.sqrt_mul (mul_nonneg hs hlog_nn)]
          have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
          field_simp [hsn_ne]; rw [sq, hsq]; ring
        exact hcard.trans_eq (by rw [hxnR]; linear_combination 14 * Word.cutExpansionConst * hrew)
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * Real.sqrt (s * (1 + Real.log (1 + 2 * d)) * (n : ℝ)) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have h14 : 14 * Word.cutExpansionConst ≤ universalSepConst :=
        (le_trans (by norm_num [Word.cutExpansionConst]) le_raw_2560).trans rawSepConst_le
      have h1 := mul_le_mul_of_nonneg_right h14
        (Real.sqrt_nonneg (s * (1 + Real.log (1 + 2 * d)) * (n : ℝ)))
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      linarith
    exact ⟨hB, to_sep hB⟩
  · -- 6. Unified `∀ d ≥ 2` mixed ball–sphere
    intro hn4 d hd2 hmix
    have hbnd0 := master_accepts_allDim_mixedBallSphere xi y hacc hn4 hd2
      hbi (degOut_eq_deg hbi) ((isMixedBallSphereGraph_iff Γ).mp hmix)
    set D : ℝ := ∑ v : Fin n, ((deg' Γ v : ℝ) + 1)
    have hbnd1 : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        masterMixConst * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) +
          masterMixDeltaConst * (n : ℝ) * xi.1.δEff := by
      rw [hbnd_eq, hbndc_eq]; exact hbnd0
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun v _ => by positivity
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
            Real.sqrt (Real.log (8 * D / (n : ℝ))) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have hfac_nn : 0 ≤ D ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (2 : ℝ) / d) *
          Real.sqrt (Real.log (8 * D / (n : ℝ))) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.sqrt_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right (le_raw_mix.trans rawSepConst_le) hfac_nn
      have h2 := mul_le_mul_of_nonneg_right (le_raw_mixDelta.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : masterMixDeltaConst * (n : ℝ) * xi.1.δEff ≤
          masterMixDeltaConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg (by unfold masterMixDeltaConst; positivity) (Nat.cast_nonneg _))
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 7. 2D mixed disk–circle
    intro hmix
    have hbnd0 := master_accepts_2D_mixedDiskCircle xi y hacc
      hbi ((isMixedBallSphereGraph_iff Γ).mp hmix)
    have hbnd1 : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) + (n : ℝ) * xi.1.δEff := by
      rw [hbnd_eq, hbndc_eq]; exact hbnd0
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 : (2 : ℝ) * 10 ^ 17 * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
          universalSepConst * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        have hc : (2 : ℝ) * 10 ^ 17 ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
        calc _ ≤ rawSepConst * (2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) :=
              mul_le_mul hc hsqrt_mn (Real.sqrt_nonneg _) (by positivity)
          _ = universalSepConst * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
              unfold universalSepConst; ring
      have h2 := mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) ≤ (1 : ℝ) * 10 ^ 20).trans
        (le_raw_10e20.trans rawSepConst_le)) (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : (n : ℝ) * xi.1.δEff ≤ (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (Nat.cast_nonneg _)
      linarith
    exact ⟨hB, to_sep hB⟩
  · -- 8. `k`-NN graphs
    intro d k hd2 hknn
    have hbnd0 := uniform_branch_le fun y1 hy1 => by
      have h := (Math.accepts_knnGraph_separator xi.toUniformCutInput y1 hy1 hd2
        hbi ((isKNNGraph_iff Γ).mp hknn)
        (UnifiedVertexCutData.toUniformCutData_toMeasure xi.2)
        (UnifiedVertexCutData.toUniformCutData_toCapacities xi.2)
        (toUniform_kappa xi).1 (toUniform_kappa xi).2).2.2
      rw [toUniform_delta_eq xi] at h; exact h
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
            ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have hfac_nn : 0 ≤ Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (n : ℝ) ^ (1 - (1 : ℝ) / d) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have h1 := mul_le_mul_of_nonneg_right (le_raw_2560.trans rawSepConst_le) hfac_nn
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      rw [hxnR'] at hbnd0; nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 9. `p`-ply ball graphs
    intro d p hd2 hply
    have hbnd0 : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        2048 * Word.cutExpansionConst *
            Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
            ((p : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) +
          Word.cutExpansionConst * (n : ℝ) * xi.1.δEff :=
      uniform_branch_le fun y1 hy1 => by
        obtain ⟨hbal1, hexp1⟩ := Math.accepts_plyBallGraph_separator xi.toUniformCutInput y1 hy1
          hd2 hbi ((isPlyBallGraph_iff Γ).mp hply)
          (UnifiedVertexCutData.toUniformCutData_toMeasure xi.2)
          (UnifiedVertexCutData.toUniformCutData_toCapacities xi.2)
          (toUniform_kappa xi).1 (toUniform_kappa xi).2
        have hbal_pos : 0 < min
            ((xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2).measure
              (Output.cutSet (n := xi.1.n) y1))
            ((xi.toUniformCutInput.1.toMeasure xi.toUniformCutInput.2).measure
              (Output.cutSet (n := xi.1.n) y1)ᶜ) :=
          lt_of_lt_of_le (by norm_num [Word.cutBalanceConst]) hbal1
        have h := Math.min_outBoundary_card_le_of_directedVertexExpansion
          (UnifiedVertexCutData.toUniformCutData_toMeasure xi.2)
          (Output.cutSet (n := xi.1.n) y1) hexp1 hbal_pos
        rw [toUniform_delta_eq xi, hxnR'] at h
        exact h.trans_eq (by rw [hxnR]; ring)
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst *
            Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
            ((p : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) +
          universalSepConst * (n : ℝ) * ((1 : ℝ) / n) := by
      have h2048 : 2048 * Word.cutExpansionConst ≤ universalSepConst :=
        (le_trans (by norm_num [Word.cutExpansionConst]) le_raw_2560).trans rawSepConst_le
      have hfac_nn : 0 ≤ Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
          ((p : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / d) * (n : ℝ) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)) (Nat.cast_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right h2048 hfac_nn
      have h2 := mul_le_mul_of_nonneg_right (le_raw_ce.trans rawSepConst_le)
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h3 : Word.cutExpansionConst * (n : ℝ) * xi.1.δEff ≤
          Word.cutExpansionConst * (n : ℝ) * ((1 : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hδeff_le (mul_nonneg hce_nn (Nat.cast_nonneg (α := ℝ) n))
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 10. Arbitrary `H`-induced-minor-free
    intro h H hfree
    have hB0 := inducedMinor_raw H hfree
    set logM : ℝ := Real.log (4 * max (h : ℝ) (max (H.edgeSet.ncard : ℝ) 2))
    set M_edge : ℝ := (h : ℝ) + (H.edgeSet.ncard : ℝ) + 1
    have hlogM_nn : 0 ≤ logM := Real.log_nonneg (by
      have : (2 : ℝ) ≤ max (h : ℝ) (max (H.edgeSet.ncard : ℝ) 2) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith)
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * Real.sqrt M_edge * logM ^ 2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) +
          universalSepConst * logM * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 : (1 : ℝ) * 10 ^ 18 * Real.sqrt M_edge * logM ^ 2 * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
          universalSepConst * Real.sqrt M_edge * logM ^ 2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        have hc : (1 : ℝ) * 10 ^ 18 ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
        have hfac : 0 ≤ Real.sqrt M_edge * logM ^ 2 := by positivity
        have ha : (1 : ℝ) * 10 ^ 18 * Real.sqrt M_edge * logM ^ 2 ≤ rawSepConst * (Real.sqrt M_edge * logM ^ 2) := by
          have := mul_le_mul_of_nonneg_right hc hfac; linarith
        calc _ ≤ (rawSepConst * (Real.sqrt M_edge * logM ^ 2)) * (2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) :=
              mul_le_mul ha hsqrt_mn (Real.sqrt_nonneg _) (by positivity)
          _ = universalSepConst * Real.sqrt M_edge * logM ^ 2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
              unfold universalSepConst; ring
      have h2 := mul_le_mul_of_nonneg_right
        ((by norm_num : (2 : ℝ) * 10 ^ 12 ≤ (1 : ℝ) * 10 ^ 20).trans (le_raw_10e20.trans rawSepConst_le))
        (mul_nonneg (mul_nonneg hlogM_nn (Nat.cast_nonneg (α := ℝ) n)) hδ_nn)
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 11. Unconditional `K_h`-minor-free region-intersection
    intro N h hh H_host hfree hreg
    have hsub_free : IsInducedMinorFree (Math.subdiv1Clique h) Γ :=
      (isInducedMinorFree_iff _ _).mpr
        (regionIntersection_isKSubdivInducedMinorFree ((isKhMinorFree_iff _ _).mp hfree)
          ((isRegionIntersectionGraph_iff _ _).mp hreg))
    have hraw := inducedMinor_raw (Math.subdiv1Clique h) hsub_free
    have hEcard : (Math.subdiv1Clique h).edgeSet.ncard = (Math.subdiv1Clique h).edgeFinset.card := by
      rw [← Set.ncard_coe_finset (Math.subdiv1Clique h).edgeFinset, SimpleGraph.coe_edgeFinset]
    rw [hEcard] at hraw
    have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hvR : (Math.subdiv1Card h : ℝ) ≤ (h : ℝ) ^ 2 := by exact_mod_cast subdiv1Card_le_sq hh
    have heR : ((Math.subdiv1Clique h).edgeFinset.card : ℝ) ≤ (h : ℝ) ^ 2 := by
      exact_mod_cast subdiv1Clique_edges_le_sq h
    set cV : ℝ := (Math.subdiv1Card h : ℝ)
    set cE : ℝ := ((Math.subdiv1Clique h).edgeFinset.card : ℝ)
    have hsq : Real.sqrt (cV + cE + 1) ≤ 2 * (h : ℝ) := by
      calc Real.sqrt (cV + cE + 1) ≤ Real.sqrt ((2 * (h : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * (h : ℝ) := Real.sqrt_sq (by linarith)
    have hlog : Real.log (4 * max cV (max cE 2)) ≤ 2 * Real.log (4 * (h : ℝ)) := by
      have hmax : max cV (max cE 2) ≤ (h : ℝ) ^ 2 := max_le hvR (max_le heR (by nlinarith))
      have h4 : 4 * max cV (max cE 2) ≤ (4 * (h : ℝ)) ^ 2 := by nlinarith
      calc Real.log (4 * max cV (max cE 2)) ≤ Real.log ((4 * (h : ℝ)) ^ 2) :=
            Real.log_le_log (by have : (2 : ℝ) ≤ max cV (max cE 2) := le_trans (le_max_right _ _) (le_max_right _ _); linarith) h4
        _ = 2 * Real.log (4 * (h : ℝ)) := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (4 * max cV (max cE 2)) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ max cV (max cE 2) := le_trans (le_max_right _ _) (le_max_right _ _); linarith)
    have hlog_sq : (Real.log (4 * max cV (max cE 2))) ^ 2 ≤ 4 * (Real.log (4 * (h : ℝ))) ^ 2 := by
      calc _ ≤ (2 * Real.log (4 * (h : ℝ))) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
        _ = 4 * (Real.log (4 * (h : ℝ))) ^ 2 := by ring
    have hlog4h_nn : 0 ≤ Real.log (4 * (h : ℝ)) := Real.log_nonneg (by linarith)
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * (h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2 *
          Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) +
        universalSepConst * Real.log (4 * (h : ℝ)) * (n : ℝ) * ((1 : ℝ) / n) := by
      have hprod : Real.sqrt (cV + cE + 1) * (Real.log (4 * max cV (max cE 2))) ^ 2 ≤
          8 * (h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2 := by
        calc _ ≤ (2 * (h : ℝ)) * (4 * (Real.log (4 * (h : ℝ))) ^ 2) :=
              mul_le_mul hsq hlog_sq (sq_nonneg _) (by positivity)
          _ = 8 * (h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2 := by ring
      have hmul1 : (1 : ℝ) * 10 ^ 18 * Real.sqrt (cV + cE + 1) * (Real.log (4 * max cV (max cE 2))) ^ 2 *
            Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
          universalSepConst * (h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2 *
            Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        have ha : (1 : ℝ) * 10 ^ 18 * (Real.sqrt (cV + cE + 1) * (Real.log (4 * max cV (max cE 2))) ^ 2) ≤
            rawSepConst * ((h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2) := by
          have hc : (8 : ℝ) * 10 ^ 18 ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
          have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (1 : ℝ) * 10 ^ 18)
          have h2 := mul_le_mul_of_nonneg_right hc
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg (Real.log (4 * (h : ℝ)))))
          linarith
        have hstep := mul_le_mul ha hsqrt_mn (Real.sqrt_nonneg _)
          (mul_nonneg hraw_nn (mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (sq_nonneg _)))
        have hl : (1 : ℝ) * 10 ^ 18 * Real.sqrt (cV + cE + 1) * (Real.log (4 * max cV (max cE 2))) ^ 2 *
            Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) =
            (1 : ℝ) * 10 ^ 18 * (Real.sqrt (cV + cE + 1) * (Real.log (4 * max cV (max cE 2))) ^ 2) *
            Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) := by ring
        have hr : rawSepConst * ((h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2) *
            (2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) =
            universalSepConst * (h : ℝ) * (Real.log (4 * (h : ℝ))) ^ 2 *
            Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by unfold universalSepConst; ring
        linarith
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (2 : ℝ) * 10 ^ 12))
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
      have h2 := mul_le_mul_of_nonneg_right
        ((by norm_num : (4 : ℝ) * 10 ^ 12 ≤ (1 : ℝ) * 10 ^ 20).trans (le_raw_10e20.trans rawSepConst_le))
        (mul_nonneg (mul_nonneg hlog4h_nn (Nat.cast_nonneg (α := ℝ) n)) hδ_nn)
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 12. Generic weak-diameter `β`-separating decompositions
    intro hn4 β γ_ub hβ hγ_ub hγ hsep
    have hgam := hgam_of_invDeg hn4 hγ
    have hta := ta_cut_le hβ (by linarith : 1 ≤ 2 * γ_ub) hgam
      (fun ℓ hℓ => (hasWeakDiamSeparatingDecomp_iff Γ ℓ (1 / 10) β).mp (hsep ℓ hℓ))
    have hsq : Real.sqrt (2 * γ_ub) ≤ (3 / 2 : ℝ) * Real.sqrt γ_ub := by
      rw [Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt 2 ≤ 3 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * max β 1 * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) +
          universalSepConst * max β 1 * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 : 2100000 * max β 1 * Real.sqrt (2 * γ_ub) * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
          universalSepConst * max β 1 * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        have ha : 2100000 * max β 1 * Real.sqrt (2 * γ_ub) ≤ rawSepConst * (max β 1 * Real.sqrt γ_ub) := by
          have hc : (3150000 : ℝ) ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
          have h1a := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2100000 * max β 1)
          have h1b := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ max β 1 * Real.sqrt γ_ub)
          linarith
        calc _ ≤ (rawSepConst * (max β 1 * Real.sqrt γ_ub)) * (2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) :=
              mul_le_mul ha hsqrt_mn (Real.sqrt_nonneg _) (mul_nonneg hraw_nn (mul_nonneg hmb (Real.sqrt_nonneg _)))
          _ = universalSepConst * max β 1 * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
              unfold universalSepConst; ring
      have h2 := mul_le_mul_of_nonneg_right
        ((by norm_num : (600000 : ℝ) ≤ (1 : ℝ) * 10 ^ 20).trans (le_raw_10e20.trans rawSepConst_le))
        (mul_nonneg (mul_nonneg hmb (Nat.cast_nonneg (α := ℝ) n)) hδ_nn)
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 13. Generic `(σ, τ)`-sparse covers
    intro hn4 σ γ_ub τ hσ hτ hγ_ub hγ hcov
    have hgam := hgam_of_invDeg hn4 hγ
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have hlog4 : (1 : ℝ) < Real.log 4 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
    have hlog_gt1 : (1 : ℝ) < Real.log (4 * (τ : ℝ)) :=
      lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by linarith))
    have hα_ge1 : (1 : ℝ) ≤ 28 * σ * Real.log (4 * (τ : ℝ)) := by nlinarith
    have hta := ta_cut_le (by linarith : 0 < 28 * σ * Real.log (4 * (τ : ℝ)))
      (by linarith : 1 ≤ 2 * γ_ub) hgam
      (fun ℓ hℓ => sparseCover_to_separatingDecomp_general hℓ (by norm_num) hσ hτ
        ((hasSparseCover_iff Γ ℓ (1 / 10) σ τ).mp (hcov ℓ hℓ)))
    rw [max_eq_left hα_ge1] at hta
    have hsq : Real.sqrt (2 * γ_ub) ≤ (3 / 2 : ℝ) * Real.sqrt γ_ub := by
      rw [Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt 2 ≤ 3 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    set α := σ * Real.log (4 * (τ : ℝ))
    have hα_nn : 0 ≤ α := by dsimp only [α]; nlinarith
    have heq : 28 * σ * Real.log (4 * (τ : ℝ)) = 28 * α := by dsimp only [α]; ring
    rw [heq] at hta
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * α * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) +
          universalSepConst * α * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 : 2100000 * (28 * α) * Real.sqrt (2 * γ_ub) * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
          universalSepConst * α * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        have ha : 2100000 * (28 * α) * Real.sqrt (2 * γ_ub) ≤ rawSepConst * (α * Real.sqrt γ_ub) := by
          have hc : (88200000 : ℝ) ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
          have h1a := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2100000 * (28 * α))
          have h1b := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ α * Real.sqrt γ_ub)
          linarith
        calc _ ≤ (rawSepConst * (α * Real.sqrt γ_ub)) * (2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) :=
              mul_le_mul ha hsqrt_mn (Real.sqrt_nonneg _) (mul_nonneg hraw_nn (mul_nonneg hα_nn (Real.sqrt_nonneg _)))
          _ = universalSepConst * α * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
              unfold universalSepConst; ring
      have h2 := mul_le_mul_of_nonneg_right
        ((by norm_num : (600000 * 28 : ℝ) ≤ (1 : ℝ) * 10 ^ 20).trans (le_raw_10e20.trans rawSepConst_le))
        (mul_nonneg (mul_nonneg hα_nn (Nat.cast_nonneg (α := ℝ) n)) hδ_nn)
      nlinarith
    exact ⟨hB, to_sep hB⟩
  · -- 14. Generic `α`-padded decompositions
    intro hn4 α γ_ub hα hγ_ub hγ hpad
    have hgam := hgam_of_invDeg hn4 hγ
    have hta := ta_cut_le (by linarith : 0 < 2 * α) (by linarith : 1 ≤ 2 * γ_ub) hgam
      (fun ℓ hℓ => paddedDecomp_to_separatingDecomp hℓ (by norm_num) hα
        (hasPaddedDecomp_to_math Γ ℓ (1 / 10) α (hpad ℓ hℓ)))
    have hmax : max (2 * α) 1 ≤ 2 * max α 1 :=
      max_le (by linarith [le_max_left α 1]) (by linarith [le_max_right α 1])
    have hsq : Real.sqrt (2 * γ_ub) ≤ (3 / 2 : ℝ) * Real.sqrt γ_ub := by
      rw [Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt 2 ≤ 3 / 2 :=
        (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hma : 0 ≤ max α 1 := le_trans zero_le_one (le_max_right _ _)
    have hB : min ((boundary' Γ S).ncard : ℝ) ((boundary' Γ Sᶜ).ncard : ℝ) ≤
        universalSepConst * max α 1 * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) +
          universalSepConst * max α 1 * (n : ℝ) * ((1 : ℝ) / n) := by
      have h1 : 2100000 * max (2 * α) 1 * Real.sqrt (2 * γ_ub) * Real.sqrt (2 * (xi.1.m : ℝ) + (n : ℝ)) ≤
          universalSepConst * max α 1 * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
        have ha : 2100000 * max (2 * α) 1 * Real.sqrt (2 * γ_ub) ≤ rawSepConst * (max α 1 * Real.sqrt γ_ub) := by
          have hc : (6300000 : ℝ) ≤ rawSepConst := le_trans (by norm_num) le_raw_10e20
          have h1a := mul_le_mul (by linarith : 2100000 * max (2 * α) 1 ≤ 4200000 * max α 1) hsq
            (Real.sqrt_nonneg _) (by positivity)
          have h1b := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ max α 1 * Real.sqrt γ_ub)
          linarith
        calc _ ≤ (rawSepConst * (max α 1 * Real.sqrt γ_ub)) * (2 * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ))) :=
              mul_le_mul ha hsqrt_mn (Real.sqrt_nonneg _) (mul_nonneg hraw_nn (mul_nonneg hma (Real.sqrt_nonneg _)))
          _ = universalSepConst * max α 1 * Real.sqrt γ_ub * Real.sqrt ((Γ.edgeSet.ncard : ℝ) + (n : ℝ)) := by
              unfold universalSepConst; ring
      have h2 := mul_le_mul_of_nonneg_right
        ((by norm_num : (1200000 : ℝ) ≤ (1 : ℝ) * 10 ^ 20).trans (le_raw_10e20.trans rawSepConst_le))
        (mul_nonneg (mul_nonneg hma (Nat.cast_nonneg (α := ℝ) n)) hδ_nn)
      have h3 : 600000 * max (2 * α) 1 * (n : ℝ) * ((1 : ℝ) / n) ≤
          1200000 * max α 1 * (n : ℝ) * ((1 : ℝ) / n) := by
        have := mul_le_mul_of_nonneg_right (by linarith : 600000 * max (2 * α) 1 ≤ 1200000 * max α 1)
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ_nn)
        linarith
      nlinarith
    exact ⟨hB, to_sep hB⟩

/-! ## 5. Main randomized TD word-RAM channel publication (`nearLinearSeparator`) -/

private theorem nearLinearSeparator_internal
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c x y, (UniversalSeparator' C c).valid x y → (spec C c).valid x y) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, Γ⟩ =>
          { time := K * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + Γ.edgeSet.ncard + 2 : ℝ)) ^ a }) := by
  classical
  refine ⟨universalSepConst, universalBalConst, universalSepConst_pos, universalBalConst_pos, fun a => ?_⟩
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hbits_le, hfail, hsol, hhalt⟩ :=
    tMasterUnifiedVertexCut a
  -- Wrap `cert` with `prependList` so metadata `[1, n]` / `[0, 0]` is forwarded to `postCutProg`
  let certP := Certificate.prependList (InnerOut := BlockConvexFlow.Word.Output) cert
  let r : PubInput → ℕ := sepBitsOf bits
  let innerIn : PubInput → List ℕ × List ℕ := fun x => (sepMetaOf x, sepInnerInOf x)
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × BlockConvexFlow.Word.Output :=
    fun ((md, inW), b) => (md, run (inW, b))
  -- Polynomial bound on `WPreSep + WPost + r`
  have hPrePoly0 : ∃ C d : ℕ, ∀ x : PubInput, WPreSep bits x + r x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨Cpre, dpre, hPreP⟩ := WPreSep_poly bits
    refine ⟨2 * Cpre, dpre, fun x => ?_⟩
    have hr_le : r x ≤ WPreSep bits x := by
      unfold r WPreSep
      exact le_trans (by omega) (le_max_left _ _)
    have h1 := hPreP x
    have h2 : 2 * Cpre * (inputMetric x + 2) ^ dpre = 2 * (Cpre * (inputMetric x + 2) ^ dpre) := by ring
    omega
  obtain ⟨WOut, Cw, dw, hWOut1, hWOutPoly, hWOutBound⟩ :=
    Certificate.output_poly_bound
      (pre := preSepProg bits) (r := r) (innerIn := innerIn)
      (WPre := WPreSep bits)
      (TPre := fun x => (64 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
      (cPre := 64 + 12 * bits.degree)
      (fun _ => le_rfl)
      (fun x => preSepProg_exec bits x)
      hPrePoly0
      certP
  let WPost : PubInput → ℕ := fun x => 2 * WOut x + 20
  have hPostPoly : ∃ C d : ℕ, ∀ x : PubInput, WPreSep bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨Cpre, dpre, hPreP⟩ := hPrePoly0
    refine ⟨Cpre + 2 * Cw + 20, max dpre dw, fun x => ?_⟩
    have h1 := (hPreP x).trans (Nat.mul_le_mul_left Cpre
      (Nat.pow_le_pow_right (by omega) (le_max_left dpre dw)))
    have h2 := (hWOutPoly x).trans (Nat.mul_le_mul_left Cw
      (Nat.pow_le_pow_right (by omega) (le_max_right dpre dw)))
    have h3 : 1 ≤ (inputMetric x + 2) ^ max dpre dw := Nat.pow_pos (by omega)
    have hdist : (Cpre + 2 * Cw + 20) * (inputMetric x + 2) ^ max dpre dw =
        Cpre * (inputMetric x + 2) ^ max dpre dw +
        2 * (Cw * (inputMetric x + 2) ^ max dpre dw) +
        20 * (inputMetric x + 2) ^ max dpre dw := by ring
    dsimp only [WPost]; omega
  -- Time budget matching `K * (n + m + 1) * (log2(n + m + 2) + 1) ^ d`
  let dTot := max (max time.degree bits.degree) 1
  let cInv := solBudget (Code.encode (Value := ℕ) UnifiedVertexCutData.emptyData.sections, [])
  let solTime' : PubInput → ℕ := fun x => time.eval (sepInputOf x) + cInv + 16 * (sepMetaOf x).length + 32
  have hSolTime' : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime' x := by
    intro x b
    dsimp only [innerIn, solTime']
    by_cases hval : isValidSep x = true
    · have hr_eq : r x = bits.eval (sepInputOf x) := by unfold r sepBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial UnifiedVertexCutInput bits.eval :=
        ⟨sepInputOf x, fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t])
        intro i hi1 hi2; simp [t]
      have h1 := hhalt t
      dsimp only [t] at h1
      rw [← hbits_eq] at h1
      change solBudget (sepInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val) +
        4 * (sepMetaOf x).length + 7 ≤ _
      have : sepInnerInOf x = Code.encode (Value := ℕ) (PublicInput.encode (sepInputOf x)) := rfl
      rw [this]; omega
    · have hr0 : r x = 0 := by unfold r sepBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : sepInnerInOf x = Code.encode (Value := ℕ) UnifiedVertexCutData.emptyData.sections := by
        unfold sepInnerInOf sepDataOf; rw [if_neg hval]
      rw [hin0, hbl]; dsimp only [cInv]; omega
  -- Uniform budget constant `K0`
  let K0 : ℕ := 2 * (time.factor + bits.factor + 1) * 6 ^ dTot +
    time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) + cInv + 128
  let budget : PubInput → ℕ := fun ⟨n, Γ⟩ =>
    K0 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot
  have hbudget : ∀ x : PubInput,
      solTime' x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    rintro ⟨n, Γ⟩
    set x : PubInput := ⟨n, Γ⟩
    have hlen_x : (Code.encode (Value := ℕ) x).length = n + 2 * Γ.edgeSet.ncard + 2 := by
      have h1 := code_pubSepInput x; dsimp only [x] at h1; rw [h1]
      have hrows : (List.ofFn fun u : Fin n => (adjList Γ u).length :: adjList Γ u).flatten.length =
          n + (adjPairs Γ).length := by
        unfold adjPairs
        rw [List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn,
          List.sum_ofFn, List.sum_ofFn]
        simp only [Function.comp_apply, List.length_cons, List.length_map, adjList]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]; omega
      rw [List.length_append, hrows, adjPairs_length_eq_two_mul_edgeCard]
      simp; omega
    have hmeta_len : (sepMetaOf x).length = 2 := by unfold sepMetaOf; split_ifs <;> rfl
    have hpow_pos : 1 ≤ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hsz_ge1 : 1 ≤ n + Γ.edgeSet.ncard + 1 := by omega
    by_cases hval : isValidSep x = true
    · have hvp : 2 ≤ n := by simpa [isValidSep, x] using hval
      have hdata : (sepInputOf x).1 = mkSepData Γ n 1 := by
        simp only [sepInputOf, sepDataOf, hval, ↓reduceIte, x]
      have hR_le : PublicInput.R (sepInputOf x) ≤ 4 * (n + Γ.edgeSet.ncard + 2) := by
        change (sepInputOf x).1.R ≤ _; rw [hdata]
        unfold UnifiedVertexCutData.R; simp only [mkSepData, adjPairs_length_eq_two_mul_edgeCard]; omega
      have hlogS_le : BlockConvexFlow.Word.logScale (sepInputOf x) ≤
          6 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + Γ.edgeSet.ncard + 2 < 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        have hRpow : PublicInput.R (sepInputOf x) ≤ 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 3) := by
          calc PublicInput.R (sepInputOf x) ≤ 4 * (n + Γ.edgeSet.ncard + 2) := hR_le
            _ ≤ 4 * 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) := Nat.mul_le_mul_left 4 hlt.le
            _ = 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 3) := by
                have : 4 = 2 ^ 2 := by decide
                rw [this, ← Nat.pow_add]; congr 1; omega
        have hcl : Nat.clog 2 (PublicInput.R (sepInputOf x)) ≤
            Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 3 :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hRpow
        omega
      have hsz_le : PublicInput.size (sepInputOf x) ≤ 2 * (n + Γ.edgeSet.ncard + 1) := by
        change (sepInputOf x).1.n + (sepInputOf x).1.m + 1 ≤ _
        rw [hdata]; simp only [mkSepData, adjPairs_length_eq_two_mul_edgeCard]; omega
      have heval_le : ∀ (B : Budget), B.degree ≤ dTot →
          B.eval (sepInputOf x) ≤
            2 * B.factor * 6 ^ dTot * (n + Γ.edgeSet.ncard + 1) *
              (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        intro B hBd
        unfold Budget.eval
        have hpowB : (BlockConvexFlow.Word.logScale (sepInputOf x)) ^ B.degree ≤
            6 ^ dTot * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
          calc (BlockConvexFlow.Word.logScale (sepInputOf x)) ^ B.degree
              ≤ (6 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1)) ^ B.degree :=
                Nat.pow_le_pow_left hlogS_le _
            _ ≤ (6 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1)) ^ dTot :=
                Nat.pow_le_pow_right (by omega) hBd
            _ = 6 ^ dTot * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := Nat.mul_pow _ _ _
        calc B.factor * PublicInput.size (sepInputOf x) *
              (BlockConvexFlow.Word.logScale (sepInputOf x)) ^ B.degree
            ≤ B.factor * (2 * (n + Γ.edgeSet.ncard + 1)) *
                (6 ^ dTot * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpowB
          _ = 2 * B.factor * 6 ^ dTot * (n + Γ.edgeSet.ncard + 1) *
                (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by ring
      have htime_b := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
      have hbits_b := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
      have hr_le : r x ≤ bits.eval (sepInputOf x) := by unfold r sepBitsOf; rw [if_pos hval]
      -- Bound `TDMachine.logInputSize x ≤ 4 * (Nat.log 2 (n + m + 2) + 1)`
      have him_le : inputMetric x ≤ 4 * (n + Γ.edgeSet.ncard + 2) := by
        refine inputMetric_le_of_bounds x (by omega) ?_
        intro v hv
        dsimp only [x] at hv
        rw [code_pubSepInput] at hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten,
          List.mem_ofFn] at hv
        rcases hv with (rfl | rfl) | ⟨l, ⟨u, rfl⟩, hl⟩
        · omega
        · omega
        · rcases List.mem_cons.mp hl with rfl | hv'
          · have hdl : (adjList Γ u).length ≤ n := by
              unfold adjList; rw [List.length_map, adjVerts_length]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
            omega
          · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv'; have := w.isLt; omega
      have hlogIn_le : TDMachine.logInputSize x ≤ 4 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) := by
        change Nat.log 2 (inputMetric x) + 1 ≤ _
        have hlt : n + Γ.edgeSet.ncard + 2 < 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        have him_lt : inputMetric x < 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 3) := by
          calc inputMetric x ≤ 4 * (n + Γ.edgeSet.ncard + 2) := him_le
            _ < 4 * 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
            _ = 2 ^ (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 3) := by
                have : 4 = 2 ^ 2 := by decide
                rw [this, ← Nat.pow_add]; congr 1; omega
        have hlg : Nat.log 2 (inputMetric x) ≤ Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 2 := by
          by_cases h0 : inputMetric x = 0
          · rw [h0]; simp
          · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) h0).mpr him_lt)
        omega
      have hlogIn_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) ≤
          4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        have hlin : Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1 ≤
            (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
          have := Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1 by omega)
            (le_max_right _ _ : 1 ≤ dTot)
          simpa only [pow_one] using this
        have h1 : 4 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ≤
            4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
          calc 4 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1)
              ≤ 4 * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := Nat.mul_le_mul_left 4 hlin
            _ ≤ 4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hsz_ge1)
        split_ifs <;> omega
      have hlen_b : (Code.encode (Value := ℕ) x).length ≤
          4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        have h1 : n + 2 * Γ.edgeSet.ncard + 2 ≤ 4 * (n + Γ.edgeSet.ncard + 1) := by omega
        exact (by omega : (Code.encode (Value := ℕ) x).length ≤ 4 * (n + Γ.edgeSet.ncard + 1)).trans
          (Nat.le_mul_of_pos_right _ hpow_pos)
      have hconst_b : cInv + 16 * (sepMetaOf x).length + 33 ≤
          (cInv + 120) * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (sepMetaOf x).length + 33 ≤ cInv + 120 := by omega
        rw [Nat.mul_assoc]
        exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          2 * time.factor * 6 ^ dTot * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          2 * bits.factor * 6 ^ dTot * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          (2 * 6 ^ dTot + time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput)) *
            (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          (cInv + 120) * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        dsimp only [budget, K0]; ring
      dsimp only [solTime']
      omega
    · -- Invalid input: `r x = 0`, `sepInputOf x = emptyData`!
      have hr0 : r x = 0 := by unfold r sepBitsOf; rw [if_neg hval]
      have hxi0 : sepInputOf x = (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) := by
        apply Subtype.ext; show sepDataOf x = UnifiedVertexCutData.emptyData
        unfold sepDataOf; rw [if_neg hval]
      dsimp only [solTime']
      rw [hr0, hxi0]; simp only [↓reduceIte, Nat.add_zero]
      have hlen_b : (Code.encode (Value := ℕ) x).length ≤
          4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        have h1 : n + 2 * Γ.edgeSet.ncard + 2 ≤ 4 * (n + Γ.edgeSet.ncard + 1) := by omega
        exact (by omega : (Code.encode (Value := ℕ) x).length ≤ 4 * (n + Γ.edgeSet.ncard + 1)).trans
          (Nat.le_mul_of_pos_right _ hpow_pos)
      have hconst_b : time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) +
          cInv + 16 * (sepMetaOf x).length + 33 ≤
          (time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) + cInv + 124) *
            (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        have h1 : time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) +
            cInv + 16 * (sepMetaOf x).length + 33 ≤
            time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) + cInv + 124 := by omega
        rw [Nat.mul_assoc]
        exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          2 * (time.factor + bits.factor + 1) * 6 ^ dTot * (n + Γ.edgeSet.ncard + 1) *
            (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          4 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot +
          (time.eval (⟨UnifiedVertexCutData.emptyData, UnifiedVertexCutData.emptyData_valid⟩ : UnifiedVertexCutInput) + cInv + 124) *
            (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot := by
        dsimp only [budget, K0]; ring
      omega
  -- Bad event on public trials
  let badPub : ∀ x : PubInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidSep x = true then
      have hr_eq : r x = bits.eval (sepInputOf x) := by unfold r sepBitsOf; rw [if_pos hval]
      badSol ⟨sepInputOf x, fun i => b (i.cast hr_eq.symm)⟩
    else False
  -- Apply `solvableMonteCarlo_of_certificate`!
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preSepProg bits) (post := postCutProg)
    (preSepProg_wf bits) postCutProg_wf
    r innerIn fSol postCutOut
    (WPreSep bits)
    (fun x => (64 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (64 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 64) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preSepProg_exec bits x)
    certP
    WPost 25
    (fun _ => by dsimp only [WPost]; omega)
    (fun x b => by
      have hout := hWOutBound x b
      have hWlt : 2 * inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) + 20 < WPost x := by
        dsimp only [fSol, WPost] at hout ⊢; omega
      by_cases hval : isValidSep x = true
      · have hm : sepMetaOf x = [1, x.1] := by unfold sepMetaOf; rw [if_pos hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 1) (n := x.1) (Or.inr rfl)
            (run (sepInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt)
      · have hm : sepMetaOf x = [0, 0] := by unfold sepMetaOf; rw [if_neg hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 0) (n := 0) (Or.inl rfl)
            (run (sepInnerInOf x, List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt))
    hPostPoly solTime' hSolTime' budget hbudget
    (spec universalSepConst universalBalConst)
    (fun ⟨n, Γ⟩ => 1 / ((n + Γ.edgeSet.ncard + 2 : ℚ)) ^ a)
    badPub
    (fun x b hnb => by
      by_cases hval : isValidSep x = true
      · have hr_eq : r x = bits.eval (sepInputOf x) := by unfold r sepBitsOf; rw [if_pos hval]
        let t : BlockConvexFlow.Word.Trial UnifiedVertexCutInput bits.eval :=
          ⟨sepInputOf x, fun i => b (i.cast hr_eq.symm)⟩
        have hnb' : ¬ badSol t := by simpa [badPub, hval, t] using hnb
        have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
          apply List.ext_getElem (by simp [hr_eq, t])
          intro i hi1 hi2; simp [t]
        have ⟨hfl, hacc⟩ := hsol t hnb'
        rw [← hbits_eq] at hfl hacc
        exact hspec universalSepConst universalBalConst x _ (masterAccepts_to_universal x _ hval hfl hacc)
      · exact hspec universalSepConst universalBalConst x _ (by
          rcases x with ⟨n, Γ⟩
          intro hn2
          exfalso; apply hval; simp [isValidSep, hn2]))
    (fun x => by
      by_cases hval : isValidSep x = true
      · have hr_eq : r x = bits.eval (sepInputOf x) := by unfold r sepBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (sepInputOf x)) → Fin 2 =>
              badSol ⟨sepInputOf x, b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) /
            2 ^ r x = BlockConvexFlow.Word.failureProbability badSol (sepInputOf x) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (sepInputOf x)).trans ?_
        rcases x with ⟨n, Γ⟩
        have hR_ge : (n + Γ.edgeSet.ncard + 2 : ℚ) ≤ (PublicInput.R (sepInputOf ⟨n, Γ⟩) : ℚ) := by
          have hdata : (sepInputOf ⟨n, Γ⟩).1 = mkSepData Γ n 1 := by
            simp only [sepInputOf, sepDataOf, hval, ↓reduceIte]
          change _ ≤ ((sepInputOf ⟨n, Γ⟩).1.R : ℚ)
          rw [hdata]; unfold UnifiedVertexCutData.R
          simp only [mkSepData, adjPairs_length_eq_two_mul_edgeCard]
          exact_mod_cast (by omega : n + Γ.edgeSet.ncard + 2 ≤ 2 * (2 + n + 2 * Γ.edgeSet.ncard + n))
        have hpos : (0 : ℚ) < ((n + Γ.edgeSet.ncard + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have htp_eq : (fun x : PubInput =>
        ({ time := Cmc * budget x,
           successProb := 1 - ((1 / ((x.1 + x.2.edgeSet.ncard + 2 : ℚ)) ^ a : ℚ) : ℝ) } : TimeProb)) =
      (fun ⟨n, Γ⟩ =>
        { time := Cmc * K0 * (n + Γ.edgeSet.ncard + 1) * (Nat.log 2 (n + Γ.edgeSet.ncard + 2) + 1) ^ dTot
          successProb := 1 - 1 / ((n + Γ.edgeSet.ncard + 2 : ℝ)) ^ a }) := by
    funext ⟨n, Γ⟩; congr 1
    · dsimp only [budget]; ring
    · push_cast; rfl
  rw [← htp_eq]
  exact hMC

theorem nearLinearSeparator
    (spec : ℝ → ℝ → IOSpec PubInput PubOutput)
    (hspec : ∀ C c x y, (UniversalSeparator' C c).valid x y → (spec C c).valid x y) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ a : ℕ, ∃ K d,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C c)
        (fun ⟨n, G⟩ =>
          { time := K * (n + G.edgeSet.ncard + 1) * (Nat.log 2 (n + G.edgeSet.ncard + 2) + 1) ^ d
            successProb := 1 - 1 / ((n + G.edgeSet.ncard + 2 : ℝ)) ^ a }) :=
  nearLinearSeparator_internal spec hspec

end Formalgo.Algorithms.GraphSeparators.LLMUnchecked
