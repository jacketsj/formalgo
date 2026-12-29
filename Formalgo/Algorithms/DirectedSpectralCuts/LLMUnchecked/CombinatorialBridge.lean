import Formalgo.Data.DirectedCuts
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.CombinatorialPreCodec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Proof

set_option linter.all false

/-! # Combinatorial statement bridges for directed vertex expansion and edge conductance

LLM-generated; not checked by a human.

Connects the pure combinatorial specifications in
`Formalgo.Algorithms.DirectedSpectralCuts.VertexExpansion` and
`Formalgo.Algorithms.DirectedSpectralCuts.EdgeConductance` to
`Word.tDirectedSpectralCut_vs_balancedExpansion_thm` via `preVertexProg`, `preEdgeProg`,
`postCutProg`, and `solvableMonteCarlo_of_certificate`.
-/

set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.CombinatorialPreCodec
open BlockFlow.Word.DirectedSpectral
open scoped Pointwise

/-! ## 1. Combinatorial math lemmas (`WordCodeCompat ℤ/ℚ` come from `CodeCompatBase`) -/

private noncomputable def balancedVertexExpansion' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (π : Fin n → ℝ) (α : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ S : Set (Fin n),
    α ≤ min (DirectedCuts.mass π S) (DirectedCuts.mass π Sᶜ) ∧
    DirectedCuts.vertexExpansion G π S = v}

private noncomputable def balancedEdgeConductance' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℕ) (α : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ S : Set (Fin n),
    α * DirectedCuts.cutVolume G cap Set.univ ≤
      min (DirectedCuts.cutVolume G cap S) (DirectedCuts.cutVolume G cap Sᶜ) ∧
    DirectedCuts.edgeConductance G cap S = v}

private theorem normalizeWeight_pos {n : ℕ} {w : Fin n → ℕ} (hw : ∀ v, 0 < w v) (v : Fin n) :
    0 < DirectedCuts.normalizeWeight w v := by
  unfold DirectedCuts.normalizeWeight
  exact div_pos (Nat.cast_pos.mpr (hw v))
    (Finset.sum_pos (fun u _ => Nat.cast_pos.mpr (hw u)) ⟨v, Finset.mem_univ v⟩)

private theorem normalizeWeight_sum_one {n : ℕ} {w : Fin n → ℕ} (hn : 0 < n) (hw : ∀ v, 0 < w v) :
    ∑ v : Fin n, DirectedCuts.normalizeWeight w v = 1 := by
  unfold DirectedCuts.normalizeWeight
  rw [← Finset.sum_div]
  have hpos : (0 : ℝ) < ∑ u : Fin n, (w u : ℝ) :=
    Finset.sum_pos (fun u _ => Nat.cast_pos.mpr (hw u)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact div_self hpos.ne'

private theorem mass_add_compl {n : ℕ} (π : Fin n → ℝ) (S : Set (Fin n)) :
    DirectedCuts.mass π S + DirectedCuts.mass π Sᶜ = ∑ v : Fin n, π v := by
  classical
  unfold DirectedCuts.mass
  simp only [Set.indicator_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S <;> simp [hv]

private theorem balanced_cut_implies_kappa_feasible {n : ℕ} {w : Fin n → ℕ} (hn : 0 < n)
    (hw : ∀ v, 0 < w v) {α : ℚ} (hα : 0 < α)
    (hT : ∃ T : Set (Fin n),
      (α : ℝ) ≤ min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) T)
        (DirectedCuts.mass (DirectedCuts.normalizeWeight w) Tᶜ)) :
    ∀ v : Fin n, (w v : ℝ) / (∑ u : Fin n, (w u : ℝ)) ≤
      ((α⁻¹ : ℚ) : ℝ) / (1 + ((α⁻¹ : ℚ) : ℝ)) := by
  classical
  obtain ⟨T, hbal⟩ := hT
  set π := DirectedCuts.normalizeWeight w
  have hπ_pos : ∀ v, 0 < π v := normalizeWeight_pos hw
  have hsum : DirectedCuts.mass π T + DirectedCuts.mass π Tᶜ = 1 := by
    rw [mass_add_compl, normalizeWeight_sum_one hn hw]
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hrhs : ((α⁻¹ : ℚ) : ℝ) / (1 + ((α⁻¹ : ℚ) : ℝ)) = 1 / (1 + (α : ℝ)) := by
    push_cast; field_simp [hαR.ne']; ring
  intro v
  change π v ≤ _
  rw [hrhs]
  have hv_le : π v ≤ 1 - (α : ℝ) := by
    by_cases hv : v ∈ T
    · have h1 : π v ≤ DirectedCuts.mass π T := by
        unfold DirectedCuts.mass
        simp only [Set.indicator_apply]
        have := Finset.single_le_sum (f := fun u : Fin n => if u ∈ T then π u else 0)
          (fun u _ => by split_ifs <;> [exact (hπ_pos u).le; exact le_rfl]) (Finset.mem_univ v)
        simpa [hv] using this
      linarith [le_trans hbal (min_le_right _ _)]
    · have h1 : π v ≤ DirectedCuts.mass π Tᶜ := by
        unfold DirectedCuts.mass
        simp only [Set.indicator_apply]
        have := Finset.single_le_sum (f := fun u : Fin n => if u ∈ Tᶜ then π u else 0)
          (fun u _ => by split_ifs <;> [exact (hπ_pos u).le; exact le_rfl]) (Finset.mem_univ v)
        simpa [hv] using this
      linarith [le_trans hbal (min_le_left _ _)]
  have h1m : 1 - (α : ℝ) ≤ 1 / (1 + (α : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (α : ℝ)]
  exact hv_le.trans h1m

private theorem hopBall_eq_ball' {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) (r : ℕ) :
    DirectedCuts.hopBall Γ v r = ball' Γ v r := by
  induction r with
  | zero =>
    ext u
    simp only [DirectedCuts.hopBall, ball', Set.mem_setOf_eq, Nat.cast_zero, nonpos_iff_eq_zero,
      SimpleGraph.edist_eq_zero_iff, Function.iterate_zero_apply, Set.mem_singleton_iff]
    exact eq_comm
  | succ r ih =>
    rw [ball', Function.iterate_succ_apply']
    change DirectedCuts.hopBall Γ v (r + 1) = ball' Γ v r ∪ {u | ∃ w ∈ ball' Γ v r, Γ.Adj w u}
    rw [← ih]
    ext u
    simp only [DirectedCuts.hopBall, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro hle
      have hne : Γ.edist v u ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top (r + 1)) hle
      obtain ⟨p, hp⟩ := Γ.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ r + 1 := by
        have h1 : (p.length : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by simpa [hp] using hle
        exact Nat.cast_le.mp h1
      rcases Nat.lt_or_eq_of_le hplen with hlt | heq
      · left
        have h1 : (p.length : ℕ∞) ≤ (r : ℕ∞) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)
        exact (Γ.edist_le p).trans h1
      · right
        cases hrp : p.reverse with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hrp
          simp [heq] at this
        | @cons _ w _ hadj q =>
          refine ⟨w, ?_, hadj.symm⟩
          have hqlen : q.length = r := by
            have := congrArg SimpleGraph.Walk.length hrp
            simp [heq] at this; omega
          have : (q.reverse.length : ℕ∞) ≤ (r : ℕ) := by simp [hqlen]
          exact (Γ.edist_le q.reverse).trans this
    · rintro (hle | ⟨w, hw, hadj⟩)
      · exact hle.trans (by exact_mod_cast Nat.le_succ r)
      · calc Γ.edist v u ≤ Γ.edist v w + Γ.edist w u := Γ.edist_triangle
          _ ≤ (r : ℕ∞) + 1 := add_le_add hw (Γ.edist_le (.cons hadj .nil))
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private theorem harmonic_cast_eq (r : ℕ) :
    (harmonic r : ℝ) = ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (by omega)]
    simp [one_div]

private theorem ballEntropyProfile'_le_two_mul_comb {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ v, 0 < π v)
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile' π Γ ≤ 2 * DirectedCuts.ballEntropy π Γ := by
  classical
  unfold DirectedCuts.ballEntropy ballEntropyProfile'
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h2
    rwa [Real.log_exp] at this
  have hterm_nonneg : ∀ (r : ℕ), 0 ≤ ∑ v : Fin n, π v * Real.log (DirectedCuts.mass π (DirectedCuts.hopBall Γ v r) / π v) := by
    intro r
    refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ v).le (Real.log_nonneg ?_)
    rw [one_le_div (hπ v)]
    unfold DirectedCuts.mass
    simp only [Set.indicator_apply]
    have hmem : v ∈ DirectedCuts.hopBall Γ v r := by simp [DirectedCuts.hopBall]
    calc π v = if v ∈ DirectedCuts.hopBall Γ v r then π v else 0 := by rw [if_pos hmem]
      _ ≤ ∑ u : Fin n, if u ∈ DirectedCuts.hopBall Γ v r then π u else 0 :=
        Finset.single_le_sum (f := fun u => if u ∈ DirectedCuts.hopBall Γ v r then π u else 0)
          (fun u _ => by split_ifs <;> [exact (hπ u).le; exact le_rfl]) (Finset.mem_univ v)
  have hH_pos : ∀ r : ℕ, 1 ≤ r → 0 < ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ) := fun r hr =>
    Finset.sum_pos (fun i hi => div_pos one_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩
  have hbdd' : BddBelow {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧
      x = ((∑ v : Fin n, π v * Real.log (measure' π (ball' Γ v r) / π v)) + (1 / 2 + Real.log 2) * (r : ℝ)) /
          (∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / (i : ℝ))} := by
    refine ⟨0, ?_⟩
    rintro x ⟨r, hr, rfl⟩
    have hE := hterm_nonneg r
    simp_rw [hopBall_eq_ball'] at hE
    exact div_nonneg (add_nonneg hE (mul_nonneg (by positivity) (Nat.cast_nonneg r))) (hH_pos r hr).le
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine le_ciInf fun r => ?_
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2), harmonic_cast_eq (r : ℕ)]
  refine (csInf_le hbdd' ⟨r.1, r.2, rfl⟩).trans ?_
  have hmass_eq : ∀ v, measure' π (ball' Γ v r.1) = DirectedCuts.mass π (DirectedCuts.hopBall Γ v r.1) := fun v => by
    rw [hopBall_eq_ball']
    unfold measure' DirectedCuts.mass
    simp only [Set.indicator_apply]
  simp_rw [hmass_eq]
  have hH := hH_pos (r : ℕ) r.2
  have hE := hterm_nonneg (r : ℕ)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hH.le
  have hprod : (1 / 2 + Real.log 2) * ((r : ℕ) : ℝ) ≤ 2 * ((r : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [mul_add]
  exact add_le_add (by rw [two_mul]; exact le_add_of_nonneg_left hE) hprod

private theorem ballEntropy_comb_nonneg {n : ℕ} {π : Fin n → ℝ} (hπ : ∀ v, 0 < π v)
    (Γ : SimpleGraph (Fin n)) : 0 ≤ DirectedCuts.ballEntropy π Γ := by
  classical
  unfold DirectedCuts.ballEntropy
  refine Real.iInf_nonneg fun r => ?_
  rw [harmonic_cast_eq (r : ℕ)]
  refine div_nonneg (add_nonneg ?_ (Nat.cast_nonneg r.1)) ?_
  · refine Finset.sum_nonneg fun v _ => mul_nonneg (hπ v).le (Real.log_nonneg ?_)
    rw [one_le_div (hπ v)]
    unfold DirectedCuts.mass
    simp only [Set.indicator_apply]
    have hmem : v ∈ DirectedCuts.hopBall Γ v r.1 := by simp [DirectedCuts.hopBall]
    calc π v = if v ∈ DirectedCuts.hopBall Γ v r.1 then π v else 0 := by rw [if_pos hmem]
      _ ≤ ∑ u : Fin n, if u ∈ DirectedCuts.hopBall Γ v r.1 then π u else 0 :=
        Finset.single_le_sum (f := fun u => if u ∈ DirectedCuts.hopBall Γ v r.1 then π u else 0)
          (fun u _ => by split_ifs <;> [exact (hπ u).le; exact le_rfl]) (Finset.mem_univ v)
  · exact (Finset.sum_pos (fun i hi => div_pos one_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, r.2⟩⟩).le

/-! ## 2. Vertex-expansion specialization math lemmas -/

private theorem trial_eq_of_input_eq {X : Type} {B : X → ℕ} {x₁ x₂ : X} (hx : x₁ = x₂)
    {b₁ : Fin (B x₁) → Fin 2} {b₂ : Fin (B x₂) → Fin 2}
    (hb : ∀ i : Fin (B x₁), b₁ i = b₂ (i.cast (congrArg B hx))) :
    (⟨x₁, b₁⟩ : BlockConvexFlow.Word.Trial X B) = ⟨x₂, b₂⟩ := by
  cases hx
  congr 1; funext i; exact hb i

private theorem measure'_decodeMeasure'_eq_mass {n : ℕ} (w : Fin n → ℕ) (S : Set (Fin n)) :
    measure' (decodeMeasure' w) S = DirectedCuts.mass (DirectedCuts.normalizeWeight w) S := by
  classical
  unfold measure' DirectedCuts.mass decodeMeasure' DirectedCuts.normalizeWeight
  simp only [Set.indicator_apply]

private theorem vertex_cutCost_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (w : Fin n → ℕ) (hw : ∀ v, 0 < w v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1)
    (X : Finset (Fin n)) :
    let d := mkCutData G hE w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1 hvp
    let W := ∑ u : Fin n, (w u : ℝ)
    Math.cutCost d.toDigraph (d.toCapacities hd) X =
      ((Sδ : ℝ) * W / (U : ℝ)) * DirectedCuts.mass (DirectedCuts.normalizeWeight w) (G.vertexBoundary (X : Set (Fin n))) := by
  classical
  intro d hd W
  have hW_pos : (0 : ℝ) < W := by
    have hn : 0 < n := by have := hvp.2.2.1; omega
    exact Finset.sum_pos (fun u _ => Nat.cast_pos.mpr (hw u)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold Math.cutCost DirectedCuts.mass
  simp only [Set.indicator_apply]
  change ∑ v ∈ Xᶜ, (Math.vertexCutCap d.toDigraph (d.toCapacities hd) X v).toReal = _
  have hsplit : ∑ v : Fin n, (if v ∈ G.vertexBoundary (X : Set (Fin n)) then
        ((Sδ : ℝ) * W / (U : ℝ)) * DirectedCuts.normalizeWeight w v else 0) =
      ∑ v ∈ Xᶜ, if v ∈ G.vertexBoundary (X : Set (Fin n)) then
        ((Sδ : ℝ) * W / (U : ℝ)) * DirectedCuts.normalizeWeight w v else 0 := by
    symm
    rw [Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hvXc
    have hvX : v ∈ X := by simpa using hvXc
    have hnb : v ∉ G.vertexBoundary (X : Set (Fin n)) := fun h => h.1 hvX
    simp [hnb]
  have hrhs_eq : ((Sδ : ℝ) * W / (U : ℝ)) *
      ∑ v : Fin n, (if v ∈ G.vertexBoundary (X : Set (Fin n)) then DirectedCuts.normalizeWeight w v else 0) =
      ∑ v ∈ Xᶜ, if v ∈ G.vertexBoundary (X : Set (Fin n)) then
        ((Sδ : ℝ) * W / (U : ℝ)) * DirectedCuts.normalizeWeight w v else 0 := by
    rw [Finset.mul_sum, ← hsplit]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [hrhs_eq]
  refine Finset.sum_congr rfl fun v hvXc => ?_
  have hvX : v ∉ X := Finset.mem_compl.mp hvXc
  unfold Math.vertexCutCap
  have hcV : (d.toCapacities hd).cV v = some (((w v * Sδ : ℕ) : ℝ) / (U : ℝ)) := by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCV, Nat.ne_of_gt (hw v), Nat.ne_of_gt hSδ]
  have hcE : ∀ e : Fin m, (d.toCapacities hd).cE e = none := fun e => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCE]
  rw [hcV]
  have hmem_iff : (d.toDigraph.arcsTo X v).Nonempty ↔ v ∈ G.vertexBoundary (X : Set (Fin n)) := by
    constructor
    · rintro ⟨e, he⟩
      simp only [Math.Digraph.arcsTo, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have h1 : (G.endpoints ⟨e, by rw [hE]; trivial⟩).1 ∈ X := by
        have h1' := he.1; dsimp only [d, DirectedCutData.toDigraph, mkCutData] at h1'; exact h1'
      have h2 : (G.endpoints ⟨e, by rw [hE]; trivial⟩).2 = v := by
        have h2' := he.2; dsimp only [d, DirectedCutData.toDigraph, mkCutData] at h2'; exact h2'
      exact ⟨hvX, ⟨e, by rw [hE]; trivial⟩, Finset.mem_coe.mpr h1, h2⟩
    · rintro ⟨_, e, ht, hh⟩
      refine ⟨e.1, ?_⟩
      simp only [Math.Digraph.arcsTo, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : ∀ h : e.1 ∈ G.edgeSet, (⟨e.1, h⟩ : G.edgeSet) = e := fun _ => Subtype.ext rfl
      have ht' : (G.endpoints e).1 ∈ X := Finset.mem_coe.mp ht
      exact ⟨by change (G.endpoints ⟨e.1, _⟩).1 ∈ X; rwa [heq],
        by change (G.endpoints ⟨e.1, _⟩).2 = v; rwa [heq]⟩
  by_cases hne : (d.toDigraph.arcsTo X v).Nonempty
  · obtain ⟨e0, he0⟩ := hne
    rw [Math.Cap.sum_eq_none he0 (hcE e0), if_pos (hmem_iff.mp ⟨e0, he0⟩)]
    simp only [Math.Cap.min, Math.Cap.toReal_some, DirectedCuts.normalizeWeight]
    dsimp only [W] at hW_pos ⊢
    push_cast; field_simp [hW_pos.ne', (Nat.cast_pos.mpr hU).ne']
  · have hemp : d.toDigraph.arcsTo X v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Math.Cap.sum_empty, if_neg (mt hmem_iff.mpr hne)]
    simp only [Math.Cap.min, Math.Cap.toReal_some]
    exact min_eq_right (by positivity)

private theorem vertex_expansion_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (w : Fin n → ℕ) (hw : ∀ v, 0 < w v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1)
    (X : Finset (Fin n)) :
    let d := mkCutData G hE w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1 hvp
    let W := ∑ u : Fin n, (w u : ℝ)
    Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) X =
      ((Sδ : ℝ) * W / (U : ℝ)) * DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) (X : Set (Fin n)) := by
  intro d hd W
  have hlam_nn : 0 ≤ (Sδ : ℝ) * W / (U : ℝ) := by
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun u _ => Nat.cast_nonneg (w u)
    positivity
  unfold Math.expansion DirectedCuts.vertexExpansion
  have hc1 := vertex_cutCost_eq G hE w hw κ U Sδ hU hSδ hvp X
  have hc2 := vertex_cutCost_eq G hE w hw κ U Sδ hU hSδ hvp Xᶜ
  have hm1 : (d.toMeasure hd).measure X = DirectedCuts.mass (DirectedCuts.normalizeWeight w) (X : Set (Fin n)) :=
    (mkCutData_measure_coe G w _ _ κ U 1 hvp X).symm.trans (measure'_decodeMeasure'_eq_mass w _)
  have hm2 : (d.toMeasure hd).measure Xᶜ = DirectedCuts.mass (DirectedCuts.normalizeWeight w) (X : Set (Fin n))ᶜ :=
    (mkCutData_measure_compl_coe G w _ _ κ U 1 hvp X).symm.trans (measure'_decodeMeasure'_eq_mass w _)
  have hnum : min (Math.cutCost d.toDigraph (d.toCapacities hd) X) (Math.cutCost d.toDigraph (d.toCapacities hd) Xᶜ) =
      ((Sδ : ℝ) * W / (U : ℝ)) *
        min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) (G.vertexBoundary (X : Set (Fin n))))
            (DirectedCuts.mass (DirectedCuts.normalizeWeight w) (G.vertexBoundary (X : Set (Fin n))ᶜ)) := by
    have h := congrArg₂ min hc1 hc2
    rw [Finset.coe_compl, ← mul_min_of_nonneg _ _ hlam_nn] at h
    exact h
  have hden : min ((d.toMeasure hd).measure X) ((d.toMeasure hd).measure Xᶜ) =
      min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) (X : Set (Fin n)))
          (DirectedCuts.mass (DirectedCuts.normalizeWeight w) (X : Set (Fin n))ᶜ) :=
    congrArg₂ min hm1 hm2
  exact (congrArg₂ (· / ·) hnum hden).trans (mul_div_assoc _ _ _)

private theorem vertex_balancedExpansion_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (w : Fin n → ℕ) (hw : ∀ v, 0 < w v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1)
    (α : ℝ) :
    let d := mkCutData G hE w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1 hvp
    let W := ∑ u : Fin n, (w u : ℝ)
    Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd) =
      ((Sδ : ℝ) * W / (U : ℝ)) * balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) α := by
  classical
  intro d hd W
  set lam := (Sδ : ℝ) * W / (U : ℝ)
  have hlam_nn : 0 ≤ lam := by
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun u _ => Nat.cast_nonneg (w u)
    dsimp only [lam]; positivity
  unfold Math.balancedExpansion balancedVertexExpansion'
  change sInf {r : ℝ | ∃ S : Finset (Fin n),
        α ≤ (d.toMeasure hd).measure S ∧ α ≤ (d.toMeasure hd).measure Sᶜ ∧
        r = Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) S} = _
  have hset :
      {r : ℝ | ∃ S : Finset (Fin n),
        α ≤ (d.toMeasure hd).measure S ∧ α ≤ (d.toMeasure hd).measure Sᶜ ∧
        r = Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) S} =
      lam • {x : ℝ | ∃ S : Set (Fin n),
        α ≤ min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) S)
          (DirectedCuts.mass (DirectedCuts.normalizeWeight w) Sᶜ) ∧
        DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) S = x} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨S, h1, h2, rfl⟩
      have hm1 : (d.toMeasure hd).measure S = DirectedCuts.mass (DirectedCuts.normalizeWeight w) (S : Set (Fin n)) :=
        (mkCutData_measure_coe G w _ _ κ U 1 hvp S).symm.trans (measure'_decodeMeasure'_eq_mass w _)
      have hm2 : (d.toMeasure hd).measure Sᶜ = DirectedCuts.mass (DirectedCuts.normalizeWeight w) (S : Set (Fin n))ᶜ :=
        (mkCutData_measure_compl_coe G w _ _ κ U 1 hvp S).symm.trans (measure'_decodeMeasure'_eq_mass w _)
      refine ⟨DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) (S : Set (Fin n)),
        ⟨(S : Set (Fin n)), le_min (hm1 ▸ h1) (hm2 ▸ h2), rfl⟩,
        (vertex_expansion_eq G hE w hw κ U Sδ hU hSδ hvp S).symm⟩
    · rintro ⟨_, ⟨S, hbal, rfl⟩, rfl⟩
      let Sf : Finset (Fin n) := S.toFinset
      have hSf : (Sf : Set (Fin n)) = S := by ext v; simp [Sf]
      have hm1 : (d.toMeasure hd).measure Sf = DirectedCuts.mass (DirectedCuts.normalizeWeight w) S := by
        rw [(mkCutData_measure_coe G w _ _ κ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]
      have hm2 : (d.toMeasure hd).measure Sfᶜ = DirectedCuts.mass (DirectedCuts.normalizeWeight w) Sᶜ := by
        rw [(mkCutData_measure_compl_coe G w _ _ κ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]
      refine ⟨Sf, hm1 ▸ (hbal.trans (min_le_left _ _)), hm2 ▸ (hbal.trans (min_le_right _ _)), ?_⟩
      rw [vertex_expansion_eq G hE w hw κ U Sδ hU hSδ hvp Sf, hSf]
  rw [hset, Real.sInf_smul_of_nonneg hlam_nn, smul_eq_mul]

private theorem vertex_capRatioMax_le {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (w : Fin n → ℕ) (hw : ∀ v, 0 < w v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1) :
    let d := mkCutData G hE w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1 hvp
    let W := ∑ u : Fin n, (w u : ℝ)
    Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) ≤ (Sδ : ℝ) * W / (U : ℝ) := by
  intro d hd W
  have hW_pos : (0 : ℝ) < W := by
    have hn : 0 < n := by have := hvp.2.2.1; omega
    exact Finset.sum_pos (fun u _ => Nat.cast_pos.mpr (hw u)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold Math.capRatioMax
  refine Finset.sup'_le _ _ fun v _ => ?_
  have hcV : (d.toCapacities hd).cV v = some (((w v * Sδ : ℕ) : ℝ) / (U : ℝ)) := by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCV, Nat.ne_of_gt (hw v), Nat.ne_of_gt hSδ]
  have hb_le : Math.bCap d.toDigraph (d.toCapacities hd) v ≤ ((w v * Sδ : ℕ) : ℝ) / (U : ℝ) := by
    unfold Math.bCap
    have h1 := Math.Cap.toReal_min_le_left (a := (d.toCapacities hd).cV v)
      (b := Math.Cap.sum (d.toDigraph.inArcs v) (d.toCapacities hd).cE) (by simp [hcV])
    simpa [hcV] using h1
  have hπ_eq : (d.toMeasure hd) v = (w v : ℝ) / W :=
    congrFun (mkCutData_measure_eq G w _ _ κ U 1 hvp) v
  have hπ_pos : 0 < (d.toMeasure hd) v := (d.toMeasure hd).pos v
  rw [div_le_iff₀ hπ_pos]
  calc Math.bCap d.toDigraph (d.toCapacities hd) v
      ≤ ((w v * Sδ : ℕ) : ℝ) / (U : ℝ) := hb_le
    _ = ((Sδ : ℝ) * W / (U : ℝ)) * ((w v : ℝ) / W) := by push_cast; field_simp [hW_pos.ne', (Nat.cast_pos.mpr hU).ne']
    _ = ((Sδ : ℝ) * W / (U : ℝ)) * (d.toMeasure hd) v := by rw [hπ_eq]

private theorem vertex_shadowGraph_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (w : Fin n → ℕ) (hw : ∀ v, 0 < w v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1) :
    let d := mkCutData G hE w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none) κ U 1 hvp
    Math.shadowGraph d.toDigraph (d.toCapacities hd) = G.underlying := by
  intro d hd
  have hcV : ∀ v : Fin d.n, (d.toCapacities hd).cV v = some (((w v * Sδ : ℕ) : ℝ) / (U : ℝ)) := fun v => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCV, Nat.ne_of_gt (hw v), Nat.ne_of_gt hSδ]
  have hcE : ∀ e : Fin d.m, (d.toCapacities hd).cE e = none := fun e => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCE]
  have hlt_of_in : ∀ (e : Fin d.m) (v : Fin d.n), d.toDigraph.head e = v →
      v ∈ Math.bottleneckSet d.toDigraph (d.toCapacities hd) := by
    intro e v hh
    have he : e ∈ d.toDigraph.inArcs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
    simp only [Math.bottleneckSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Math.Cap.sum_eq_none he (hcE e), hcV v]; trivial
  ext u v
  simp only [Math.shadowGraph, MultiDigraph.underlying, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨e, ht, hh, _⟩ | ⟨e, ht, hh, _⟩⟩
    · refine ⟨hne, Or.inl ⟨⟨e, by rw [hE]; trivial⟩, Prod.ext ?_ ?_⟩⟩
      · simpa [d, DirectedCutData.toDigraph, mkCutData] using ht
      · simpa [d, DirectedCutData.toDigraph, mkCutData] using hh
    · refine ⟨hne, Or.inr ⟨⟨e, by rw [hE]; trivial⟩, Prod.ext ?_ ?_⟩⟩
      · simpa [d, DirectedCutData.toDigraph, mkCutData] using ht
      · simpa [d, DirectedCutData.toDigraph, mkCutData] using hh
  · rintro ⟨hne, ⟨e, hep⟩ | ⟨e, hep⟩⟩
    · have heq : ∀ h : e.1 ∈ G.edgeSet, (⟨e.1, h⟩ : G.edgeSet) = e := fun _ => Subtype.ext rfl
      have ht : d.toDigraph.tail e.1 = u := by simp [d, DirectedCutData.toDigraph, mkCutData, heq, hep]
      have hh : d.toDigraph.head e.1 = v := by simp [d, DirectedCutData.toDigraph, mkCutData, heq, hep]
      exact ⟨hne, Or.inl ⟨e.1, ht, hh, hlt_of_in e.1 v hh⟩⟩
    · have heq : ∀ h : e.1 ∈ G.edgeSet, (⟨e.1, h⟩ : G.edgeSet) = e := fun _ => Subtype.ext rfl
      have ht : d.toDigraph.tail e.1 = v := by simp [d, DirectedCutData.toDigraph, mkCutData, heq, hep]
      have hh : d.toDigraph.head e.1 = u := by simp [d, DirectedCutData.toDigraph, mkCutData, heq, hep]
      exact ⟨hne, Or.inr ⟨e.1, ht, hh, hlt_of_in e.1 u hh⟩⟩

/-! ## 3. Edge-conductance specialization math lemmas -/

private theorem edge_mass_eq_volume_div {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℕ) (S : Set (Fin n)) :
    let w : Fin n → ℕ := fun v => G.inflow cap v + G.outflow cap v
    DirectedCuts.mass (DirectedCuts.normalizeWeight w) S =
      DirectedCuts.cutVolume G cap S / DirectedCuts.cutVolume G cap Set.univ := by
  classical
  intro w
  unfold DirectedCuts.cutVolume DirectedCuts.mass DirectedCuts.normalizeWeight
  simp only [Set.indicator_apply, Set.mem_univ, ↓reduceIte]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S <;> simp [hv, w]

private theorem edge_cutCost_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (hcap : ∀ e, 0 < cap e)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G (fun v => G.inflow cap v + G.outflow cap v)
      (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1)
    (X : Finset (Fin n)) :
    let w := fun v => G.inflow cap v + G.outflow cap v
    let d := mkCutData G hE w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1 hvp
    Math.cutCost d.toDigraph (d.toCapacities hd) X =
      ((Sδ : ℝ) / (U : ℝ)) * ((G.cutCapacity cap (X : Set (Fin n)) : ℕ) : ℝ) := by
  classical
  intro w d hd
  have hcV : ∀ v, (d.toCapacities hd).cV v = none := fun v => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCV]
  have hcE : ∀ e : Fin m, (d.toCapacities hd).cE e = some (((cap ⟨e, by rw [hE]; trivial⟩ * Sδ : ℕ) : ℝ) / (U : ℝ)) := fun e => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCE, Nat.ne_of_gt (hcap _), Nat.ne_of_gt hSδ]
  unfold Math.cutCost
  change ∑ v ∈ Xᶜ, (Math.vertexCutCap d.toDigraph (d.toCapacities hd) X v).toReal = _
  have hterm : ∀ v ∈ Xᶜ, (Math.vertexCutCap d.toDigraph (d.toCapacities hd) X v).toReal =
      ∑ e ∈ d.toDigraph.arcsTo X v, ((cap ⟨e, by rw [hE]; trivial⟩ * Sδ : ℕ) : ℝ) / (U : ℝ) := by
    intro v _
    unfold Math.vertexCutCap
    rw [hcV v, Math.Cap.sum_eq_some (fun e _ => by simp [hcE e])]
    simp only [Math.Cap.min, Math.Cap.toReal_some]
    refine Finset.sum_congr rfl fun e _ => by simp [hcE e]
  have hswap := d.toDigraph.sum_arcsBetween_eq_sum_arcsTo (S := X)
    (f := fun e : Fin m => ((cap ⟨e, by rw [hE]; trivial⟩ * Sδ : ℕ) : ℝ) / (U : ℝ))
  have hstep : ∑ v ∈ Xᶜ, (Math.vertexCutCap d.toDigraph (d.toCapacities hd) X v).toReal =
      ∑ e ∈ d.toDigraph.arcsBetween X Xᶜ, ((cap ⟨e, by rw [hE]; trivial⟩ * Sδ : ℕ) : ℝ) / (U : ℝ) :=
    (Finset.sum_congr rfl hterm).trans hswap.symm
  refine hstep.trans ?_
  unfold MultiDigraph.cutCapacity MultiDigraph.tail MultiDigraph.head
  rw [Nat.cast_sum, Finset.mul_sum, Math.Digraph.arcsBetween, Finset.sum_filter]
  let eqv : Fin m ≃ G.edgeSet := ⟨fun e => ⟨e, by rw [hE]; trivial⟩, fun e => e.1, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  rw [← Fintype.sum_equiv eqv _ _ (fun e => rfl)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : d.toDigraph.tail e = (G.endpoints (eqv e)).1 := by simp [d, DirectedCutData.toDigraph, mkCutData, eqv]
  have h2 : d.toDigraph.head e = (G.endpoints (eqv e)).2 := by simp [d, DirectedCutData.toDigraph, mkCutData, eqv]
  have heqv : eqv e = ⟨e, by rw [hE]; trivial⟩ := rfl
  by_cases h : (G.endpoints ⟨e, by rw [hE]; trivial⟩).1 ∈ X ∧ (G.endpoints ⟨e, by rw [hE]; trivial⟩).2 ∉ X
  · rw [if_pos (by rwa [h1, h2, heqv, Finset.mem_compl]), if_pos (by simpa only [heqv, Finset.mem_coe] using h)]
    rw [heqv]; push_cast; ring
  · rw [if_neg (by rwa [h1, h2, heqv, Finset.mem_compl]), if_neg (by simpa only [heqv, Finset.mem_coe] using h)]
    simp

private theorem edge_expansion_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (hcap : ∀ e, 0 < cap e)
    (hdeg : ∀ v, 0 < G.inflow cap v + G.outflow cap v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G (fun v => G.inflow cap v + G.outflow cap v)
      (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1)
    (X : Finset (Fin n)) :
    let w := fun v => G.inflow cap v + G.outflow cap v
    let d := mkCutData G hE w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1 hvp
    Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) X =
      ((Sδ : ℝ) * DirectedCuts.cutVolume G cap Set.univ / (U : ℝ)) *
        DirectedCuts.edgeConductance G cap (X : Set (Fin n)) := by
  intro w d hd
  have hV_pos : 0 < DirectedCuts.cutVolume G cap Set.univ := by
    have hn : 0 < n := by have := hvp.2.2.1; omega
    unfold DirectedCuts.cutVolume DirectedCuts.mass
    simp only [Set.indicator_apply, Set.mem_univ, ↓reduceIte]
    exact Finset.sum_pos (fun v _ => Nat.cast_pos.mpr (hdeg v)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold Math.expansion DirectedCuts.edgeConductance
  have hc1 := edge_cutCost_eq G hE cap hcap κ U Sδ hU hSδ hvp X
  have hc2 := edge_cutCost_eq G hE cap hcap κ U Sδ hU hSδ hvp Xᶜ
  have hm1 : (d.toMeasure hd).measure X = DirectedCuts.cutVolume G cap (X : Set (Fin n)) / DirectedCuts.cutVolume G cap Set.univ := by
    rw [(mkCutData_measure_coe G w _ _ κ U 1 hvp X).symm, measure'_decodeMeasure'_eq_mass]; exact edge_mass_eq_volume_div G cap _
  have hm2 : (d.toMeasure hd).measure Xᶜ = DirectedCuts.cutVolume G cap (X : Set (Fin n))ᶜ / DirectedCuts.cutVolume G cap Set.univ := by
    rw [(mkCutData_measure_compl_coe G w _ _ κ U 1 hvp X).symm, measure'_decodeMeasure'_eq_mass]; exact edge_mass_eq_volume_div G cap _
  have hnum : min (Math.cutCost d.toDigraph (d.toCapacities hd) X) (Math.cutCost d.toDigraph (d.toCapacities hd) Xᶜ) =
      ((Sδ : ℝ) / (U : ℝ)) *
        min ((G.cutCapacity cap (X : Set (Fin n)) : ℕ) : ℝ) ((G.cutCapacity cap (X : Set (Fin n))ᶜ : ℕ) : ℝ) := by
    have h := congrArg₂ min hc1 hc2
    rw [Finset.coe_compl, ← mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (Sδ : ℝ) / (U : ℝ))] at h
    exact h
  have hden : min ((d.toMeasure hd).measure X) ((d.toMeasure hd).measure Xᶜ) =
      min (DirectedCuts.cutVolume G cap (X : Set (Fin n))) (DirectedCuts.cutVolume G cap (X : Set (Fin n))ᶜ) /
        DirectedCuts.cutVolume G cap Set.univ := by
    have h := congrArg₂ min hm1 hm2
    rw [min_div_div_right hV_pos.le] at h
    exact h
  refine (congrArg₂ (· / ·) hnum hden).trans ?_
  set num := min ((G.cutCapacity cap (X : Set (Fin n)) : ℕ) : ℝ) ((G.cutCapacity cap (X : Set (Fin n))ᶜ : ℕ) : ℝ)
  set den := min (DirectedCuts.cutVolume G cap (X : Set (Fin n))) (DirectedCuts.cutVolume G cap (X : Set (Fin n))ᶜ)
  set V := DirectedCuts.cutVolume G cap Set.univ
  by_cases hden : den = 0
  · simp [hden]
  · field_simp [hV_pos.ne', hden, (Nat.cast_pos.mpr hU).ne']

private theorem edge_balancedExpansion_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (hcap : ∀ e, 0 < cap e)
    (hdeg : ∀ v, 0 < G.inflow cap v + G.outflow cap v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G (fun v => G.inflow cap v + G.outflow cap v)
      (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1)
    (α : ℝ) :
    let w := fun v => G.inflow cap v + G.outflow cap v
    let d := mkCutData G hE w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1 hvp
    Math.balancedExpansion α d.toDigraph (d.toMeasure hd) (d.toCapacities hd) =
      ((Sδ : ℝ) * DirectedCuts.cutVolume G cap Set.univ / (U : ℝ)) *
        balancedEdgeConductance' G cap α := by
  classical
  intro w d hd
  have hV_pos : 0 < DirectedCuts.cutVolume G cap Set.univ := by
    have hn : 0 < n := by have := hvp.2.2.1; omega
    unfold DirectedCuts.cutVolume DirectedCuts.mass
    simp only [Set.indicator_apply, Set.mem_univ, ↓reduceIte]
    exact Finset.sum_pos (fun v _ => Nat.cast_pos.mpr (hdeg v)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set lam := (Sδ : ℝ) * DirectedCuts.cutVolume G cap Set.univ / (U : ℝ)
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  unfold Math.balancedExpansion balancedEdgeConductance'
  change sInf {r : ℝ | ∃ S : Finset (Fin n),
        α ≤ (d.toMeasure hd).measure S ∧ α ≤ (d.toMeasure hd).measure Sᶜ ∧
        r = Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) S} = _
  have hset :
      {r : ℝ | ∃ S : Finset (Fin n),
        α ≤ (d.toMeasure hd).measure S ∧ α ≤ (d.toMeasure hd).measure Sᶜ ∧
        r = Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) S} =
      lam • {x : ℝ | ∃ S : Set (Fin n),
        α * DirectedCuts.cutVolume G cap Set.univ ≤ min (DirectedCuts.cutVolume G cap S) (DirectedCuts.cutVolume G cap Sᶜ) ∧
        DirectedCuts.edgeConductance G cap S = x} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨S, h1, h2, rfl⟩
      have hm1 : (d.toMeasure hd).measure S = DirectedCuts.cutVolume G cap (S : Set (Fin n)) / DirectedCuts.cutVolume G cap Set.univ := by
        rw [(mkCutData_measure_coe G w _ _ κ U 1 hvp S).symm, measure'_decodeMeasure'_eq_mass]; exact edge_mass_eq_volume_div G cap _
      have hm2 : (d.toMeasure hd).measure Sᶜ = DirectedCuts.cutVolume G cap (S : Set (Fin n))ᶜ / DirectedCuts.cutVolume G cap Set.univ := by
        rw [(mkCutData_measure_compl_coe G w _ _ κ U 1 hvp S).symm, measure'_decodeMeasure'_eq_mass]; exact edge_mass_eq_volume_div G cap _
      rw [hm1, le_div_iff₀ hV_pos] at h1
      rw [hm2, le_div_iff₀ hV_pos] at h2
      refine ⟨DirectedCuts.edgeConductance G cap (S : Set (Fin n)),
        ⟨(S : Set (Fin n)), le_min h1 h2, rfl⟩,
        (edge_expansion_eq G hE cap hcap hdeg κ U Sδ hU hSδ hvp S).symm⟩
    · rintro ⟨_, ⟨S, hbal, rfl⟩, rfl⟩
      let Sf : Finset (Fin n) := S.toFinset
      have hSf : (Sf : Set (Fin n)) = S := by ext v; simp [Sf]
      have hm1 : (d.toMeasure hd).measure Sf = DirectedCuts.cutVolume G cap S / DirectedCuts.cutVolume G cap Set.univ := by
        rw [(mkCutData_measure_coe G w _ _ κ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]; exact edge_mass_eq_volume_div G cap _
      have hm2 : (d.toMeasure hd).measure Sfᶜ = DirectedCuts.cutVolume G cap Sᶜ / DirectedCuts.cutVolume G cap Set.univ := by
        rw [(mkCutData_measure_compl_coe G w _ _ κ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]; exact edge_mass_eq_volume_div G cap _
      refine ⟨Sf, hm1 ▸ (le_div_iff₀ hV_pos).mpr (hbal.trans (min_le_left _ _)),
        hm2 ▸ (le_div_iff₀ hV_pos).mpr (hbal.trans (min_le_right _ _)), ?_⟩
      rw [edge_expansion_eq G hE cap hcap hdeg κ U Sδ hU hSδ hvp Sf, hSf]
  rw [hset, Real.sInf_smul_of_nonneg hlam_nn, smul_eq_mul]

private theorem edge_capRatioMax_le {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (hcap : ∀ e, 0 < cap e)
    (hdeg : ∀ v, 0 < G.inflow cap v + G.outflow cap v)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ) (hU : 0 < U) (hSδ : 0 < Sδ)
    (hvp : ValidCutProp G (fun v => G.inflow cap v + G.outflow cap v)
      (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1) :
    let w := fun v => G.inflow cap v + G.outflow cap v
    let d := mkCutData G hE w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1 hvp
    Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) ≤
      (Sδ : ℝ) * DirectedCuts.cutVolume G cap Set.univ / (U : ℝ) := by
  classical
  intro w d hd
  have hV_eq : DirectedCuts.cutVolume G cap Set.univ = ∑ u : Fin n, (w u : ℝ) := by
    unfold DirectedCuts.cutVolume DirectedCuts.mass; simp [w]
  have hV_pos : 0 < DirectedCuts.cutVolume G cap Set.univ := by
    have hn : 0 < n := by have := hvp.2.2.1; omega
    rw [hV_eq]; exact Finset.sum_pos (fun v _ => Nat.cast_pos.mpr (hdeg v)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hcV : ∀ v, (d.toCapacities hd).cV v = none := fun v => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCV]
  have hcE : ∀ e : Fin m, (d.toCapacities hd).cE e = some (((cap ⟨e, by rw [hE]; trivial⟩ * Sδ : ℕ) : ℝ) / (U : ℝ)) := fun e => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCE, Nat.ne_of_gt (hcap _), Nat.ne_of_gt hSδ]
  unfold Math.capRatioMax
  refine Finset.sup'_le _ _ fun v _ => ?_
  have hb_eq : Math.bCap d.toDigraph (d.toCapacities hd) v = ((Sδ : ℝ) / (U : ℝ)) * ((G.inflow cap v : ℕ) : ℝ) := by
    unfold Math.bCap
    rw [hcV v, Math.Cap.sum_eq_some (fun e _ => by simp [hcE e])]
    simp only [Math.Cap.min, Math.Cap.toReal_some]
    unfold MultiDigraph.inflow MultiDigraph.head
    rw [Nat.cast_sum, Finset.mul_sum, Math.Digraph.inArcs, Finset.sum_filter]
    let eqv : Fin m ≃ G.edgeSet := ⟨fun e => ⟨e, by rw [hE]; trivial⟩, fun e => e.1, fun _ => rfl, fun _ => Subtype.ext rfl⟩
    rw [← Fintype.sum_equiv eqv _ _ (fun e => rfl)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h2 : d.toDigraph.head e = (G.endpoints (eqv e)).2 := by simp [d, DirectedCutData.toDigraph, mkCutData, eqv]
    have heqv : eqv e = ⟨e, by rw [hE]; trivial⟩ := rfl
    by_cases h : (G.endpoints (eqv e)).2 = v
    · rw [if_pos (by rwa [h2]), if_pos h, hcE e, Math.Cap.toReal_some, heqv]
      push_cast; ring
    · rw [if_neg (by rwa [h2]), if_neg h]; simp
  have hπ_eq : (d.toMeasure hd) v = (w v : ℝ) / DirectedCuts.cutVolume G cap Set.univ := by
    rw [hV_eq]; exact congrFun (mkCutData_measure_eq G w _ _ κ U 1 hvp) v
  have hπ_pos : 0 < (d.toMeasure hd) v := (d.toMeasure hd).pos v
  rw [div_le_iff₀ hπ_pos, hb_eq, hπ_eq]
  have hle_w : ((G.inflow cap v : ℕ) : ℝ) ≤ (w v : ℝ) := by
    dsimp only [w]; exact_mod_cast Nat.le_add_right (G.inflow cap v) (G.outflow cap v)
  have h1 : ((Sδ : ℝ) * DirectedCuts.cutVolume G cap Set.univ / (U : ℝ)) * ((w v : ℝ) / DirectedCuts.cutVolume G cap Set.univ) =
      ((Sδ : ℝ) / (U : ℝ)) * (w v : ℝ) := by
    field_simp [hV_pos.ne', (Nat.cast_pos.mpr hU).ne']
  rw [h1]
  exact mul_le_mul_of_nonneg_left hle_w (by positivity)

private theorem edge_shadowGraph_eq_bot {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ)
    (κ : Option (ℕ × ℕ)) (U Sδ : ℕ)
    (hvp : ValidCutProp G (fun v => G.inflow cap v + G.outflow cap v)
      (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1) :
    let w := fun v => G.inflow cap v + G.outflow cap v
    let d := mkCutData G hE w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1
    let hd := mkCutData_valid G w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e)) κ U 1 hvp
    Math.shadowGraph d.toDigraph (d.toCapacities hd) = ⊥ := by
  intro w d hd
  have hcV : ∀ v, (d.toCapacities hd).cV v = none := fun v => by
    simp [d, DirectedCutData.toCapacities, DirectedCutData.toSpectralData,
      DirectedSpectralData.toCapacities, mkCutData, scaledCV]
  ext u v
  simp only [Math.shadowGraph, SimpleGraph.bot_adj, iff_false]
  rintro ⟨_, ⟨e, _, _, hlt⟩ | ⟨e, _, _, hlt⟩⟩ <;> simp [Math.bottleneckSet, hcV, Math.Cap.lt] at hlt

/-! ## 4. Top-level bridge 1: `vertexExpansionBridge` -/

set_option maxHeartbeats 800000 in
theorem vertexExpansionBridge
    (spec : ℝ → ℝ → IOSpec VertexInput (Σ n, Set (Fin n)))
    (hspec : ∀ C β x output,
      (let ⟨n, _, G, w, α, δ⟩ := x
       G.IsFull → 2 ≤ n → (∀ v, 0 < w v) → 0 < α → α ≤ 1 / 2 → 0 < δ → δ ≤ 1 →
       (∃ T : Set (Fin n),
         (α : ℝ) ≤ min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) T)
           (DirectedCuts.mass (DirectedCuts.normalizeWeight w) Tᶜ)) →
       ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
         let π := DirectedCuts.normalizeWeight w
         β * (α : ℝ) ≤ min (DirectedCuts.mass π S) (DirectedCuts.mass π Sᶜ) ∧
         ∀ T : Set (Fin n), (α : ℝ) ≤ min (DirectedCuts.mass π T) (DirectedCuts.mass π Tᶜ) →
           DirectedCuts.vertexExpansion G π S ≤
             C * Real.sqrt (DirectedCuts.vertexExpansion G π T *
               DirectedCuts.ballEntropy π G.underlying) + C * (δ : ℝ)) →
      (spec C β).valid x output) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ c : ℕ, ∃ K b : ℕ,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C β)
        (fun ⟨n, m, _, w, α, δ⟩ =>
          let U := max (⨆ v, w v) (max α.den δ.den)
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b
            successProb := 1 - 1 / (n + m + U + 2 : ℝ) ^ c }) := by
  classical
  refine ⟨4 * cutExpansionConst, 1 / cutBalanceConst, by norm_num [cutExpansionConst],
    by norm_num [cutBalanceConst], fun a => ?_⟩
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hle, hfail, hsol, hhalt⟩ :=
    Word.tDirectedSpectralCut_vs_balancedExpansion_thm a
  let certP := Certificate.prependList cert
  let r : VertexInput → ℕ := fun x => nativeCutBitsOf bits (toNativeVertex x)
  let innerIn : VertexInput → List ℕ × List ℕ :=
    fun x => (nativeCutMetaOf (toNativeVertex x), nativeCutInnerInOf (toNativeVertex x))
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × BlockConvexFlow.Word.Output := fun z => (z.1.1, run (z.1.2, z.2))
  obtain ⟨Cout, dout, hOutP⟩ := cert_output_poly certP
  obtain ⟨Cpre, dpre, hPreP⟩ := WPreVertex_poly bits
  have hMetIn : ∀ x (b : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
        (Cpre + 2 * (100 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x b
    obtain ⟨st, k, hex, hk, _, hout⟩ := preVertexProg_exec bits x
    have hPreOut := hex.outStream_le
    have hPreVal : ∀ v ∈ st.outStream, v < WPreVertex bits x := hex.outputBound (by simp)
    rw [hout] at hPreOut hPreVal
    have hEncPre : Code.encode (Value := ℕ) (r x, innerIn x) = [r x] ++ Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ k := by
      rw [hEncPre, List.length_append, List.length_singleton] at hPreOut
      simp only [List.length_nil, Nat.zero_add] at hPreOut; omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v < WPreVertex bits x := fun v hv =>
      hPreVal v (by rw [hEncPre]; exact List.mem_append_right _ hv)
    have hRlt : r x < WPreVertex bits x := hPreVal (r x) (by rw [hEncPre]; simp)
    have hWle := hPreP x
    have hlog_le : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ _; have := Nat.log_le_self 2 (inputMetric x); omega
    have hlen_le := length_le_inputMetric x
    have hk_le : k ≤ 2 * (100 + 12 * bits.degree) * (inputMetric x + 2) := by
      have : (Code.encode (Value := ℕ) x).length +
          (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2) := by
        split_ifs <;> omega
      exact hk.trans (by
        calc (100 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
              (if r x = 0 then 0 else TDMachine.logInputSize x) + 1)
            ≤ (100 + 12 * bits.degree) * (2 * (inputMetric x + 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * (100 + 12 * bits.degree) * (inputMetric x + 2) := by ring)
    have hpow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hlin1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hW1 : WPreVertex bits x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
      hWle.trans (Nat.mul_le_mul_left Cpre hpow1)
    have hk1 : k ≤ 2 * (100 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) :=
      hk_le.trans (Nat.mul_le_mul_left _ hlin1)
    have hdist : (Cpre + 2 * (100 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) =
        Cpre * (inputMetric x + 2) ^ (dpre + 1) +
        2 * (100 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) +
        4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val)).length ≤ _
      rw [List.length_append, code_list_nat]; simp only [List.length_cons, List.length_ofFn]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val) at hv
      rw [List.mem_append, code_list_nat] at hv
      rcases hv with hv | hv
      · exact (hInVal v hv).le.trans (by omega)
      · simp only [List.mem_cons, List.length_ofFn, List.mem_ofFn] at hv
        rcases hv with rfl | ⟨i, rfl⟩
        · omega
        · have := (b i).isLt; omega
  let C1 := Cpre + 2 * (100 + 12 * bits.degree) + 4
  let d1 := dpre + 1
  let BIn : VertexInput → ℕ := fun x => C1 * (inputMetric x + 2) ^ d1
  let WPost : VertexInput → ℕ := fun x => 2 * (Cout * (BIn x + 2) ^ dout) + 40
  have hPostPoly : ∃ C d : ℕ, ∀ x : VertexInput, WPreVertex bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    refine ⟨2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50, max dpre (d1 * dout), fun x => ?_⟩
    have hpow1 : 1 ≤ (inputMetric x + 2) ^ d1 := Nat.pow_pos (by omega)
    have hB2 : BIn x + 2 ≤ (C1 + 2) * (inputMetric x + 2) ^ d1 := by
      dsimp only [BIn, C1, d1]
      calc C1 * (inputMetric x + 2) ^ d1 + 2
          ≤ C1 * (inputMetric x + 2) ^ d1 + 2 * (inputMetric x + 2) ^ d1 :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hpow1) _
        _ = (C1 + 2) * (inputMetric x + 2) ^ d1 := by ring
    have hW1 : Cout * (BIn x + 2) ^ dout ≤ Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by
      calc Cout * (BIn x + 2) ^ dout
          ≤ Cout * ((C1 + 2) * (inputMetric x + 2) ^ d1) ^ dout :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB2 dout)
        _ = Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by rw [mul_pow, ← pow_mul, mul_assoc]
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ (d1 * dout) ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) := Nat.pow_pos (by omega)
    have h1 := (hPreP x).trans (Nat.mul_le_mul_left Cpre hp1)
    have h2 := hW1.trans (Nat.mul_le_mul_left (Cout * (C1 + 2) ^ dout) hp2)
    have hr_le_W : r x ≤ WPreVertex bits x := by
      obtain ⟨st, _, hex, _, _, hout⟩ := preVertexProg_exec bits x
      have hlt := hex.outputBound (by simp) (r x) (by rw [hout]; change r x ∈ [r x] ++ _; simp)
      omega
    have hR : (2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50) * (inputMetric x + 2) ^ max dpre (d1 * dout) =
        2 * (Cpre * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        2 * (Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        50 * (inputMetric x + 2) ^ max dpre (d1 * dout) := by ring
    dsimp only [WPost]; omega
  let cInv := solBudget (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections, [])
  let solTime : VertexInput → ℕ :=
    fun x => time.eval (nativeCutInputOf (toNativeVertex x)) + cInv + 16 * (nativeCutMetaOf (toNativeVertex x)).length + 32
  have hSolTime : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime x := by
    intro x b
    dsimp only [innerIn, solTime]
    by_cases hval : isValidNativeCut (toNativeVertex x) = true
    · have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeVertex x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨nativeCutInputOf (toNativeVertex x), fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      have h1 := hhalt t; dsimp only [t] at h1; rw [← hbits_eq] at h1
      have h2 : solBudget (nativeCutInnerInOf (toNativeVertex x), List.ofFn fun i : Fin (r x) => (b i).val) ≤
          time.eval (nativeCutInputOf (toNativeVertex x)) := h1
      omega
    · have hr0 : r x = 0 := by unfold r nativeCutBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : nativeCutInnerInOf (toNativeVertex x) = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold nativeCutInnerInOf nativeCutInputOf; rw [dif_neg hval]
      rw [hin0, hbl]; dsimp only [cInv]; omega
  let dTot := max (max time.degree bits.degree) 1
  let K0 : ℕ := (time.factor + bits.factor + 1) * 18 ^ dTot +
    time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 200
  let budget : VertexInput → ℕ := fun x =>
    K0 * (x.1 + x.2.1 + 1) * (Nat.log 2 (x.1 + x.2.1 + vertexM x + 2) + 1) ^ dTot
  have hbudget : ∀ x : VertexInput,
      solTime x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    intro x
    rcases x with ⟨n, m, G, w, α, δ⟩
    set x : VertexInput := ⟨n, m, G, w, α, δ⟩
    set M := vertexM x
    have hlen_x := code_vertexInput_length_le x
    have hmeta_len : (nativeCutMetaOf (toNativeVertex x)).length = 2 := by unfold nativeCutMetaOf; split_ifs <;> rfl
    have hpow_pos : 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hsz_ge1 : 1 ≤ n + m + 1 := by omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤
        20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
      have h1 : (Code.encode (Value := ℕ) x).length ≤ 20 * (n + m + 1) := by dsimp only [x] at hlen_x ⊢; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    by_cases hval : isValidNativeCut (toNativeVertex x) = true
    · have hNV : NativeValidCut G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ := by
        simpa [isValidNativeCut, toNativeVertex, x] using hval
      set U := nativeU 1 G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ
      have hU_le : U ≤ 2 * M + 2 := nativeU_vertex_le x hval
      have hdata : (nativeCutInputOf (toNativeVertex x)).1 =
          mkCutData G hNV.2.1 w (scaledCV δ.den fun v => some (w v)) (scaledCE δ.den fun _ => none)
            (kappaToNatPair (alphaKappa α)) U 1 := by
        unfold nativeCutInputOf; rw [dif_pos hval]; rfl
      have hR_le : PublicInput.R (nativeCutInputOf (toNativeVertex x)) ≤ 6 * (n + m + M + 2) := by
        change (nativeCutInputOf (toNativeVertex x)).1.R ≤ _; rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]; omega
      have hlogS_le : BlockConvexFlow.Word.logScale (nativeCutInputOf (toNativeVertex x)) ≤
          18 * (Nat.log 2 (n + m + M + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + m + M + 2 < 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hRpow : PublicInput.R (nativeCutInputOf (toNativeVertex x)) ≤ 2 ^ (Nat.log 2 (n + m + M + 2) + 4) := by
          calc PublicInput.R (nativeCutInputOf (toNativeVertex x)) ≤ 6 * (n + m + M + 2) := hR_le
            _ ≤ 8 * 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := by omega
            _ = 2 ^ (Nat.log 2 (n + m + M + 2) + 4) := by
                rw [show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
        have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
        omega
      have hsz_eq : PublicInput.size (nativeCutInputOf (toNativeVertex x)) = n + m + 1 := by
        change (nativeCutInputOf (toNativeVertex x)).1.n + (nativeCutInputOf (toNativeVertex x)).1.m + 1 = _; rw [hdata]; rfl
      have heval_le : ∀ (B : Budget), B.degree ≤ dTot →
          B.eval (nativeCutInputOf (toNativeVertex x)) ≤
            B.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        intro B hBd
        unfold Budget.eval; rw [hsz_eq]
        have hpowB : (BlockConvexFlow.Word.logScale (nativeCutInputOf (toNativeVertex x))) ^ B.degree ≤
            18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ B.degree := Nat.pow_le_pow_left hlogS_le _
            _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ dTot := Nat.pow_le_pow_right (by omega) hBd
            _ = 18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_pow _ _ _
        calc B.factor * (n + m + 1) * (BlockConvexFlow.Word.logScale (nativeCutInputOf (toNativeVertex x))) ^ B.degree
            ≤ B.factor * (n + m + 1) * (18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) :=
              Nat.mul_le_mul_left _ hpowB
          _ = B.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by ring
      have htime_b := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
      have hbits_b := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
      have hr_le : r x ≤ bits.eval (nativeCutInputOf (toNativeVertex x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      have hmet_x : inputMetric x ≤ 8 * (n + m + M + 2) ^ 2 := by
        have h1 := validVertex_inputMetric_le x hval
        have h3 : 3 ≤ n + m + M + 2 := by have := hNV.2.2.1; omega
        have h2 : 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) ^ 2 := by
          calc 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) * (n + m + M + 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 8 * (n + m + M + 2) ^ 2 := by ring
        exact h1.trans h2
      have hlogIn_le := logInputSize_le_of_sq x (n + m + M + 2) (by omega) hmet_x
      have hlogIn_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) ≤
          6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have hlin : Nat.log 2 (n + m + M + 2) + 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + M + 2) + 1 by omega)
            (show 1 ≤ dTot by omega)
        have h1 : 6 * (Nat.log 2 (n + m + M + 2) + 1) ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc 6 * (Nat.log 2 (n + m + M + 2) + 1)
              ≤ 6 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_le_mul_left 6 hlin
            _ ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left _ hsz_ge1)
        split_ifs <;> omega
      have hconst_b : cInv + 16 * (nativeCutMetaOf (toNativeVertex x)).length + 33 ≤
          (cInv + 150) * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (nativeCutMetaOf (toNativeVertex x)).length + 33 ≤ cInv + 150 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          time.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          bits.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (18 ^ dTot + time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput)) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (cInv + 150) * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          24 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, M]; ring
      dsimp only [solTime]; omega
    · have hr0 : r x = 0 := by unfold r nativeCutBitsOf; rw [if_neg hval]
      have hxi0 : nativeCutInputOf (toNativeVertex x) = ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ := by
        apply Subtype.ext; unfold nativeCutInputOf; rw [dif_neg hval]
      dsimp only [solTime]; rw [hr0, hxi0]; simp only [↓reduceIte, Nat.add_zero]
      have hconst_b : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
          cInv + 16 * (nativeCutMetaOf (toNativeVertex x)).length + 33 ≤
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
            cInv + 16 * (nativeCutMetaOf (toNativeVertex x)).length + 33 ≤
            time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          (time.factor + bits.factor + 1) * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          30 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, M]; ring
      omega
  let badPub : ∀ x : VertexInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidNativeCut (toNativeVertex x) = true then
      have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeVertex x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      badSol ⟨nativeCutInputOf (toNativeVertex x), fun i => b (i.cast hr_eq.symm)⟩
    else False
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preVertexProg bits) (post := postCutProg)
    (preVertexProg_wf bits) postCutProg_wf
    r innerIn fSol postCutOut
    (WPreVertex bits)
    (fun x => (100 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (100 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 200) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preVertexProg_exec bits x)
    certP
    WPost 25
    (fun _ => by dsimp only [WPost]; omega)
    (fun x b => by
      have hmet := hMetIn x b
      have hout := hOutP (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)
      have hWlt : 2 * inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) + 20 < WPost x := by
        have h1 : inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            Cout * (BIn x + 2) ^ dout :=
          hout.trans (Nat.mul_le_mul_left Cout (Nat.pow_le_pow_left (Nat.add_le_add_right hmet 2) dout))
        dsimp only [WPost]; omega
      by_cases hval : isValidNativeCut (toNativeVertex x) = true
      · have hm : nativeCutMetaOf (toNativeVertex x) = [1, x.1] := by unfold nativeCutMetaOf; rw [if_pos hval]; rfl
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 1) (n := x.1) (Or.inr rfl)
            (run (nativeCutInnerInOf (toNativeVertex x), List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt)
      · have hm : nativeCutMetaOf (toNativeVertex x) = [0, 0] := by unfold nativeCutMetaOf; rw [if_neg hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 0) (n := 0) (Or.inl rfl)
            (run (nativeCutInnerInOf (toNativeVertex x), List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt))
    hPostPoly solTime hSolTime budget hbudget
    (spec (4 * cutExpansionConst) (1 / cutBalanceConst))
    (fun x => 1 / ((x.1 + x.2.1 + vertexM x + 2 : ℚ)) ^ a)
    badPub
    (by
      rintro ⟨n, m, G, w, α, δ⟩ b hnb
      apply hspec
      intro hFull hn2 hw hα0 hαhalf hδ0 hδ1 hbal_ex
      let x : VertexInput := ⟨n, m, G, w, α, δ⟩
      have hα_ok : 0 < α ∧ α ≤ 1 / 2 := ⟨hα0, hαhalf⟩
      have hαinv_ge1 : (1 : ℚ) ≤ α⁻¹ := by
        have h2 : (2 : ℚ) ≤ α⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hα0]; simpa using hαhalf
        linarith
      have hNV : NativeValidCut G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ := by
        refine ⟨hFull.1, hFull.2, hn2, hw, (fun v k h => by cases h; exact hw v),
          (fun _ _ h => nomatch h), (fun _ => Or.inr rfl), ?_, hδ0, hδ1⟩
        intro q hq
        have hq' : q = α⁻¹ := by unfold alphaKappa at hq; rw [if_pos hα_ok] at hq; exact (Option.some.inj hq).symm
        subst hq'
        exact ⟨hαinv_ge1, balanced_cut_implies_kappa_feasible (by omega) hw hα0 hbal_ex⟩
      have hval : isValidNativeCut (toNativeVertex x) = true := by simpa [isValidNativeCut, toNativeVertex, x] using hNV
      have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeVertex x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      set U := nativeU 1 G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ
      set Sδ := δ.den
      have hSδ_pos : 0 < Sδ := δ.den_pos
      have hvp := nativeValidCut_to_validCutProp (eden := 1) G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ hNV
      have hU_pos : 0 < U := by dsimp only [U, nativeU]; omega
      set d := mkCutData G hFull.2 w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none)
          (kappaToNatPair (alphaKappa α)) U 1
      set hd := mkCutData_valid G w (scaledCV Sδ fun v => some (w v)) (scaledCE Sδ fun _ => none)
          (kappaToNatPair (alphaKappa α)) U 1 hvp
      have hdata : (nativeCutInputOf (toNativeVertex x)).1 = d := by
        unfold nativeCutInputOf; rw [dif_pos hval]; rfl
      have hxi : nativeCutInputOf (toNativeVertex x) = ⟨d, hd⟩ := Subtype.ext hdata
      have hr_eq' : r x = bits.eval (⟨d, hd⟩ : DirectedCutInput) := hr_eq.trans (congrArg bits.eval hxi)
      let t0 : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨nativeCutInputOf (toNativeVertex x), fun i => b (i.cast hr_eq.symm)⟩
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨⟨d, hd⟩, fun i => b (i.cast hr_eq'.symm)⟩
      have ht_eq : t0 = t := trial_eq_of_input_eq hxi fun i => congrArg b (Fin.ext rfl)
      have hnb0 : ¬ badSol t0 := by simpa [badPub, hval, t0, x] using hnb
      have hnb' : ¬ badSol t := ht_eq ▸ hnb0
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq', t]); intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, t]
        exact congrArg Fin.val (congrArg b (Fin.ext rfl))
      obtain ⟨_, hacc, hvs⟩ := hsol t hnb'
      dsimp only [t] at hacc hvs; rw [← hbits_eq] at hacc hvs
      set y := run (nativeCutInnerInOf (toNativeVertex x), List.ofFn fun i : Fin (r x) => (b i).val)
      have hy_def : run (Code.encode (PublicInput.encode (⟨d, hd⟩ : DirectedCutInput)),
          List.ofFn fun i : Fin (r x) => (b i).val) = y := by
        change run (Code.encode (PublicInput.encode (⟨d, hd⟩ : DirectedCutInput)), _) =
          run (Code.encode (PublicInput.encode (nativeCutInputOf (toNativeVertex x))), _)
        rw [hxi]
      rw [hy_def] at hacc hvs
      have hflen : y.2.2.1.length = n := hacc.1
      have hm : nativeCutMetaOf (toNativeVertex x) = [1, n] := by unfold nativeCutMetaOf; rw [if_pos hval]; rfl
      have hout : postCutOut (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) =
          ⟨n, (Output.cutSet (n := n) y : Set (Fin n))⟩ := by
        change postCutOut (nativeCutMetaOf (toNativeVertex x), y) = _
        rw [hm]; unfold postCutOut Output.cutSet
        rcases hy : y with ⟨_, _, flows, _⟩
        rw [hy] at hflen
        simp only [hflen, ↓reduceIte]
        ext1; · rfl
        simp only [heq_eq_eq]; ext v; simp [Finset.mem_filter]
      have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
      have hkap_ne : d.kappaNum ≠ 0 := by
        have : d.kappaNum = α.den := by
          dsimp only [d, mkCutData, kappaToNatPair]; unfold alphaKappa
          rw [if_pos hα_ok]; exact (rat_inv_num_den hα0).1
        rw [this]; exact Nat.ne_of_gt α.den_pos
      have hkap_eq : d.κ = 1 / (α : ℝ) := by
        have hkn : d.kappaNum = α.den := by
          dsimp only [d, mkCutData, kappaToNatPair]; unfold alphaKappa
          rw [if_pos hα_ok]; exact (rat_inv_num_den hα0).1
        have hkd : d.kappaDen = α.num.natAbs := by
          dsimp only [d, mkCutData, kappaToNatPair]; unfold alphaKappa
          rw [if_pos hα_ok]; exact (rat_inv_num_den hα0).2
        unfold DirectedCutData.κ; rw [hkn, hkd, rat_cast_eq_natAbs_div hα0, one_div_div]
      have hT_fin : ∃ S₀ : Finset (Fin n),
          (α : ℝ) ≤ (d.toMeasure hd).measure S₀ ∧ (α : ℝ) ≤ (d.toMeasure hd).measure S₀ᶜ := by
        obtain ⟨T, hT⟩ := hbal_ex
        let Sf : Finset (Fin n) := T.toFinset
        have hSf : (Sf : Set (Fin n)) = T := by ext v; simp [Sf]
        have hm1 : (d.toMeasure hd).measure Sf = DirectedCuts.mass (DirectedCuts.normalizeWeight w) T := by
          rw [(mkCutData_measure_coe G w _ _ _ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]
        have hm2 : (d.toMeasure hd).measure Sfᶜ = DirectedCuts.mass (DirectedCuts.normalizeWeight w) Tᶜ := by
          rw [(mkCutData_measure_compl_coe G w _ _ _ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]
        exact ⟨Sf, hm1 ▸ (hT.trans (min_le_left _ _)), hm2 ▸ (hT.trans (min_le_right _ _))⟩
      obtain ⟨hbal_cut, hexp_cut⟩ := hvs hαR hkap_ne hkap_eq hT_fin
      refine ⟨(Output.cutSet (n := n) y : Set (Fin n)), hout, ?_, ?_⟩
      · have hm1 : (d.toMeasure hd).measure (Output.cutSet y) =
            DirectedCuts.mass (DirectedCuts.normalizeWeight w) (Output.cutSet (n := n) y : Set (Fin n)) :=
          (mkCutData_measure_coe G w _ _ _ U 1 hvp (Output.cutSet y)).symm.trans (measure'_decodeMeasure'_eq_mass w _)
        have hm2 : (d.toMeasure hd).measure (Output.cutSet y)ᶜ =
            DirectedCuts.mass (DirectedCuts.normalizeWeight w) (Output.cutSet (n := n) y : Set (Fin n))ᶜ :=
          (mkCutData_measure_compl_coe G w _ _ _ U 1 hvp (Output.cutSet y)).symm.trans (measure'_decodeMeasure'_eq_mass w _)
        rw [hm1, hm2] at hbal_cut
        have hdiv : (1 / cutBalanceConst) * (α : ℝ) = (α : ℝ) / cutBalanceConst := by ring
        rw [hdiv]; exact hbal_cut
      · set W : ℝ := ∑ u : Fin n, (w u : ℝ)
        set lam : ℝ := (Sδ : ℝ) * W / (U : ℝ)
        have hW_ge1 : (1 : ℝ) ≤ W := by
          have h0 : (1 : ℝ) ≤ (w ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hw ⟨0, by omega⟩
          exact h0.trans (Finset.single_le_sum (fun u _ => Nat.cast_nonneg (w u)) (Finset.mem_univ _))
        have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
        have hexp_eq := vertex_expansion_eq G hFull.2 w hw (kappaToNatPair (alphaKappa α)) U Sδ hU_pos hSδ_pos hvp (Output.cutSet y)
        have hbal_eq := vertex_balancedExpansion_eq G hFull.2 w hw (kappaToNatPair (alphaKappa α)) U Sδ hU_pos hSδ_pos hvp (α : ℝ)
        have hcap_le := vertex_capRatioMax_le G hFull.2 w hw (kappaToNatPair (alphaKappa α)) U Sδ hU_pos hSδ_pos hvp
        have hshad_eq := vertex_shadowGraph_eq G hFull.2 w hw (kappaToNatPair (alphaKappa α)) U Sδ hSδ_pos hvp
        have hbe_le : Math.ballEntropyProfile (d.toMeasure hd) G.underlying ≤
            2 * DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying := by
          have h1 := ballEntropyProfile'_eq (d.toMeasure hd) G.underlying
          have h2 : (d.toMeasure hd).weight = DirectedCuts.normalizeWeight w :=
            mkCutData_measure_eq G w _ _ _ U 1 hvp
          rw [← h1, h2]
          exact ballEntropyProfile'_le_two_mul_comb (normalizeWeight_pos hw) G.underlying
        have hbal_nn_mem : ∀ v ∈ {v : ℝ | ∃ S : Set (Fin n),
            (α : ℝ) ≤ min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) S)
              (DirectedCuts.mass (DirectedCuts.normalizeWeight w) Sᶜ) ∧
            DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) S = v}, 0 ≤ v := by
          rintro _ ⟨T, _, rfl⟩
          unfold DirectedCuts.vertexExpansion DirectedCuts.mass
          simp only [Set.indicator_apply]
          have hπ_nn : ∀ v, 0 ≤ DirectedCuts.normalizeWeight w v := fun v => (normalizeWeight_pos hw v).le
          exact div_nonneg (le_min (Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hπ_nn v; exact le_rfl])
            (Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hπ_nn v; exact le_rfl]))
            (le_min (Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hπ_nn v; exact le_rfl])
              (Finset.sum_nonneg fun v _ => by split_ifs <;> [exact hπ_nn v; exact le_rfl]))
        have hbal_bdd : BddBelow {v : ℝ | ∃ S : Set (Fin n),
            (α : ℝ) ≤ min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) S)
              (DirectedCuts.mass (DirectedCuts.normalizeWeight w) Sᶜ) ∧
            DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) S = v} :=
          ⟨0, hbal_nn_mem⟩
        have hbal_nn : 0 ≤ balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) :=
          Real.sInf_nonneg hbal_nn_mem
        have hbe_nn : 0 ≤ DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying :=
          ballEntropy_comb_nonneg (normalizeWeight_pos hw) G.underlying
        have hbe_prof_nn : 0 ≤ Math.ballEntropyProfile (d.toMeasure hd) G.underlying :=
          le_trans (by norm_num) (Math.one_lt_ballEntropyProfile (d.toMeasure hd) G.underlying).le
        have hrad_le : Math.balancedExpansion (α : ℝ) d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.ballEntropyProfile (d.toMeasure hd) (Math.shadowGraph d.toDigraph (d.toCapacities hd)) ≤
            (2 * lam) ^ 2 * (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) := by
          rw [hbal_eq, hshad_eq]
          have h1 : lam * balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.ballEntropyProfile (d.toMeasure hd) G.underlying ≤
              lam * balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              lam * (2 * DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) := by
            have hA : lam * balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
                Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) ≤
                lam * balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) * lam :=
              mul_le_mul_of_nonneg_left hcap_le (mul_nonneg hlam_pos.le hbal_nn)
            exact mul_le_mul hA hbe_le hbe_prof_nn (mul_nonneg (mul_nonneg hlam_pos.le hbal_nn) hlam_pos.le)
          have h2 : lam * balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              lam * (2 * DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) =
              2 * lam ^ 2 * (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
                DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) := by ring
          rw [h2] at h1
          have hnn : 0 ≤ lam ^ 2 * (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) :=
            mul_nonneg (sq_nonneg lam) (mul_nonneg hbal_nn hbe_nn)
          nlinarith
        have hsqrt_le : Real.sqrt (Math.balancedExpansion (α : ℝ) d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.ballEntropyProfile (d.toMeasure hd) (Math.shadowGraph d.toDigraph (d.toCapacities hd))) ≤
            2 * lam * Real.sqrt (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) := by
          calc Real.sqrt _ ≤ Real.sqrt ((2 * lam) ^ 2 *
                (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
                  DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying)) := Real.sqrt_le_sqrt hrad_le
            _ = Real.sqrt ((2 * lam) ^ 2) * Real.sqrt _ := Real.sqrt_mul (sq_nonneg _) _
            _ = 2 * lam * Real.sqrt _ := by rw [Real.sqrt_sq (by positivity)]
        have hδ_le : d.δ ≤ lam * (δ : ℝ) := by
          have hd_eq : d.δ = (1 : ℝ) / (U : ℝ) := by simp [d, DirectedCutData.δ, mkCutData]
          rw [hd_eq]
          have h1S : (1 : ℝ) / (Sδ : ℝ) ≤ (δ : ℝ) := one_div_den_le_rat hδ0
          have hSW : (1 : ℝ) ≤ (Sδ : ℝ) * W * (δ : ℝ) := by
            have h1 : (1 : ℝ) ≤ (Sδ : ℝ) * (δ : ℝ) := by
              have := mul_le_mul_of_nonneg_left h1S (Nat.cast_nonneg Sδ)
              rwa [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSδ_pos))] at this
            nlinarith
          have : (1 : ℝ) / (U : ℝ) ≤ ((Sδ : ℝ) * W * (δ : ℝ)) / (U : ℝ) :=
            div_le_div_of_nonneg_right hSW (Nat.cast_nonneg U)
          exact this.trans_eq (by dsimp only [lam]; ring)
        have hC0 : (0 : ℝ) ≤ cutExpansionConst := by norm_num [cutExpansionConst]
        have hexp_eq' : Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) (Output.cutSet y) =
            lam * DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) (Output.cutSet (n := n) y : Set (Fin n)) :=
          hexp_eq
        rw [hexp_eq'] at hexp_cut
        have hcomb : lam * DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) (Output.cutSet (n := n) y : Set (Fin n)) ≤
            lam * ((4 * cutExpansionConst) *
              Real.sqrt (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
                DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) +
              (4 * cutExpansionConst) * (δ : ℝ)) := by
          have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0.le
          have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : (0 : ℝ) ≤ 2 * cutExpansionConst)
          have h2 := mul_le_mul_of_nonneg_left hδ_le hC0
          have h3 : 0 ≤ lam * cutExpansionConst * (δ : ℝ) := mul_nonneg (mul_nonneg hlam_pos.le hC0) hδ_nn
          linarith [hexp_cut, h1, h2, h3]
        have hopt_le := le_of_mul_le_mul_left hcomb hlam_pos
        intro T hT
        have hinf_le : balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) ≤
            DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) T :=
          csInf_le hbal_bdd ⟨T, hT, rfl⟩
        have hsq_le : Real.sqrt (balancedVertexExpansion' G (DirectedCuts.normalizeWeight w) (α : ℝ) *
              DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) ≤
            Real.sqrt (DirectedCuts.vertexExpansion G (DirectedCuts.normalizeWeight w) T *
              DirectedCuts.ballEntropy (DirectedCuts.normalizeWeight w) G.underlying) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hinf_le hbe_nn)
        have h4C : (0 : ℝ) ≤ 4 * cutExpansionConst := by linarith
        linarith [mul_le_mul_of_nonneg_left hsq_le h4C])
    (fun x => by
      by_cases hval : isValidNativeCut (toNativeVertex x) = true
      · have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeVertex x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (nativeCutInputOf (toNativeVertex x))) → Fin 2 =>
              badSol ⟨nativeCutInputOf (toNativeVertex x), b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) / 2 ^ r x =
            BlockConvexFlow.Word.failureProbability badSol (nativeCutInputOf (toNativeVertex x)) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (nativeCutInputOf (toNativeVertex x))).trans ?_
        rcases x with ⟨n, m, G, w, α, δ⟩
        set x : VertexInput := ⟨n, m, G, w, α, δ⟩
        have hgeM := vertexM_le_nativeU x hval
        have hNV : NativeValidCut G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ := by
          simpa [isValidNativeCut, toNativeVertex, x] using hval
        have hdata : (nativeCutInputOf (toNativeVertex x)).1 =
            mkCutData G hNV.2.1 w (scaledCV δ.den fun v => some (w v)) (scaledCE δ.den fun _ => none)
              (kappaToNatPair (alphaKappa α))
              (nativeU 1 G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ) 1 := by
          unfold nativeCutInputOf; rw [dif_pos hval]; rfl
        have hR_ge : (n + m + vertexM x + 2 : ℚ) ≤ (PublicInput.R (nativeCutInputOf (toNativeVertex x)) : ℚ) := by
          change _ ≤ ((nativeCutInputOf (toNativeVertex x)).1.R : ℚ)
          rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]
          dsimp only [x] at hgeM ⊢
          exact_mod_cast (by omega : n + m + vertexM ⟨n, m, G, w, α, δ⟩ + 2 ≤
            2 * (2 + n + m + nativeU 1 G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ))
        have hpos : (0 : ℚ) < ((n + m + vertexM x + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have htp_eq : (fun x : VertexInput =>
        ({ time := Cmc * budget x,
           successProb := 1 - ((1 / ((x.1 + x.2.1 + vertexM x + 2 : ℚ)) ^ a : ℚ) : ℝ) } : TimeProb)) =
      (fun ⟨n, m, _, w, α, δ⟩ =>
        let U := max (⨆ v, w v) (max α.den δ.den)
        { time := Cmc * K0 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot
          successProb := 1 - 1 / (n + m + U + 2 : ℝ) ^ a }) := by
    funext ⟨n, m, G, w, α, δ⟩; congr 1
    · dsimp only [budget, vertexM]; simp only [iSup]; ring
    · dsimp only [vertexM]; simp only [iSup]; push_cast; rfl
  rw [← htp_eq]
  exact hMC

/-! ## 5. Top-level bridge 2: `edgeConductanceBridge` -/

set_option maxHeartbeats 800000 in
theorem edgeConductanceBridge
    (spec : ℝ → ℝ → IOSpec EdgeInput (Σ n, Set (Fin n)))
    (hspec : ∀ C β x output,
      (let ⟨n, _, G, cap, α, δ⟩ := x
       G.IsFull → 2 ≤ n → (∀ e, 0 < cap e) →
       (∀ v, 0 < G.inflow cap v + G.outflow cap v) →
       0 < α → α ≤ 1 / 2 → 0 < δ → δ ≤ 1 →
       (∃ T : Set (Fin n),
         (α : ℝ) * DirectedCuts.cutVolume G cap Set.univ ≤
           min (DirectedCuts.cutVolume G cap T) (DirectedCuts.cutVolume G cap Tᶜ)) →
       ∃ S : Set (Fin n), output = ⟨n, S⟩ ∧
         β * (α : ℝ) * DirectedCuts.cutVolume G cap Set.univ ≤
           min (DirectedCuts.cutVolume G cap S) (DirectedCuts.cutVolume G cap Sᶜ) ∧
         ∀ T : Set (Fin n),
           (α : ℝ) * DirectedCuts.cutVolume G cap Set.univ ≤
             min (DirectedCuts.cutVolume G cap T) (DirectedCuts.cutVolume G cap Tᶜ) →
           DirectedCuts.edgeConductance G cap S ≤
             C * Real.sqrt (DirectedCuts.edgeConductance G cap T) + C * (δ : ℝ)) →
      (spec C β).valid x output) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ c : ℕ, ∃ K b : ℕ,
      TDWordRAM.withDivision.randomized.SolvableMonteCarlo (spec C β)
        (fun ⟨n, m, _, cap, α, δ⟩ =>
          let U := max (⨆ e, cap e) (max α.den δ.den)
          { time := K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b
            successProb := 1 - 1 / (n + m + U + 2 : ℝ) ^ c }) := by
  classical
  refine ⟨4 * cutExpansionConst, 1 / cutBalanceConst, by norm_num [cutExpansionConst],
    by norm_num [cutBalanceConst], fun a => ?_⟩
  obtain ⟨time, bits, badSol, run, pSol, solBudget, ⟨cert⟩, hle, hfail, hsol, hhalt⟩ :=
    Word.tDirectedSpectralCut_vs_balancedExpansion_thm a
  let certP := Certificate.prependList cert
  let r : EdgeInput → ℕ := fun x => nativeCutBitsOf bits (toNativeEdge x)
  let innerIn : EdgeInput → List ℕ × List ℕ :=
    fun x => (nativeCutMetaOf (toNativeEdge x), nativeCutInnerInOf (toNativeEdge x))
  let fSol : (List ℕ × List ℕ) × List ℕ → List ℕ × BlockConvexFlow.Word.Output := fun z => (z.1.1, run (z.1.2, z.2))
  obtain ⟨Cout, dout, hOutP⟩ := cert_output_poly certP
  obtain ⟨Cpre, dpre, hPreP⟩ := WPreEdge_poly bits
  have hMetIn : ∀ x (b : Fin (r x) → Fin 2),
      inputMetric (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤
        (Cpre + 2 * (110 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) := by
    intro x b
    obtain ⟨st, k, hex, hk, _, hout⟩ := preEdgeProg_exec bits x
    have hPreOut := hex.outStream_le
    have hPreVal : ∀ v ∈ st.outStream, v < WPreEdge bits x := hex.outputBound (by simp)
    rw [hout] at hPreOut hPreVal
    have hEncPre : Code.encode (Value := ℕ) (r x, innerIn x) = [r x] ++ Code.encode (Value := ℕ) (innerIn x) := rfl
    have hInLen : (Code.encode (Value := ℕ) (innerIn x)).length ≤ k := by
      rw [hEncPre, List.length_append, List.length_singleton] at hPreOut
      simp only [List.length_nil, Nat.zero_add] at hPreOut; omega
    have hInVal : ∀ v ∈ Code.encode (Value := ℕ) (innerIn x), v < WPreEdge bits x := fun v hv =>
      hPreVal v (by rw [hEncPre]; exact List.mem_append_right _ hv)
    have hRlt : r x < WPreEdge bits x := hPreVal (r x) (by rw [hEncPre]; simp)
    have hWle := hPreP x
    have hlog_le : TDMachine.logInputSize x ≤ inputMetric x + 1 := by
      change Nat.log 2 (inputMetric x) + 1 ≤ _; have := Nat.log_le_self 2 (inputMetric x); omega
    have hlen_le := length_le_inputMetric x
    have hk_le : k ≤ 2 * (110 + 12 * bits.degree) * (inputMetric x + 2) := by
      have : (Code.encode (Value := ℕ) x).length +
          (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ 2 * (inputMetric x + 2) := by
        split_ifs <;> omega
      exact hk.trans (by
        calc (110 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
              (if r x = 0 then 0 else TDMachine.logInputSize x) + 1)
            ≤ (110 + 12 * bits.degree) * (2 * (inputMetric x + 2)) := Nat.mul_le_mul_left _ this
          _ = 2 * (110 + 12 * bits.degree) * (inputMetric x + 2) := by ring)
    have hpow1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ (dpre + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hlin1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (dpre + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ dpre + 1 by omega)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ (dpre + 1) := Nat.pow_pos (by omega)
    have hW1 : WPreEdge bits x ≤ Cpre * (inputMetric x + 2) ^ (dpre + 1) :=
      hWle.trans (Nat.mul_le_mul_left Cpre hpow1)
    have hk1 : k ≤ 2 * (110 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) :=
      hk_le.trans (Nat.mul_le_mul_left _ hlin1)
    have hdist : (Cpre + 2 * (110 + 12 * bits.degree) + 4) * (inputMetric x + 2) ^ (dpre + 1) =
        Cpre * (inputMetric x + 2) ^ (dpre + 1) +
        2 * (110 + 12 * bits.degree) * (inputMetric x + 2) ^ (dpre + 1) +
        4 * (inputMetric x + 2) ^ (dpre + 1) := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val)).length ≤ _
      rw [List.length_append, code_list_nat]; simp only [List.length_cons, List.length_ofFn]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (innerIn x) ++ Code.encode (Value := ℕ) (List.ofFn fun i : Fin (r x) => (b i).val) at hv
      rw [List.mem_append, code_list_nat] at hv
      rcases hv with hv | hv
      · exact (hInVal v hv).le.trans (by omega)
      · simp only [List.mem_cons, List.length_ofFn, List.mem_ofFn] at hv
        rcases hv with rfl | ⟨i, rfl⟩
        · omega
        · have := (b i).isLt; omega
  let C1 := Cpre + 2 * (110 + 12 * bits.degree) + 4
  let d1 := dpre + 1
  let BIn : EdgeInput → ℕ := fun x => C1 * (inputMetric x + 2) ^ d1
  let WPost : EdgeInput → ℕ := fun x => 2 * (Cout * (BIn x + 2) ^ dout) + 40
  have hPostPoly : ∃ C d : ℕ, ∀ x : EdgeInput, WPreEdge bits x + WPost x + r x ≤ C * (inputMetric x + 2) ^ d := by
    refine ⟨2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50, max dpre (d1 * dout), fun x => ?_⟩
    have hpow1 : 1 ≤ (inputMetric x + 2) ^ d1 := Nat.pow_pos (by omega)
    have hB2 : BIn x + 2 ≤ (C1 + 2) * (inputMetric x + 2) ^ d1 := by
      dsimp only [BIn, C1, d1]
      calc C1 * (inputMetric x + 2) ^ d1 + 2
          ≤ C1 * (inputMetric x + 2) ^ d1 + 2 * (inputMetric x + 2) ^ d1 :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 hpow1) _
        _ = (C1 + 2) * (inputMetric x + 2) ^ d1 := by ring
    have hW1 : Cout * (BIn x + 2) ^ dout ≤ Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by
      calc Cout * (BIn x + 2) ^ dout
          ≤ Cout * ((C1 + 2) * (inputMetric x + 2) ^ d1) ^ dout :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB2 dout)
        _ = Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ (d1 * dout) := by rw [mul_pow, ← pow_mul, mul_assoc]
    have hp1 : (inputMetric x + 2) ^ dpre ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (inputMetric x + 2) ^ (d1 * dout) ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp0 : 1 ≤ (inputMetric x + 2) ^ max dpre (d1 * dout) := Nat.pow_pos (by omega)
    have h1 := (hPreP x).trans (Nat.mul_le_mul_left Cpre hp1)
    have h2 := hW1.trans (Nat.mul_le_mul_left (Cout * (C1 + 2) ^ dout) hp2)
    have hr_le_W : r x ≤ WPreEdge bits x := by
      obtain ⟨st, _, hex, _, _, hout⟩ := preEdgeProg_exec bits x
      have hlt := hex.outputBound (by simp) (r x) (by rw [hout]; change r x ∈ [r x] ++ _; simp)
      omega
    have hR : (2 * Cpre + 2 * Cout * (C1 + 2) ^ dout + 50) * (inputMetric x + 2) ^ max dpre (d1 * dout) =
        2 * (Cpre * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        2 * (Cout * (C1 + 2) ^ dout * (inputMetric x + 2) ^ max dpre (d1 * dout)) +
        50 * (inputMetric x + 2) ^ max dpre (d1 * dout) := by ring
    dsimp only [WPost]; omega
  let cInv := solBudget (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections, [])
  let solTime : EdgeInput → ℕ :=
    fun x => time.eval (nativeCutInputOf (toNativeEdge x)) + cInv + 16 * (nativeCutMetaOf (toNativeEdge x)).length + 32
  have hSolTime : ∀ x (b : Fin (r x) → Fin 2),
      (fun z : (List ℕ × List ℕ) × List ℕ => solBudget (z.1.2, z.2) + 4 * z.1.1.length + 7)
        (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val) ≤ solTime x := by
    intro x b
    dsimp only [innerIn, solTime]
    by_cases hval : isValidNativeCut (toNativeEdge x) = true
    · have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeEdge x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨nativeCutInputOf (toNativeEdge x), fun i => b (i.cast hr_eq.symm)⟩
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq, t]); intro i _ _
        simp only [t, List.getElem_map, List.getElem_ofFn]; rfl
      have h1 := hhalt t; dsimp only [t] at h1; rw [← hbits_eq] at h1
      have h2 : solBudget (nativeCutInnerInOf (toNativeEdge x), List.ofFn fun i : Fin (r x) => (b i).val) ≤
          time.eval (nativeCutInputOf (toNativeEdge x)) := h1
      omega
    · have hr0 : r x = 0 := by unfold r nativeCutBitsOf; rw [if_neg hval]
      have hbl : (List.ofFn fun i : Fin (r x) => (b i).val) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp [hr0]
      have hin0 : nativeCutInnerInOf (toNativeEdge x) = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold nativeCutInnerInOf nativeCutInputOf; rw [dif_neg hval]
      rw [hin0, hbl]; dsimp only [cInv]; omega
  let dTot := max (max time.degree bits.degree) 1
  let K0 : ℕ := (time.factor + bits.factor + 1) * 18 ^ dTot +
    time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 200
  let budget : EdgeInput → ℕ := fun x =>
    K0 * (x.1 + x.2.1 + 1) * (Nat.log 2 (x.1 + x.2.1 + edgeM x + 2) + 1) ^ dTot
  have hbudget : ∀ x : EdgeInput,
      solTime x + (Code.encode (Value := ℕ) x).length + r x +
        (if r x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ budget x := by
    intro x
    rcases x with ⟨n, m, G, cap, α, δ⟩
    set x : EdgeInput := ⟨n, m, G, cap, α, δ⟩
    set M := edgeM x
    have hlen_x := code_edgeInput_length_le x
    have hmeta_len : (nativeCutMetaOf (toNativeEdge x)).length = 2 := by unfold nativeCutMetaOf; split_ifs <;> rfl
    have hpow_pos : 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.pow_pos (by omega)
    have hsz_ge1 : 1 ≤ n + m + 1 := by omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤
        20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
      have h1 : (Code.encode (Value := ℕ) x).length ≤ 20 * (n + m + 1) := by dsimp only [x] at hlen_x ⊢; omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    by_cases hval : isValidNativeCut (toNativeEdge x) = true
    · have hNV : NativeValidCut G (fun v => G.inflow cap v + G.outflow cap v)
          (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ := by
        simpa [isValidNativeCut, toNativeEdge, x] using hval
      set U := nativeU 1 G (fun v => G.inflow cap v + G.outflow cap v) (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ
      have hU_le : U ≤ 2 * (n + m + M + 2) ^ 2 := nativeU_edge_le x hval
      have hdata : (nativeCutInputOf (toNativeEdge x)).1 =
          mkCutData G hNV.2.1 (fun v => G.inflow cap v + G.outflow cap v)
            (scaledCV δ.den fun _ => none) (scaledCE δ.den fun e => some (cap e))
            (kappaToNatPair (alphaKappa α)) U 1 := by
        unfold nativeCutInputOf; rw [dif_pos hval]; rfl
      have hR_le : PublicInput.R (nativeCutInputOf (toNativeEdge x)) ≤ 8 * (n + m + M + 2) ^ 2 := by
        change (nativeCutInputOf (toNativeEdge x)).1.R ≤ _; rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]
        have hsq : n + m + M + 2 ≤ (n + m + M + 2) ^ 2 := by rw [sq]; nlinarith
        omega
      have hlogS_le : BlockConvexFlow.Word.logScale (nativeCutInputOf (toNativeEdge x)) ≤
          18 * (Nat.log 2 (n + m + M + 2) + 1) := by
        unfold BlockConvexFlow.Word.logScale
        have hlt : n + m + M + 2 < 2 ^ (Nat.log 2 (n + m + M + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hsq : (n + m + M + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (n + m + M + 2) + 1)) ^ 2 := Nat.pow_le_pow_left hlt.le 2
        have hRpow : PublicInput.R (nativeCutInputOf (toNativeEdge x)) ≤
            2 ^ (2 * (Nat.log 2 (n + m + M + 2) + 1) + 3) := by
          calc PublicInput.R (nativeCutInputOf (toNativeEdge x)) ≤ 8 * (n + m + M + 2) ^ 2 := hR_le
            _ ≤ 8 * (2 ^ (Nat.log 2 (n + m + M + 2) + 1)) ^ 2 := Nat.mul_le_mul_left 8 hsq
            _ = 2 ^ (2 * (Nat.log 2 (n + m + M + 2) + 1) + 3) := by
                rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_add]; congr 1; ring
        have hcl := (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
        omega
      have hsz_eq : PublicInput.size (nativeCutInputOf (toNativeEdge x)) = n + m + 1 := by
        change (nativeCutInputOf (toNativeEdge x)).1.n + (nativeCutInputOf (toNativeEdge x)).1.m + 1 = _; rw [hdata]; rfl
      have heval_le : ∀ (B : Budget), B.degree ≤ dTot →
          B.eval (nativeCutInputOf (toNativeEdge x)) ≤
            B.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        intro B hBd
        unfold Budget.eval; rw [hsz_eq]
        have hpowB : (BlockConvexFlow.Word.logScale (nativeCutInputOf (toNativeEdge x))) ^ B.degree ≤
            18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ B.degree := Nat.pow_le_pow_left hlogS_le _
            _ ≤ (18 * (Nat.log 2 (n + m + M + 2) + 1)) ^ dTot := Nat.pow_le_pow_right (by omega) hBd
            _ = 18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_pow _ _ _
        calc B.factor * (n + m + 1) * (BlockConvexFlow.Word.logScale (nativeCutInputOf (toNativeEdge x))) ^ B.degree
            ≤ B.factor * (n + m + 1) * (18 ^ dTot * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot) :=
              Nat.mul_le_mul_left _ hpowB
          _ = B.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by ring
      have htime_b := heval_le time (le_trans (le_max_left _ _) (le_max_left _ _))
      have hbits_b := heval_le bits (le_trans (le_max_right _ _) (le_max_left _ _))
      have hr_le : r x ≤ bits.eval (nativeCutInputOf (toNativeEdge x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      have hmet_x : inputMetric x ≤ 8 * (n + m + M + 2) ^ 2 := by
        have h1 := validEdge_inputMetric_le x hval
        have h3 : 3 ≤ n + m + M + 2 := by have := hNV.2.2.1; omega
        have h2 : 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) ^ 2 := by
          calc 20 * (n + m + M + 2) ≤ 8 * (n + m + M + 2) * (n + m + M + 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 8 * (n + m + M + 2) ^ 2 := by ring
        exact h1.trans h2
      have hlogIn_le := logInputSize_le_of_sq x (n + m + M + 2) (by omega) hmet_x
      have hlogIn_pow : (if r x = 0 then 0 else TDMachine.logInputSize x) ≤
          6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have hlin : Nat.log 2 (n + m + M + 2) + 1 ≤ (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < Nat.log 2 (n + m + M + 2) + 1 by omega)
            (show 1 ≤ dTot by omega)
        have h1 : 6 * (Nat.log 2 (n + m + M + 2) + 1) ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
          calc 6 * (Nat.log 2 (n + m + M + 2) + 1)
              ≤ 6 * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := Nat.mul_le_mul_left 6 hlin
            _ ≤ 6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
                rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left _ hsz_ge1)
        split_ifs <;> omega
      have hconst_b : cInv + 16 * (nativeCutMetaOf (toNativeEdge x)).length + 33 ≤
          (cInv + 150) * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : cInv + 16 * (nativeCutMetaOf (toNativeEdge x)).length + 33 ≤ cInv + 150 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          time.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          bits.factor * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (18 ^ dTot + time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput)) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          6 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (cInv + 150) * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          24 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, M]; ring
      dsimp only [solTime]; omega
    · have hr0 : r x = 0 := by unfold r nativeCutBitsOf; rw [if_neg hval]
      have hxi0 : nativeCutInputOf (toNativeEdge x) = ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ := by
        apply Subtype.ext; unfold nativeCutInputOf; rw [dif_neg hval]
      dsimp only [solTime]; rw [hr0, hxi0]; simp only [↓reduceIte, Nat.add_zero]
      have hconst_b : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
          cInv + 16 * (nativeCutMetaOf (toNativeEdge x)).length + 33 ≤
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        have h1 : time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) +
            cInv + 16 * (nativeCutMetaOf (toNativeEdge x)).length + 33 ≤
            time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150 := by omega
        rw [Nat.mul_assoc]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hsz_ge1 hpow_pos))
      have hK_split : budget x =
          (time.factor + bits.factor + 1) * 18 ^ dTot * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          20 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          (time.eval (⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩ : DirectedCutInput) + cInv + 150) *
            (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot +
          30 * (n + m + 1) * (Nat.log 2 (n + m + M + 2) + 1) ^ dTot := by
        dsimp only [budget, K0, x, M]; ring
      omega
  let badPub : ∀ x : EdgeInput, (Fin (r x) → Fin 2) → Prop := fun x b =>
    if hval : isValidNativeCut (toNativeEdge x) = true then
      have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeEdge x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      badSol ⟨nativeCutInputOf (toNativeEdge x), fun i => b (i.cast hr_eq.symm)⟩
    else False
  obtain ⟨Cmc, hMC⟩ := solvableMonteCarlo_of_certificate
    (pre := preEdgeProg bits) (post := postCutProg)
    (preEdgeProg_wf bits) postCutProg_wf
    r innerIn fSol postCutOut
    (WPreEdge bits)
    (fun x => (110 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if r x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (110 + 12 * bits.degree)
    (fun x => le_trans (by omega : 1 ≤ 200) (le_trans (by omega) (le_max_right _ _)))
    (fun _ => le_rfl)
    (fun x => preEdgeProg_exec bits x)
    certP
    WPost 25
    (fun _ => by dsimp only [WPost]; omega)
    (fun x b => by
      have hmet := hMetIn x b
      have hout := hOutP (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)
      have hWlt : 2 * inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) + 20 < WPost x := by
        have h1 : inputMetric (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) ≤
            Cout * (BIn x + 2) ^ dout :=
          hout.trans (Nat.mul_le_mul_left Cout (Nat.pow_le_pow_left (Nat.add_le_add_right hmet 2) dout))
        dsimp only [WPost]; omega
      by_cases hval : isValidNativeCut (toNativeEdge x) = true
      · have hm : nativeCutMetaOf (toNativeEdge x) = [1, x.1] := by unfold nativeCutMetaOf; rw [if_pos hval]; rfl
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 1) (n := x.1) (Or.inr rfl)
            (run (nativeCutInnerInOf (toNativeEdge x), List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt)
      · have hm : nativeCutMetaOf (toNativeEdge x) = [0, 0] := by unfold nativeCutMetaOf; rw [if_neg hval]
        simpa only [fSol, innerIn, hm] using
          postCutProg_exec (W := WPost x) (v := 0) (n := 0) (Or.inl rfl)
            (run (nativeCutInnerInOf (toNativeEdge x), List.ofFn fun i : Fin (r x) => (b i).val))
            (by simpa only [fSol, innerIn, hm] using hWlt))
    hPostPoly solTime hSolTime budget hbudget
    (spec (4 * cutExpansionConst) (1 / cutBalanceConst))
    (fun x => 1 / ((x.1 + x.2.1 + edgeM x + 2 : ℚ)) ^ a)
    badPub
    (by
      rintro ⟨n, m, G, cap, α, δ⟩ b hnb
      apply hspec
      intro hFull hn2 hcap hdeg hα0 hαhalf hδ0 hδ1 hbal_ex
      let x : EdgeInput := ⟨n, m, G, cap, α, δ⟩
      let w : Fin n → ℕ := fun v => G.inflow cap v + G.outflow cap v
      have hV_pos : 0 < DirectedCuts.cutVolume G cap Set.univ := by
        unfold DirectedCuts.cutVolume DirectedCuts.mass; simp only [Set.indicator_apply, Set.mem_univ, ↓reduceIte]
        exact Finset.sum_pos (fun v _ => Nat.cast_pos.mpr (hdeg v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hV_ge1 : (1 : ℝ) ≤ DirectedCuts.cutVolume G cap Set.univ := by
        unfold DirectedCuts.cutVolume DirectedCuts.mass; simp only [Set.indicator_apply, Set.mem_univ, ↓reduceIte]
        have h0 : (1 : ℝ) ≤ ((G.inflow cap ⟨0, by omega⟩ + G.outflow cap ⟨0, by omega⟩ : ℕ) : ℝ) := by
          exact_mod_cast hdeg ⟨0, by omega⟩
        exact h0.trans (Finset.single_le_sum
          (f := fun v : Fin n => ((G.inflow cap v + G.outflow cap v : ℕ) : ℝ))
          (fun v _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n)))
      have hbal_mass : ∃ T : Set (Fin n),
          (α : ℝ) ≤ min (DirectedCuts.mass (DirectedCuts.normalizeWeight w) T)
            (DirectedCuts.mass (DirectedCuts.normalizeWeight w) Tᶜ) := by
        obtain ⟨T, hT⟩ := hbal_ex
        refine ⟨T, ?_⟩
        dsimp only [w]
        rw [edge_mass_eq_volume_div G cap T, edge_mass_eq_volume_div G cap Tᶜ, min_div_div_right hV_pos.le,
          le_div_iff₀ hV_pos]
        exact hT
      have hα_ok : 0 < α ∧ α ≤ 1 / 2 := ⟨hα0, hαhalf⟩
      have hαinv_ge1 : (1 : ℚ) ≤ α⁻¹ := by
        have h2 : (2 : ℚ) ≤ α⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hα0]; simpa using hαhalf
        linarith
      have hNV : NativeValidCut G w (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ := by
        refine ⟨hFull.1, hFull.2, hn2, hdeg, (fun _ _ h => nomatch h),
          (fun e k h => by cases h; exact hcap e), (fun _ => Or.inl rfl), ?_, hδ0, hδ1⟩
        intro q hq
        have hq' : q = α⁻¹ := by unfold alphaKappa at hq; rw [if_pos hα_ok] at hq; exact (Option.some.inj hq).symm
        subst hq'
        exact ⟨hαinv_ge1, balanced_cut_implies_kappa_feasible (by omega) hdeg hα0 hbal_mass⟩
      have hval : isValidNativeCut (toNativeEdge x) = true := by simpa [isValidNativeCut, toNativeEdge, x, w] using hNV
      have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeEdge x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
      set U := nativeU 1 G w (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ
      set Sδ := δ.den
      have hSδ_pos : 0 < Sδ := δ.den_pos
      have hvp := nativeValidCut_to_validCutProp (eden := 1) G w (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ hNV
      have hU_pos : 0 < U := by dsimp only [U, nativeU]; omega
      set d := mkCutData G hFull.2 w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e))
          (kappaToNatPair (alphaKappa α)) U 1
      set hd := mkCutData_valid G w (scaledCV Sδ fun _ => none) (scaledCE Sδ fun e => some (cap e))
          (kappaToNatPair (alphaKappa α)) U 1 hvp
      have hdata : (nativeCutInputOf (toNativeEdge x)).1 = d := by
        unfold nativeCutInputOf; rw [dif_pos hval]; rfl
      have hxi : nativeCutInputOf (toNativeEdge x) = ⟨d, hd⟩ := Subtype.ext hdata
      have hr_eq' : r x = bits.eval (⟨d, hd⟩ : DirectedCutInput) := hr_eq.trans (congrArg bits.eval hxi)
      let t0 : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨nativeCutInputOf (toNativeEdge x), fun i => b (i.cast hr_eq.symm)⟩
      let t : BlockConvexFlow.Word.Trial DirectedCutInput bits.eval :=
        ⟨⟨d, hd⟩, fun i => b (i.cast hr_eq'.symm)⟩
      have ht_eq : t0 = t := trial_eq_of_input_eq hxi fun i => congrArg b (Fin.ext rfl)
      have hnb0 : ¬ badSol t0 := by simpa [badPub, hval, t0, x] using hnb
      have hnb' : ¬ badSol t := ht_eq ▸ hnb0
      have hbits_eq : (List.ofFn fun i : Fin (r x) => (b i).val) = (List.ofFn t.bits).map Fin.val := by
        apply List.ext_getElem (by simp [hr_eq', t]); intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, t]
        exact congrArg Fin.val (congrArg b (Fin.ext rfl))
      obtain ⟨_, hacc, hvs⟩ := hsol t hnb'
      dsimp only [t] at hacc hvs; rw [← hbits_eq] at hacc hvs
      set y := run (nativeCutInnerInOf (toNativeEdge x), List.ofFn fun i : Fin (r x) => (b i).val)
      have hy_def : run (Code.encode (PublicInput.encode (⟨d, hd⟩ : DirectedCutInput)),
          List.ofFn fun i : Fin (r x) => (b i).val) = y := by
        change run (Code.encode (PublicInput.encode (⟨d, hd⟩ : DirectedCutInput)), _) =
          run (Code.encode (PublicInput.encode (nativeCutInputOf (toNativeEdge x))), _)
        rw [hxi]
      rw [hy_def] at hacc hvs
      have hflen : y.2.2.1.length = n := hacc.1
      have hm : nativeCutMetaOf (toNativeEdge x) = [1, n] := by unfold nativeCutMetaOf; rw [if_pos hval]; rfl
      have hout : postCutOut (fSol (innerIn x, List.ofFn fun i : Fin (r x) => (b i).val)) =
          ⟨n, (Output.cutSet (n := n) y : Set (Fin n))⟩ := by
        change postCutOut (nativeCutMetaOf (toNativeEdge x), y) = _
        rw [hm]; unfold postCutOut Output.cutSet
        rcases hy : y with ⟨_, _, flows, _⟩
        rw [hy] at hflen
        simp only [hflen, ↓reduceIte]
        ext1; · rfl
        simp only [heq_eq_eq]; ext v; simp [Finset.mem_filter]
      have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
      have hkap_ne : d.kappaNum ≠ 0 := by
        have : d.kappaNum = α.den := by
          dsimp only [d, mkCutData, kappaToNatPair]; unfold alphaKappa
          rw [if_pos hα_ok]; exact (rat_inv_num_den hα0).1
        rw [this]; exact Nat.ne_of_gt α.den_pos
      have hkap_eq : d.κ = 1 / (α : ℝ) := by
        have hkn : d.kappaNum = α.den := by
          dsimp only [d, mkCutData, kappaToNatPair]; unfold alphaKappa
          rw [if_pos hα_ok]; exact (rat_inv_num_den hα0).1
        have hkd : d.kappaDen = α.num.natAbs := by
          dsimp only [d, mkCutData, kappaToNatPair]; unfold alphaKappa
          rw [if_pos hα_ok]; exact (rat_inv_num_den hα0).2
        unfold DirectedCutData.κ; rw [hkn, hkd, rat_cast_eq_natAbs_div hα0, one_div_div]
      have hT_fin : ∃ S₀ : Finset (Fin n),
          (α : ℝ) ≤ (d.toMeasure hd).measure S₀ ∧ (α : ℝ) ≤ (d.toMeasure hd).measure S₀ᶜ := by
        obtain ⟨T, hT⟩ := hbal_mass
        let Sf : Finset (Fin n) := T.toFinset
        have hSf : (Sf : Set (Fin n)) = T := by ext v; simp [Sf]
        have hm1 : (d.toMeasure hd).measure Sf = DirectedCuts.mass (DirectedCuts.normalizeWeight w) T := by
          rw [(mkCutData_measure_coe G w _ _ _ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]
        have hm2 : (d.toMeasure hd).measure Sfᶜ = DirectedCuts.mass (DirectedCuts.normalizeWeight w) Tᶜ := by
          rw [(mkCutData_measure_compl_coe G w _ _ _ U 1 hvp Sf).symm, measure'_decodeMeasure'_eq_mass, hSf]
        exact ⟨Sf, hm1 ▸ (hT.trans (min_le_left _ _)), hm2 ▸ (hT.trans (min_le_right _ _))⟩
      obtain ⟨hbal_cut, hexp_cut⟩ := hvs hαR hkap_ne hkap_eq hT_fin
      refine ⟨(Output.cutSet (n := n) y : Set (Fin n)), hout, ?_, ?_⟩
      · have hm1 : (d.toMeasure hd).measure (Output.cutSet y) =
            DirectedCuts.mass (DirectedCuts.normalizeWeight w) (Output.cutSet (n := n) y : Set (Fin n)) :=
          (mkCutData_measure_coe G w _ _ _ U 1 hvp (Output.cutSet y)).symm.trans (measure'_decodeMeasure'_eq_mass w _)
        have hm2 : (d.toMeasure hd).measure (Output.cutSet y)ᶜ =
            DirectedCuts.mass (DirectedCuts.normalizeWeight w) (Output.cutSet (n := n) y : Set (Fin n))ᶜ :=
          (mkCutData_measure_compl_coe G w _ _ _ U 1 hvp (Output.cutSet y)).symm.trans (measure'_decodeMeasure'_eq_mass w _)
        rw [hm1, hm2] at hbal_cut
        dsimp only [w] at hbal_cut
        rw [edge_mass_eq_volume_div G cap _, edge_mass_eq_volume_div G cap _,
          min_div_div_right hV_pos.le, le_div_iff₀ hV_pos] at hbal_cut
        have hdiv : (1 / cutBalanceConst) * (α : ℝ) * DirectedCuts.cutVolume G cap Set.univ =
            (α : ℝ) / cutBalanceConst * DirectedCuts.cutVolume G cap Set.univ := by ring
        rw [hdiv]; exact hbal_cut
      · set V : ℝ := DirectedCuts.cutVolume G cap Set.univ
        set lam : ℝ := (Sδ : ℝ) * V / (U : ℝ)
        have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
        have hexp_eq := edge_expansion_eq G hFull.2 cap hcap hdeg (kappaToNatPair (alphaKappa α)) U Sδ hU_pos hSδ_pos hvp (Output.cutSet y)
        have hbal_eq := edge_balancedExpansion_eq G hFull.2 cap hcap hdeg (kappaToNatPair (alphaKappa α)) U Sδ hU_pos hSδ_pos hvp (α : ℝ)
        have hcap_le := edge_capRatioMax_le G hFull.2 cap hcap hdeg (kappaToNatPair (alphaKappa α)) U Sδ hU_pos hSδ_pos hvp
        have hshad_eq := edge_shadowGraph_eq_bot G hFull.2 cap (kappaToNatPair (alphaKappa α)) U Sδ hvp
        have hbe_le : Math.ballEntropyProfile (d.toMeasure hd) (Math.shadowGraph d.toDigraph (d.toCapacities hd)) ≤ 2 := by
          rw [Math.ballEntropyProfile_edgeless (d.toMeasure hd) hshad_eq]
          have hlog2 : Real.log 2 ≤ 1 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have := Real.log_le_log (by norm_num) h2
            rwa [Real.log_exp] at this
          linarith
        have hbal_nn_mem : ∀ v ∈ {v : ℝ | ∃ S : Set (Fin n),
            (α : ℝ) * DirectedCuts.cutVolume G cap Set.univ ≤
              min (DirectedCuts.cutVolume G cap S) (DirectedCuts.cutVolume G cap Sᶜ) ∧
            DirectedCuts.edgeConductance G cap S = v}, 0 ≤ v := by
          rintro _ ⟨T, _, rfl⟩
          unfold DirectedCuts.edgeConductance DirectedCuts.cutVolume DirectedCuts.mass
          simp only [Set.indicator_apply]
          exact div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (le_min (Finset.sum_nonneg fun v _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl])
              (Finset.sum_nonneg fun v _ => by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]))
        have hbal_bdd : BddBelow {v : ℝ | ∃ S : Set (Fin n),
            (α : ℝ) * DirectedCuts.cutVolume G cap Set.univ ≤
              min (DirectedCuts.cutVolume G cap S) (DirectedCuts.cutVolume G cap Sᶜ) ∧
            DirectedCuts.edgeConductance G cap S = v} :=
          ⟨0, hbal_nn_mem⟩
        have hbal_nn : 0 ≤ balancedEdgeConductance' G cap (α : ℝ) :=
          Real.sInf_nonneg hbal_nn_mem
        have hbe_prof_nn : 0 ≤ Math.ballEntropyProfile (d.toMeasure hd) (Math.shadowGraph d.toDigraph (d.toCapacities hd)) :=
          le_trans (by norm_num) (Math.one_lt_ballEntropyProfile (d.toMeasure hd) _).le
        have hrad_le : Math.balancedExpansion (α : ℝ) d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.ballEntropyProfile (d.toMeasure hd) (Math.shadowGraph d.toDigraph (d.toCapacities hd)) ≤
            (2 * lam) ^ 2 * balancedEdgeConductance' G cap (α : ℝ) := by
          rw [hbal_eq]
          have hA : lam * balancedEdgeConductance' G cap (α : ℝ) *
              Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) ≤
              lam * balancedEdgeConductance' G cap (α : ℝ) * lam :=
            mul_le_mul_of_nonneg_left hcap_le (mul_nonneg hlam_pos.le hbal_nn)
          have h1 := mul_le_mul hA hbe_le hbe_prof_nn (mul_nonneg (mul_nonneg hlam_pos.le hbal_nn) hlam_pos.le)
          have hnn : 0 ≤ lam ^ 2 * balancedEdgeConductance' G cap (α : ℝ) :=
            mul_nonneg (sq_nonneg lam) hbal_nn
          nlinarith
        have hsqrt_le : Real.sqrt (Math.balancedExpansion (α : ℝ) d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.capRatioMax d.toDigraph (d.toMeasure hd) (d.toCapacities hd) *
              Math.ballEntropyProfile (d.toMeasure hd) (Math.shadowGraph d.toDigraph (d.toCapacities hd))) ≤
            2 * lam * Real.sqrt (balancedEdgeConductance' G cap (α : ℝ)) := by
          calc Real.sqrt _ ≤ Real.sqrt ((2 * lam) ^ 2 * balancedEdgeConductance' G cap (α : ℝ)) :=
                Real.sqrt_le_sqrt hrad_le
            _ = Real.sqrt ((2 * lam) ^ 2) * Real.sqrt _ := Real.sqrt_mul (sq_nonneg _) _
            _ = 2 * lam * Real.sqrt _ := by rw [Real.sqrt_sq (by positivity)]
        have hδ_le : d.δ ≤ lam * (δ : ℝ) := by
          have hd_eq : d.δ = (1 : ℝ) / (U : ℝ) := by simp [d, DirectedCutData.δ, mkCutData]
          rw [hd_eq]
          have h1S : (1 : ℝ) / (Sδ : ℝ) ≤ (δ : ℝ) := one_div_den_le_rat hδ0
          have hSV : (1 : ℝ) ≤ (Sδ : ℝ) * V * (δ : ℝ) := by
            have h1 : (1 : ℝ) ≤ (Sδ : ℝ) * (δ : ℝ) := by
              have := mul_le_mul_of_nonneg_left h1S (Nat.cast_nonneg Sδ)
              rwa [mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hSδ_pos))] at this
            nlinarith
          have : (1 : ℝ) / (U : ℝ) ≤ ((Sδ : ℝ) * V * (δ : ℝ)) / (U : ℝ) :=
            div_le_div_of_nonneg_right hSV (Nat.cast_nonneg U)
          exact this.trans_eq (by dsimp only [lam]; ring)
        have hC0 : (0 : ℝ) ≤ cutExpansionConst := by norm_num [cutExpansionConst]
        have hexp_eq' : Math.expansion d.toDigraph (d.toMeasure hd) (d.toCapacities hd) (Output.cutSet y) =
            lam * DirectedCuts.edgeConductance G cap (Output.cutSet (n := n) y : Set (Fin n)) :=
          hexp_eq
        rw [hexp_eq'] at hexp_cut
        have hcomb : lam * DirectedCuts.edgeConductance G cap (Output.cutSet (n := n) y : Set (Fin n)) ≤
            lam * ((4 * cutExpansionConst) * Real.sqrt (balancedEdgeConductance' G cap (α : ℝ)) +
              (4 * cutExpansionConst) * (δ : ℝ)) := by
          have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ0.le
          have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : (0 : ℝ) ≤ 2 * cutExpansionConst)
          have h2 := mul_le_mul_of_nonneg_left hδ_le hC0
          have h3 : 0 ≤ lam * cutExpansionConst * (δ : ℝ) := mul_nonneg (mul_nonneg hlam_pos.le hC0) hδ_nn
          linarith [hexp_cut, h1, h2, h3]
        have hopt_le := le_of_mul_le_mul_left hcomb hlam_pos
        intro T hT
        have hinf_le : balancedEdgeConductance' G cap (α : ℝ) ≤ DirectedCuts.edgeConductance G cap T :=
          csInf_le hbal_bdd ⟨T, hT, rfl⟩
        have hsq_le : Real.sqrt (balancedEdgeConductance' G cap (α : ℝ)) ≤
            Real.sqrt (DirectedCuts.edgeConductance G cap T) :=
          Real.sqrt_le_sqrt hinf_le
        have h4C : (0 : ℝ) ≤ 4 * cutExpansionConst := by linarith
        linarith [mul_le_mul_of_nonneg_left hsq_le h4C])
    (fun x => by
      by_cases hval : isValidNativeCut (toNativeEdge x) = true
      · have hr_eq : r x = bits.eval (nativeCutInputOf (toNativeEdge x)) := by unfold r nativeCutBitsOf; rw [if_pos hval]
        have hcard : (Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card =
            (Finset.univ.filter (fun b : Fin (bits.eval (nativeCutInputOf (toNativeEdge x))) → Fin 2 =>
              badSol ⟨nativeCutInputOf (toNativeEdge x), b⟩)).card := by
          refine Finset.card_bij (fun b _ => fun i => b (i.cast hr_eq.symm)) ?_ ?_ ?_
          · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
          · intro b1 _ b2 _ heq; funext j; simpa using congrFun heq (j.cast hr_eq)
          · intro b hb; refine ⟨fun j => b (j.cast hr_eq), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun i => by simp⟩
            simpa [badPub, hval] using (Finset.mem_filter.mp hb).2
        have hfp : ((Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b)).card : ℚ) / 2 ^ r x =
            BlockConvexFlow.Word.failureProbability badSol (nativeCutInputOf (toNativeEdge x)) := by
          rw [hcard, hr_eq]; rfl
        rw [hfp]
        refine (hfail (nativeCutInputOf (toNativeEdge x))).trans ?_
        rcases x with ⟨n, m, G, cap, α, δ⟩
        set x : EdgeInput := ⟨n, m, G, cap, α, δ⟩
        have hgeM := edgeM_le_nativeU x hval
        have hNV : NativeValidCut G (fun v => G.inflow cap v + G.outflow cap v)
            (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ := by
          simpa [isValidNativeCut, toNativeEdge, x] using hval
        have hdata : (nativeCutInputOf (toNativeEdge x)).1 =
            mkCutData G hNV.2.1 (fun v => G.inflow cap v + G.outflow cap v)
              (scaledCV δ.den fun _ => none) (scaledCE δ.den fun e => some (cap e))
              (kappaToNatPair (alphaKappa α))
              (nativeU 1 G (fun v => G.inflow cap v + G.outflow cap v) (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ) 1 := by
          unfold nativeCutInputOf; rw [dif_pos hval]; rfl
        have hR_ge : (n + m + edgeM x + 2 : ℚ) ≤ (PublicInput.R (nativeCutInputOf (toNativeEdge x)) : ℚ) := by
          change _ ≤ ((nativeCutInputOf (toNativeEdge x)).1.R : ℚ)
          rw [hdata]; unfold DirectedCutData.R; simp [mkCutData]
          dsimp only [x] at hgeM ⊢
          exact_mod_cast (by omega : n + m + edgeM ⟨n, m, G, cap, α, δ⟩ + 2 ≤
            2 * (2 + n + m + nativeU 1 G (fun v => G.inflow cap v + G.outflow cap v) (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ))
        have hpos : (0 : ℚ) < ((n + m + edgeM x + 2 : ℚ)) ^ a := by positivity
        exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (by positivity) hR_ge a)
      · have hemp : Finset.univ.filter (fun b : Fin (r x) → Fin 2 => badPub x b) = ∅ := by
          ext b; simp [badPub, hval]
        rw [hemp]; simp; positivity)
  refine ⟨Cmc * K0, dTot, ?_⟩
  have htp_eq : (fun x : EdgeInput =>
        ({ time := Cmc * budget x,
           successProb := 1 - ((1 / ((x.1 + x.2.1 + edgeM x + 2 : ℚ)) ^ a : ℚ) : ℝ) } : TimeProb)) =
      (fun ⟨n, m, _, cap, α, δ⟩ =>
        let U := max (⨆ e, cap e) (max α.den δ.den)
        { time := Cmc * K0 * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ dTot
          successProb := 1 - 1 / (n + m + U + 2 : ℝ) ^ a }) := by
    funext ⟨n, m, G, cap, α, δ⟩; congr 1
    · dsimp only [budget, edgeM]; simp only [iSup]; ring
    · dsimp only [edgeM]; simp only [iSup]; push_cast; rfl
  rw [← htp_eq]
  exact hMC

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked
