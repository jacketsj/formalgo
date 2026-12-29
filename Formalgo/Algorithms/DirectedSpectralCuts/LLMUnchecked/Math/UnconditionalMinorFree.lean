import Mathlib
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MinorFreeEigen

set_option linter.all false

/-!
# Unconditional `K_h`-Minor-Free Spectral, Entropy, and Separator Theorems

This module provides a completely self-contained, unconditional formalization from
`IsKhMinorFree Γ h` (`¬ HasCliqueMinor Γ h`) alone — with zero black-box separator,
eigenvalue, or edge-density hypotheses — to:

1. **Adaptive Cost-Weighted Balanced Separator** (`MinorFreeSep.adaptive_weighted_separator`:
   `∑_{v ∈ S} c(v) ≤ 200 h √(∑ c(v)²)` for every `K_h`-minor-free graph).
2. **Minor-Closed Separator Bridge** (`isKhMinorFree_hasMinorClosedCostWeightedSeparator`:
   `IsKhMinorFree Γ h → HasMinorClosedCostWeightedSeparator Γ (200 * h)`).
3. **Unconditional Polynomial Edge Density** (`sum_deg_le_of_costWeightedSeparator` and
   `isKhMinorFree_sum_deg_le`: `∑_v deg_Γ(v) ≤ 48000 * (200 h)² * n`).
4. **Unconditional Reweighted Eigenvalue Bound** (`isKhMinorFree_lambda2Star_le`:
   `lambda2Star Γ μ ≤ C * h² * log h * M`).
5. **Unconditional Ball-Entropy Bound** (`isKhMinorFree_ballEntropy_le`:
   `ballEntropyProfile π Γ ≤ O(log h)`).
6. **Unconditional `O(h log h √n)` Balanced Vertex Separators** for `DirectedCutInput.accepts`
   and `TDirectedSpectralCut` (`accepts_minorFree_unconditional`,
   `tDirectedSpectralCut_minorFree_unconditional`).
-/

section AdaptiveSeparatorProof
set_option autoImplicit true

/-! ### Source section: `PublicDefinitions.lean` -/



/-!
Only the graph predicates needed to read `statement.lean` are defined here.
All graphs are simple and unweighted. `Fintype.card V` is the original order,
including when measuring components after deleting the separator.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*}

/-- The usual branch-set definition of a complete graph minor. -/
def HasCliqueMinor (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ bags : Fin h → Set V,
    (∀ i, (bags i).Nonempty) ∧
    (∀ i, (G.induce (bags i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (bags i) (bags j)) ∧
    (∀ i j, i ≠ j → ∃ u ∈ bags i, ∃ v ∈ bags j, G.Adj u v)

/-- Deleting `S` leaves every component with at most two thirds of the
original number of vertices. -/
def IsBalancedSeparator [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ C : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
    3 * C.supp.ncard ≤ 2 * Fintype.card V

/-- Deleting `S` leaves every component with at most two thirds of the total
`μ`-mass. A component's vertices are taken in the original vertex type. -/
def IsWeightedBalancedSeparator [Fintype V] (G : SimpleGraph V) (μ : V → ℝ)
    (S : Finset V) : Prop :=
  ∀ C : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
    3 * ∑ v, (Subtype.val '' C.supp).indicator μ v ≤ 2 * ∑ v, μ v

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Basic.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Deleting every vertex is always a balanced separator. -/
theorem isBalancedSeparator_univ :
    IsBalancedSeparator G (Finset.univ : Finset V) := by
  classical
  intro C
  obtain ⟨v, hv⟩ := C.nonempty_supp
  simpa using v.property

theorem exists_separator_of_card_le {b : ℝ} (hb : (Fintype.card V : ℝ) ≤ b) :
    ∃ S : Finset V, IsBalancedSeparator G S ∧ (S.card : ℝ) ≤ b := by
  classical
  exact ⟨Finset.univ, isBalancedSeparator_univ G, by simpa using hb⟩

/-- A convenient numerical consequence of `h ≥ 16`. -/
theorem one_le_log_log {h : ℕ} (hh : 16 ≤ h) :
    1 ≤ Real.log (Real.log h) := by
  have he : Real.exp 1 < (2.72 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hl : Real.exp 1 ≤ Real.log h := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16)
      (show (16 : ℝ) ≤ h by exact_mod_cast hh)
    linarith
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hl)).mpr hl

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Definitions.lean` -/



/-! Definitions used only inside the proof. -/
namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*}

/-- External vertex neighborhood, with the ambient graph made explicit. -/
def externalNeighborhood (G : SimpleGraph V) (A : Set V) : Set V :=
  {v | v ∉ A ∧ ∃ u ∈ A, G.Adj u v}

/-- Reachability is included because `SimpleGraph.dist` is zero across
different components. All applications in the notes are in connected graphs. -/
def ball (G : SimpleGraph V) (A : Set V) (r : ℝ) : Set V :=
  {v | ∃ u ∈ A, G.Reachable u v ∧ (G.dist u v : ℝ) ≤ r}

def HasExpansion [Fintype V] (G : SimpleGraph V) (ℓ : ℝ) : Prop :=
  ∀ A : Set V, 0 < A.ncard → 2 * A.ncard ≤ Fintype.card V →
    (A.ncard : ℝ) / ℓ ≤ (externalNeighborhood G A).ncard

def IsConnector {q : ℕ} (G : SimpleGraph V) (U : Fin q → Set V)
    (T : Finset V) : Prop :=
  T.Nonempty ∧ (G.induce (T : Set V)).Connected ∧
    ∀ i, ((T : Set V) ∩ U i).Nonempty

/-- Diameter is measured in `G`, even when `A` is a component after deletion. -/
def HasWeakDiameter (G : SimpleGraph V) (A : Set V) (D : ℝ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, G.Reachable u v ∧ (G.dist u v : ℝ) ≤ D

/-- The image of a component of `G - Z` in the original vertex type. -/
def componentVertices (G : SimpleGraph V) (Z : Finset V)
    (C : (G.induce ((Z : Set V)ᶜ)).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

/-- Lemma 3's conclusion. The heavy-component threshold uses the original
order `n`, not the order of the active graph. -/
structure ActiveGraph [Fintype V] (G : SimpleGraph V)
    (h : ℕ) (ℓ a p : ℝ) where
  vertices : Set V
  connected : (G.induce vertices).Connected
  heavy : 2 * Fintype.card V < 3 * vertices.ncard
  q : ℕ
  q_lt : q < h
  attachments : Fin q → Set vertices
  attachments_nonempty : ∀ i, (attachments i).Nonempty
  expansion : @HasExpansion vertices (Fintype.ofFinite vertices) (G.induce vertices) ℓ
  attachment_growth : ∀ i,
    (vertices.ncard : ℝ) / h ≤
      (ball (G.induce vertices) (attachments i) (Nat.ceil ℓ)).ncard
  robust : ∀ Y : Finset vertices,
    (Y.card : ℝ) ≤ a + p * Fintype.card V / ℓ →
    ∃ C : ((G.induce vertices).induce ((Y : Set vertices)ᶜ)).ConnectedComponent,
      2 * Fintype.card V < 3 * C.supp.ncard
  no_connector : ∀ T : Finset vertices, (T.card : ℝ) ≤ a →
    ¬IsConnector (G.induce vertices) attachments T

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Balls.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} {G : SimpleGraph V}

/-- Minimum distance to a nonempty set; its value on the empty set is unused. -/
noncomputable def distanceToSet (G : SimpleGraph V) (A : Set V) (x : V) : ℕ :=
  sInf ((fun u => G.dist x u) '' A)

theorem exists_distanceToSet {A : Set V} (hA : A.Nonempty) (x : V) :
    ∃ u ∈ A, G.dist x u = distanceToSet G A x :=
  Nat.sInf_mem (hA.image _)

theorem distanceToSet_le {A : Set V} {u x : V} (hu : u ∈ A) :
    distanceToSet G A x ≤ G.dist x u := Nat.sInf_le ⟨u, hu, rfl⟩

theorem mem_ball_iff_distanceToSet (hc : G.Connected) {A : Set V}
    (hA : A.Nonempty) (x : V) (r : ℝ) :
    x ∈ ball G A r ↔ (distanceToSet G A x : ℝ) ≤ r := by
  constructor
  · rintro ⟨u, hu, _, hd⟩
    have : (distanceToSet G A x : ℝ) ≤ G.dist x u := by exact_mod_cast distanceToSet_le hu
    exact this.trans (by simpa only [G.dist_comm] using hd)
  · intro hx
    obtain ⟨u, hu, hd⟩ := exists_distanceToSet hA x
    exact ⟨u, hu, hc u x, by rw [G.dist_comm, hd]; exact hx⟩

theorem subset_ball {A : Set V} {r : ℝ} (hr : 0 ≤ r) : A ⊆ ball G A r := by
  intro u hu
  exact ⟨u, hu, SimpleGraph.Reachable.refl u, by simpa using hr⟩

theorem ball_mono_radius {A : Set V} {r s : ℝ} (hrs : r ≤ s) :
    ball G A r ⊆ ball G A s := by
  rintro x ⟨u, hu, hc, hd⟩
  exact ⟨u, hu, hc, hd.trans hrs⟩

theorem ball_zero (A : Set V) : ball G A 0 = A := by
  apply Set.Subset.antisymm
  · rintro x ⟨u, hu, hc, hd⟩
    have hz : G.dist u x = 0 := by exact_mod_cast (le_antisymm hd (Nat.cast_nonneg _))
    exact hc.dist_eq_zero_iff.mp hz ▸ hu
  · exact subset_ball le_rfl

theorem ball_succ (A : Set V) (t : ℕ) :
    ball G A (t + 1) = ball G A t ∪ externalNeighborhood G (ball G A t) := by
  ext v
  constructor
  · intro hv
    by_cases ht : v ∈ ball G A t
    · exact Or.inl ht
    · right
      refine ⟨ht, ?_⟩
      obtain ⟨u, hu, hreach, hdist⟩ := hv
      obtain ⟨p, hp⟩ := hreach.symm.exists_walk_length_eq_dist
      cases p with
      | nil =>
        exact (ht (subset_ball (by positivity) hu)).elim
      | @cons v w u hvw p =>
        have hlen : p.length ≤ t := by
          rw [← G.dist_comm, ← hp] at hdist
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hdist
          exact_mod_cast (show (p.length : ℝ) ≤ t by linarith)
        refine ⟨w, ⟨u, hu, p.reverse.reachable, ?_⟩, hvw.symm⟩
        have hd : G.dist u w ≤ t :=
          (show G.dist u w ≤ p.length by simpa using SimpleGraph.dist_le p.reverse).trans hlen
        exact_mod_cast hd
  · rintro (hv | ⟨_, u, hu, huv⟩)
    · exact ball_mono_radius (by linarith) hv
    · obtain ⟨a, ha, hr, hd⟩ := hu
      refine ⟨a, ha, hr.trans huv.reachable, ?_⟩
      have htri := huv.reachable.dist_triangle_right a
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv] at htri
      have htriR : (G.dist a v : ℝ) ≤ G.dist a u + 1 := by exact_mod_cast htri
      linarith

theorem external_compl_ball_succ_subset (A : Set V) (t : ℕ) :
    externalNeighborhood G (ball G A (t + 1))ᶜ ⊆
      ball G A (t + 1) \ ball G A t := by
  rintro v ⟨hv, u, hu, huv⟩
  refine ⟨by simpa using hv, ?_⟩
  intro hvt
  apply hu
  rw [ball_succ]
  by_cases hut : u ∈ ball G A t
  · exact Or.inl hut
  · exact Or.inr ⟨hut, v, hvt, huv.symm⟩

theorem external_disjoint (A : Set V) : Disjoint A (externalNeighborhood G A) :=
  Set.disjoint_left.mpr fun _ ha hn => hn.1 ha

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `GraphHelpers.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} {G : SimpleGraph V}

theorem hasCliqueMinor_of_induce {A : Set V} {h : ℕ}
    (hm : HasCliqueMinor (G.induce A) h) : HasCliqueMinor G h := by
  classical
  obtain ⟨B, hne, hc, hd, ha⟩ := hm
  refine ⟨fun i => Subtype.val '' B i, fun i => (hne i).image _, ?_, ?_, ?_⟩
  · intro i
    let f : (G.induce A).induce (B i) →g G.induce (Subtype.val '' B i) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
        map_rel' := fun h => h }
    apply (hc i).map f
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  · intro i j hij
    exact (hd i j hij).image Subtype.val_injective.injOn
      (Set.subset_univ _) (Set.subset_univ _)
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := ha i j hij
    exact ⟨u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩, huv⟩

theorem componentVertices_ncard [Finite V] (Z : Finset V)
    (C : (G.induce ((Z : Set V)ᶜ)).ConnectedComponent) :
    (componentVertices G Z C).ncard = C.supp.ncard := by
  exact Set.ncard_image_of_injective _ Subtype.val_injective

theorem large_ball_of_component [Fintype V] (Z : Finset V) (D : ℝ)
    (C : (G.induce ((Z : Set V)ᶜ)).ConnectedComponent)
    (hdiam : HasWeakDiameter G (componentVertices G Z C) D)
    (hlarge : 2 * Fintype.card V ≤ 3 * C.supp.ncard) :
    ∃ v : V, 2 * Fintype.card V ≤ 3 * (ball G {v} D).ncard := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  refine ⟨v.val, hlarge.trans (Nat.mul_le_mul_left 3 ?_)⟩
  rw [← componentVertices_ncard Z C]
  apply Set.ncard_le_ncard (ht := Set.toFinite _)
  intro w hw
  exact ⟨v.val, rfl, hdiam v.val ⟨v, hv, rfl⟩ w hw⟩

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Extremal/ConnectedSets.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem induce_connected_image (f : G →g H) {A : Set V}
    (hc : (G.induce A).Connected) : (H.induce (f '' A)).Connected := by
  let g : G.induce A →g H.induce (f '' A) :=
    { toFun := fun x => ⟨f x, ⟨x, x.property, rfl⟩⟩
      map_rel' := fun h => f.map_adj h }
  apply hc.map g
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem induce_connected_lift {A : Set V} {B : Set A}
    (hc : ((G.induce A).induce B).Connected) :
    (G.induce (Subtype.val '' B)).Connected :=
  induce_connected_image (SimpleGraph.Embedding.induce A).toHom hc

theorem induce_connected_pullback {A K : Set V} (hKA : K ⊆ A)
    (hc : (G.induce K).Connected) :
    ((G.induce A).induce {x | x.val ∈ K}).Connected := by
  let f : G.induce K →g (G.induce A).induce {x | x.val ∈ K} :=
    { toFun := fun x => ⟨⟨x.val, hKA x.property⟩, x.property⟩
      map_rel' := fun h => h }
  apply hc.map f
  intro x
  exact ⟨⟨x.val.val, x.property⟩, by apply Subtype.ext; apply Subtype.ext; rfl⟩

theorem reachable_preserves {P : V → Prop}
    (hP : ∀ ⦃u v⦄, G.Adj u v → P u → P v)
    {u v : V} (hr : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | cons hadj p ih => exact ih (hP hadj hu)

/-- A connected set cannot cross a cut with no crossing edges. -/
theorem connected_closed_subset {K A : Set V} (hc : (G.induce K).Connected)
    (hne : (K ∩ A).Nonempty)
    (hclosed : ∀ u ∈ K ∩ A, ∀ v ∈ K, G.Adj u v → v ∈ A) : K ⊆ A := by
  obtain ⟨u, huK, huA⟩ := hne
  intro v hv
  exact reachable_preserves
    (G := G.induce K) (P := fun x => x.val ∈ A)
    (fun {x y} hxy hx => hclosed x.val ⟨x.property, hx⟩ y.val y.property hxy)
    (hc ⟨u, huK⟩ ⟨v, hv⟩) huA

/-- The vertices of a component after deleting a set, in the original type. -/
def deletedComponent (G : SimpleGraph V) (Z : Set V)
    (C : (G.induce Zᶜ).ConnectedComponent) : Set V := Subtype.val '' C.supp

theorem deletedComponent_connected (Z : Set V)
    (C : (G.induce Zᶜ).ConnectedComponent) :
    (G.induce (deletedComponent G Z C)).Connected :=
  induce_connected_lift C.connected_toSimpleGraph

theorem deletedComponent_subset (Z : Set V)
    (C : (G.induce Zᶜ).ConnectedComponent) : deletedComponent G Z C ⊆ Zᶜ := by
  rintro x ⟨v, _, rfl⟩
  exact v.property

theorem deletedComponent_ncard [Finite V] (Z : Set V)
    (C : (G.induce Zᶜ).ConnectedComponent) :
    (deletedComponent G Z C).ncard = C.supp.ncard :=
  Set.ncard_image_of_injective _ Subtype.val_injective

theorem deletedComponent_closed (Z : Set V)
    (C : (G.induce Zᶜ).ConnectedComponent) {u v : V}
    (hu : u ∈ deletedComponent G Z C) (hv : v ∉ Z) (huv : G.Adj u v) :
    v ∈ deletedComponent G Z C := by
  obtain ⟨u', hu', rfl⟩ := hu
  exact ⟨⟨v, hv⟩, C.mem_supp_of_adj_mem_supp hu' huv, rfl⟩

theorem connected_subset_deletedComponent {K Z : Set V}
    (hc : (G.induce K).Connected) (hKZ : K ⊆ Zᶜ) :
    ∃ C : (G.induce Zᶜ).ConnectedComponent, K ⊆ deletedComponent G Z C := by
  obtain ⟨u⟩ := hc.nonempty
  let u' : ↥(Zᶜ) := ⟨u.val, hKZ u.property⟩
  refine ⟨(G.induce Zᶜ).connectedComponentMk u', ?_⟩
  intro v hv
  refine ⟨⟨v, hKZ hv⟩, ?_, rfl⟩
  apply SimpleGraph.ConnectedComponent.sound
  exact (hc ⟨v, hv⟩ u).map (G.induceHomOfLE hKZ).toHom

/-- Supported walks are a convenient way to prove induced connectedness. -/
theorem connected_of_root_walks (A : Set V) (r : V) (hr : r ∈ A)
    (hwalk : ∀ x ∈ A, ∃ p : G.Walk r x, ∀ y ∈ p.support, y ∈ A) :
    (G.induce A).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨r, hr⟩, ?_⟩
  intro x
  obtain ⟨p, hp⟩ := hwalk x.val x.property
  exact (p.induce A hp).reachable

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Extremal/Configuration.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def neighborsIn (G : SimpleGraph V) (H C : Set V) : Set V :=
  {v | v ∈ H ∧ ∃ u ∈ C, G.Adj u v}

structure Configuration (G : SimpleGraph V) (h : ℕ) (ℓ a : ℝ) where
  region : Set V
  discarded : Set V
  branches : Finset (Set V)
  connected : (G.induce region).Connected
  heavy : 2 * Fintype.card V < 3 * region.ncard
  region_discarded : Disjoint region discarded
  branch_connected : ∀ C ∈ branches, (G.induce C).Connected
  region_branch : ∀ C ∈ branches, Disjoint region C
  discarded_branch : ∀ C ∈ branches, Disjoint discarded C
  branch_disjoint : (↑branches : Set (Set V)).Pairwise Disjoint
  branch_adjacent : ∀ C ∈ branches, ∀ D ∈ branches, C ≠ D →
    ∃ u ∈ C, ∃ v ∈ D, G.Adj u v
  boundary : ∀ u ∈ region, ∀ v, G.Adj u v → v ∉ region →
    v ∈ discarded ∨ ∃ C ∈ branches, v ∈ C
  budget : (region.ncard : ℝ) + ℓ * discarded.ncard ≤ Fintype.card V
  total_budget : (region.ncard : ℝ) + (∑ C ∈ branches, (C.ncard : ℝ)) +
    ℓ * discarded.ncard ≤ Fintype.card V
  branch_bound : ∀ C ∈ branches, (C.ncard : ℝ) ≤ a ∨
    ((neighborsIn G region C).ncard : ℝ) ≤ Fintype.card V / (h * ℓ)

omit [Fintype V] in
lemma connected_set_nonempty {A : Set V} (hc : (G.induce A).Connected) : A.Nonempty := by
  obtain ⟨u⟩ := hc.nonempty
  exact ⟨u, u.property⟩

lemma configuration_card_lt {h : ℕ} {ℓ a : ℝ}
    (D : Configuration G h ℓ a) (hm : ¬HasCliqueMinor G h) : D.branches.card < h := by
  classical
  by_contra! hh
  let e := (Fintype.equivFin ↥D.branches).symm
  let f : Fin h → ↥D.branches := fun i => e (Fin.castLE (by simpa using hh) i)
  have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective _)
  apply hm
  refine ⟨fun i => (f i).val, ?_, ?_, ?_, ?_⟩
  · intro i; exact connected_set_nonempty (D.branch_connected _ (f i).property)
  · intro i; exact D.branch_connected _ (f i).property
  · intro i j hij
    exact D.branch_disjoint (f i).property (f j).property
      (fun he => hij (hf (Subtype.ext he)))
  · intro i j hij
    exact D.branch_adjacent _ (f i).property _ (f j).property
      (fun he => hij (hf (Subtype.ext he)))

lemma ncard_biUnion_le (B : Finset (Set V)) (f : Set V → Set V) :
    (⋃ C ∈ B, f C).ncard ≤ ∑ C ∈ B, (f C).ncard := by
  classical
  have he : (⋃ C ∈ B, f C).toFinset = B.biUnion (fun C => (f C).toFinset) := by
    ext x; simp
  simpa only [Set.ncard_eq_toFinset_card', he] using
    (Finset.card_biUnion_le : (B.biUnion (fun C => (f C).toFinset)).card ≤
      ∑ C ∈ B, (f C).toFinset.card)

lemma exists_heavy_deleted {h : ℕ} {ℓ a p : ℝ}
    (hsep : ¬∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ (h + 1) * a + (p + 2) * Fintype.card V / ℓ)
    (Z : Set V) (hZ : (Z.ncard : ℝ) ≤
      (h + 1) * a + (p + 2) * Fintype.card V / ℓ) :
    ∃ C : (G.induce Zᶜ).ConnectedComponent,
      2 * Fintype.card V < 3 * (deletedComponent G Z C).ncard := by
  classical
  let S := Finset.univ.filter (fun x => x ∈ Z)
  have hcoe : (S : Set V) = Z := by ext x; simp [S]
  have hcard : S.card = Z.ncard := by rw [← hcoe, Set.ncard_coe_finset]
  have hn : ¬IsBalancedSeparator G S := fun hc =>
    hsep ⟨S, hc, by rwa [hcard]⟩
  unfold IsBalancedSeparator at hn
  have hn' : ¬∀ C : (G.induce Zᶜ).ConnectedComponent,
      3 * C.supp.ncard ≤ 2 * Fintype.card V := by
    rw [← hcoe]
    exact hn
  simp only [not_forall, not_le] at hn'
  simpa only [deletedComponent_ncard] using hn'

lemma initial_configuration {h : ℕ} {ℓ a p : ℝ} (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hsep : ¬∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ (h + 1) * a + (p + 2) * Fintype.card V / ℓ) :
    Nonempty (Configuration G h ℓ a) := by
  classical
  obtain ⟨C, hC⟩ := exists_heavy_deleted hsep (∅ : Set V) (by
    simp only [Set.ncard_empty, Nat.cast_zero]
    positivity)
  refine ⟨{ region := deletedComponent G ∅ C
            discarded := ∅
            branches := ∅
            connected := deletedComponent_connected _ C
            heavy := hC
            region_discarded := by simp
            branch_connected := by simp
            region_branch := by simp
            discarded_branch := by simp
            branch_disjoint := by simp
            branch_adjacent := by simp
            boundary := ?_
            budget := ?_
            total_budget := ?_
            branch_bound := by simp }⟩
  · intro u hu v huv hv
    exact (hv (deletedComponent_closed _ C hu (by simp) huv)).elim
  · simpa using (show ((deletedComponent G ∅ C).ncard : ℝ) ≤ Fintype.card V by exact_mod_cast (show (deletedComponent G ∅ C).ncard ≤ Fintype.card V by simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (deletedComponent G ∅ C)))
  · simpa using (show ((deletedComponent G ∅ C).ncard : ℝ) ≤ Fintype.card V by exact_mod_cast (show (deletedComponent G ∅ C).ncard ≤ Fintype.card V by simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (deletedComponent G ∅ C)))

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Extremal/Robustness.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma heavy_sets_intersect {A B : Set V}
    (hA : 2 * Fintype.card V < 3 * A.ncard)
    (hB : 2 * Fintype.card V < 3 * B.ncard) : (A ∩ B).Nonempty := by
  by_contra hn
  have hd : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)
  have he := Set.ncard_union_eq hd
  have hu := Set.ncard_le_card (A ∪ B)
  rw [Nat.card_eq_fintype_card, he] at hu
  omega

noncomputable def branchCut {h : ℕ} {ℓ a : ℝ}
    (D : Configuration G h ℓ a) (C : Set V) : Set V :=
  if (C.ncard : ℝ) ≤ a then C else neighborsIn G D.region C

lemma configuration_robust {h : ℕ} {ℓ a p : ℝ}
    (D : Configuration G h ℓ a) (hh : 0 < h) (hℓ : 0 < ℓ)
    (ha : 0 ≤ a) (hm : ¬HasCliqueMinor G h)
    (hsep : ¬∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ (h + 1) * a + (p + 2) * Fintype.card V / ℓ)
    (Y : Set V) (hY : (Y.ncard : ℝ) ≤ a + p * Fintype.card V / ℓ) :
    ∃ K : Set V, (G.induce K).Connected ∧
      2 * Fintype.card V < 3 * K.ncard ∧ K ⊆ D.region \ Y := by
  classical
  let F := ⋃ C ∈ D.branches, branchCut D C
  have hbpos : 0 ≤ (Fintype.card V : ℝ) / (h * ℓ) := by positivity
  have hb : ∀ C ∈ D.branches, ((branchCut D C).ncard : ℝ) ≤
      a + Fintype.card V / (h * ℓ) := by
    intro C hC
    unfold branchCut
    split_ifs with hs
    · linarith
    · have hc := (D.branch_bound C hC).resolve_left hs
      linarith
  have hq : (D.branches.card : ℝ) ≤ h := by
    exact_mod_cast (configuration_card_lt D hm).le
  have hF : (F.ncard : ℝ) ≤ h * a + Fintype.card V / ℓ := by
    have hs : (F.ncard : ℝ) ≤ ∑ C ∈ D.branches, ((branchCut D C).ncard : ℝ) := by
      exact_mod_cast ncard_biUnion_le D.branches (branchCut D)
    have ht := Finset.sum_le_sum hb
    have he : (h : ℝ) * (a + Fintype.card V / (h * ℓ)) =
        h * a + Fintype.card V / ℓ := by
      have hh' : (h : ℝ) ≠ 0 := by positivity
      field_simp
    calc
      (F.ncard : ℝ) ≤ ∑ C ∈ D.branches, ((branchCut D C).ncard : ℝ) := hs
      _ ≤ ∑ _C ∈ D.branches, (a + Fintype.card V / (h * ℓ)) := ht
      _ = D.branches.card * (a + Fintype.card V / (h * ℓ)) := by simp [mul_add]
      _ ≤ h * (a + Fintype.card V / (h * ℓ)) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := he
  have hX : (D.discarded.ncard : ℝ) ≤ Fintype.card V / ℓ := by
    apply (le_div_iff₀ hℓ).mpr
    nlinarith [D.budget, (show (0 : ℝ) ≤ D.region.ncard by positivity)]
  let Z := D.discarded ∪ F ∪ Y
  have hZ : (Z.ncard : ℝ) ≤ (h + 1) * a + (p + 2) * Fintype.card V / ℓ := by
    have h1 := Set.ncard_union_le D.discarded F
    have h2 := Set.ncard_union_le (D.discarded ∪ F) Y
    have h12 : (Z.ncard : ℝ) ≤ D.discarded.ncard + F.ncard + Y.ncard := by
      exact_mod_cast h2.trans (Nat.add_le_add_right h1 _)
    calc
      (Z.ncard : ℝ) ≤ D.discarded.ncard + F.ncard + Y.ncard := h12
      _ ≤ Fintype.card V / ℓ + (h * a + Fintype.card V / ℓ) +
          (a + p * Fintype.card V / ℓ) := by linarith
      _ = _ := by ring
  obtain ⟨C, hC⟩ := exists_heavy_deleted hsep Z hZ
  let K := deletedComponent G Z C
  have hc : (G.induce K).Connected := deletedComponent_connected _ C
  have havoid : K ⊆ Zᶜ := deletedComponent_subset _ C
  have hKH : K ⊆ D.region := by
    apply connected_closed_subset hc (heavy_sets_intersect hC D.heavy)
    intro u hu v hv huv
    by_contra hvH
    rcases D.boundary u hu.2 v huv hvH with hvX | ⟨B, hB, hvB⟩
    · exact havoid hv (Or.inl (Or.inl hvX))
    · by_cases hs : (B.ncard : ℝ) ≤ a
      · have hvF : v ∈ F := Set.mem_iUnion₂.mpr ⟨B, hB, by simpa [branchCut, hs] using hvB⟩
        exact havoid hv (Or.inl (Or.inr hvF))
      · have huF : u ∈ F := Set.mem_iUnion₂.mpr ⟨B, hB, by
          simp only [branchCut, if_neg hs, neighborsIn, Set.mem_setOf_eq]
          exact ⟨hu.2, v, hvB, huv.symm⟩⟩
        exact havoid hu.1 (Or.inl (Or.inr huF))
  exact ⟨K, hc, hC, fun x hx => ⟨hKH hx, fun hy => havoid hx (Or.inr hy)⟩⟩

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Extremal/Refine.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℕ} {ℓ a : ℝ}

omit [Fintype V] in
lemma neighborsIn_mono {H H' C : Set V} (hH : H' ⊆ H) :
    neighborsIn G H' C ⊆ neighborsIn G H C := fun _ hx => ⟨hH hx.1, hx.2⟩

/-- Shrink the active region, charging its new boundary to the discarded set. -/
noncomputable def Configuration.shrink (D : Configuration G h ℓ a)
    (H Y : Set V) (hH : H ⊆ D.region) (hY : Y ⊆ D.region)
    (hc : (G.induce H).Connected) (hh : 2 * Fintype.card V < 3 * H.ncard)
    (hHY : Disjoint H Y) (hℓ : 0 ≤ ℓ)
    (hb : ∀ u ∈ H, ∀ v ∈ D.region, G.Adj u v → v ∉ H → v ∈ Y)
    (hbudget : (H.ncard : ℝ) + ℓ * Y.ncard ≤ D.region.ncard) :
    Configuration G h ℓ a where
  region := H
  discarded := D.discarded ∪ Y
  branches := D.branches
  connected := hc
  heavy := hh
  region_discarded := by
    rw [Set.disjoint_union_right]
    exact ⟨D.region_discarded.mono_left hH, hHY⟩
  branch_connected := D.branch_connected
  region_branch := fun C hC => (D.region_branch C hC).mono_left hH
  discarded_branch := by
    intro C hC
    rw [Set.disjoint_union_left]
    exact ⟨D.discarded_branch C hC, (D.region_branch C hC).mono_left hY⟩
  branch_disjoint := D.branch_disjoint
  branch_adjacent := D.branch_adjacent
  boundary := by
    intro u hu v huv hv
    by_cases hvR : v ∈ D.region
    · exact Or.inl (Or.inr (hb u hu v hvR huv hv))
    · rcases D.boundary u (hH hu) v huv hvR with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
  budget := by
    have hu : ((D.discarded ∪ Y).ncard : ℝ) ≤ D.discarded.ncard + Y.ncard := by
      exact_mod_cast Set.ncard_union_le D.discarded Y
    have hm := mul_le_mul_of_nonneg_left hu hℓ
    linarith [D.budget]
  total_budget := by
    have hu : ((D.discarded ∪ Y).ncard : ℝ) ≤ D.discarded.ncard + Y.ncard := by
      exact_mod_cast Set.ncard_union_le D.discarded Y
    have hm := mul_le_mul_of_nonneg_left hu hℓ
    linarith [D.total_budget]
  branch_bound := by
    intro C hC
    rcases D.branch_bound C hC with hs | hs
    · exact Or.inl hs
    · right
      have hm : ((neighborsIn G H C).ncard : ℝ) ≤ (neighborsIn G D.region C).ncard := by
        exact_mod_cast Set.ncard_le_ncard (neighborsIn_mono hH)
      exact hm.trans hs

/-- A component of an induced graph after deleting `Y`, lifted to the ambient type. -/
def regionComponent (G : SimpleGraph V) (H Y : Set V)
    (C : ((G.induce H).induce {x | x.val ∉ Y}).ConnectedComponent) : Set V :=
  Subtype.val '' deletedComponent (G.induce H) {x | x.val ∈ Y} C

omit [Fintype V] in
lemma exists_region_component {H K Y : Set V} (hc : (G.induce K).Connected)
    (hK : K ⊆ H \ Y) :
    ∃ H' : Set V, K ⊆ H' ∧ H' ⊆ H \ Y ∧ (G.induce H').Connected ∧
      (∀ u ∈ H', ∀ v ∈ H, G.Adj u v → v ∉ H' → v ∈ Y) := by
  let K' : Set H := {x | x.val ∈ K}
  have hc' : ((G.induce H).induce K').Connected := induce_connected_pullback (fun _ hx => (hK hx).1) hc
  have hk' : K' ⊆ ({x : H | x.val ∈ Y} : Set H)ᶜ := fun _ hx => (hK hx).2
  obtain ⟨C, hC⟩ := connected_subset_deletedComponent hc' hk'
  let L := deletedComponent (G.induce H) {x | x.val ∈ Y} C
  refine ⟨Subtype.val '' L, ?_, ?_, induce_connected_lift (deletedComponent_connected _ C), ?_⟩
  · intro x hx; exact ⟨⟨x, (hK hx).1⟩, hC hx, rfl⟩
  · rintro x ⟨x', hx', rfl⟩
    exact ⟨x'.property, deletedComponent_subset _ C hx'⟩
  · rintro u ⟨u', hu', rfl⟩ v hv huv hn
    by_contra hvY
    exact hn ⟨⟨v, hv⟩, deletedComponent_closed _ C hu' hvY huv, rfl⟩

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Extremal/Minimal.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℕ} {ℓ a : ℝ}

noncomputable def Configuration.trim (D : Configuration G h ℓ a) :
    Configuration G h ℓ a := by
  classical
  exact { D with
    branches := D.branches.filter (fun C => (neighborsIn G D.region C).Nonempty)
    branch_connected := fun C hC => D.branch_connected C (Finset.mem_filter.mp hC).1
    region_branch := fun C hC => D.region_branch C (Finset.mem_filter.mp hC).1
    discarded_branch := fun C hC => D.discarded_branch C (Finset.mem_filter.mp hC).1
    branch_disjoint := fun C hC B hB hne => D.branch_disjoint
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hB).1 hne
    branch_adjacent := fun C hC B hB hne => D.branch_adjacent C
      (Finset.mem_filter.mp hC).1 B (Finset.mem_filter.mp hB).1 hne
    boundary := by
      intro u hu v huv hv
      rcases D.boundary u hu v huv hv with hx | ⟨C, hC, hvC⟩
      · exact Or.inl hx
      · exact Or.inr ⟨C, Finset.mem_filter.mpr ⟨hC, u, hu, v, hvC, huv.symm⟩, hvC⟩
    total_budget := by
      have hs : (∑ C ∈ D.branches.filter
          (fun C => (neighborsIn G D.region C).Nonempty), (C.ncard : ℝ)) ≤
          ∑ C ∈ D.branches, (C.ncard : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      linarith [D.total_budget]
    branch_bound := fun C hC => D.branch_bound C (Finset.mem_filter.mp hC).1 }

lemma minimal_configuration (hex : Nonempty (Configuration G h ℓ a)) :
    ∃ D : Configuration G h ℓ a,
      (∀ E : Configuration G h ℓ a, D.region.ncard ≤ E.region.ncard) ∧
      ∀ C ∈ D.branches, (neighborsIn G D.region C).Nonempty := by
  classical
  have hn : ∃ n : ℕ, ∃ D : Configuration G h ℓ a, D.region.ncard = n := by
    obtain ⟨D⟩ := hex
    exact ⟨_, D, rfl⟩
  obtain ⟨D, hD⟩ := Nat.find_spec hn
  refine ⟨D.trim, ?_, ?_⟩
  · intro E
    change D.region.ncard ≤ E.region.ncard
    rw [hD]
    exact Nat.find_min' hn ⟨E, rfl⟩
  · intro C hC
    exact (Finset.mem_filter.mp hC).2

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Extremal/Expansion.lean` -/



namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def internalBoundary (G : SimpleGraph V) (H A : Set V) : Set V :=
  neighborsIn G H A \ A

lemma heavy_avoids_cut {H A K : Set V}
    (hc : (G.induce K).Connected) (hk : 2 * Fintype.card V < 3 * K.ncard)
    (hK : K ⊆ H \ internalBoundary G H A)
    (hA : 3 * A.ncard ≤ 2 * Fintype.card V) : Disjoint K A := by
  apply Set.disjoint_left.mpr
  intro u hu huA
  have hKA : K ⊆ A := by
    apply connected_closed_subset hc ⟨u, hu, huA⟩
    intro x hx y hy hxy
    by_contra hyA
    exact (hK hy).2 ⟨⟨(hK hy).1, x, hx.2, hxy⟩, hyA⟩
  have hcard := Set.ncard_le_ncard hKA
  omega

lemma card_add_le_of_disjoint {A B H : Set V} (hA : A ⊆ H) (hB : B ⊆ H)
    (hd : Disjoint A B) : A.ncard + B.ncard ≤ H.ncard := by
  rw [← Set.ncard_union_eq hd]
  exact Set.ncard_le_ncard (Set.union_subset hA hB)

lemma minimal_expansion_ambient {h : ℕ} {ℓ a p : ℝ}
    (D : Configuration G h ℓ a)
    (hmin : ∀ E : Configuration G h ℓ a, D.region.ncard ≤ E.region.ncard)
    (hh : 0 < h) (hℓ : 1 ≤ ℓ) (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hm : ¬HasCliqueMinor G h)
    (hsep : ¬∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ (h + 1) * a + (p + 2) * Fintype.card V / ℓ)
    (A : Set V) (hAR : A ⊆ D.region) (hne : 0 < A.ncard)
    (hsize : 2 * A.ncard ≤ D.region.ncard) :
    (A.ncard : ℝ) / ℓ ≤ (internalBoundary G D.region A).ncard := by
  have hl : 0 < ℓ := by linarith
  by_contra! hbad
  let Y := internalBoundary G D.region A
  have hAn : A.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card A
  have hRn : D.region.ncard ≤ Fintype.card V := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card D.region
  have hY : (Y.ncard : ℝ) ≤ a + p * Fintype.card V / ℓ := by
    have han : (A.ncard : ℝ) ≤ Fintype.card V := by exact_mod_cast hAn
    have hnn : (0 : ℝ) ≤ Fintype.card V := by positivity
    have hn' : (Fintype.card V : ℝ) / ℓ ≤ p * Fintype.card V / ℓ := by
      apply div_le_div_of_nonneg_right _ hl.le
      nlinarith
    exact hbad.le.trans ((div_le_div_of_nonneg_right han hl.le).trans (by linarith))
  obtain ⟨K, hc, hk, hK⟩ := configuration_robust D hh hl ha hm hsep Y hY
  obtain ⟨H, hKH, hH, hcH, hbH⟩ := exists_region_component hc hK
  have hhH : 2 * Fintype.card V < 3 * H.ncard := by
    have h := Set.ncard_le_ncard hKH
    omega
  have hHA : Disjoint H A := heavy_avoids_cut hcH hhH hH (by omega)
  have hYsub : Y ⊆ D.region := fun _ hx => hx.1.1
  have hHY : Disjoint H Y := Set.disjoint_left.mpr (fun _ hx hy => (hH hx).2 hy)
  have hsum := card_add_le_of_disjoint (fun _ hx => (hH hx).1) hAR hHA
  have hbudget : (H.ncard : ℝ) + ℓ * Y.ncard ≤ D.region.ncard := by
    have ht : (Y.ncard : ℝ) * ℓ < A.ncard := (lt_div_iff₀ hl).mp hbad
    have hs : (H.ncard : ℝ) + A.ncard ≤ D.region.ncard := by exact_mod_cast hsum
    nlinarith
  have hminimal := hmin (D.shrink H Y (fun _ hx => (hH hx).1) hYsub hcH hhH hHY hl.le hbH hbudget)
  change D.region.ncard ≤ H.ncard at hminimal
  omega

omit [Fintype V] in
lemma lift_ncard {H : Set V} (A : Set H) : (Subtype.val '' A).ncard = A.ncard :=
  Set.ncard_image_of_injective _ Subtype.val_injective

omit [Fintype V] in
lemma lift_internalBoundary {H : Set V} (A : Set H) :
    Subtype.val '' externalNeighborhood (G.induce H) A =
      internalBoundary G H (Subtype.val '' A) := by
  ext v
  constructor
  · rintro ⟨v, ⟨hv, u, hu, huv⟩, rfl⟩
    refine ⟨⟨v.property, u.val, ⟨u, hu, rfl⟩, huv⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    exact hv (Subtype.ext he ▸ hw)
  · rintro ⟨⟨hvH, u, ⟨u', hu', rfl⟩, huv⟩, hv⟩
    refine ⟨⟨v, hvH⟩, ⟨?_, u', hu', huv⟩, rfl⟩
    exact fun hx => hv ⟨⟨v, hvH⟩, hx, rfl⟩

lemma minimal_expansion {h : ℕ} {ℓ a p : ℝ}
    (D : Configuration G h ℓ a)
    (hmin : ∀ E : Configuration G h ℓ a, D.region.ncard ≤ E.region.ncard)
    (hh : 0 < h) (hℓ : 1 ≤ ℓ) (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hm : ¬HasCliqueMinor G h)
    (hsep : ¬∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ (h + 1) * a + (p + 2) * Fintype.card V / ℓ) :
    @HasExpansion D.region (Fintype.ofFinite _) (G.induce D.region) ℓ := by
  intro A hne hsize
  have ht := minimal_expansion_ambient D hmin hh hℓ ha hp hm hsep
    (Subtype.val '' A) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    (by simpa only [lift_ncard] using hne)
    (by simpa only [lift_ncard, Set.fintypeCard_eq_ncard] using hsize)
  rwa [← lift_internalBoundary, lift_ncard, lift_ncard] at ht

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Basic.lean` -/



/-!
Weights of vertex sets and components of induced subgraphs, used throughout
the proof of Theorem 1 of `notes/adaptive_transport_draft.pdf`.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*}

/-- The total weight `f(A)` of a set of vertices. -/
noncomputable def wsum [Fintype V] (f : V → ℝ) (A : Set V) : ℝ :=
  ∑ v, A.indicator f v

/-- `P` is the vertex set of a component of the subgraph induced by `R`. -/
def IsPiece (G : SimpleGraph V) (R P : Set V) : Prop :=
  P ⊆ R ∧ P.Nonempty ∧ (G.induce P).Connected ∧
    ∀ u ∈ P, ∀ v ∈ R, G.Adj u v → v ∈ P

section Weights

variable [Fintype V] {f : V → ℝ} {A B : Set V}

lemma wsum_empty : wsum f ∅ = 0 := by
  simp [wsum]

lemma wsum_univ : wsum f Set.univ = ∑ v, f v := by
  simp [wsum]

lemma wsum_singleton (v : V) : wsum f {v} = f v := by
  classical
  simp [wsum, Set.indicator_apply]

lemma wsum_coe_finset (S : Finset V) : wsum f (S : Set V) = ∑ v ∈ S, f v := by
  classical
  simp [wsum, Set.indicator_apply, Finset.sum_ite_mem]

lemma wsum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ wsum f A :=
  Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun v _ => hf v) v

lemma wsum_pos (hf : ∀ v, 0 < f v) (hA : A.Nonempty) : 0 < wsum f A := by
  obtain ⟨v, hv⟩ := hA
  refine Finset.sum_pos' (fun w _ => Set.indicator_nonneg (fun w _ => (hf w).le) w)
    ⟨v, Finset.mem_univ v, ?_⟩
  rw [Set.indicator_of_mem hv]
  exact hf v

lemma wsum_mono (hf : ∀ v, 0 ≤ f v) (hAB : A ⊆ B) : wsum f A ≤ wsum f B :=
  Finset.sum_le_sum fun v _ => Set.indicator_le_indicator_of_subset hAB (fun v => hf v) v

lemma wsum_union (hAB : Disjoint A B) : wsum f (A ∪ B) = wsum f A + wsum f B := by
  simp only [wsum, Set.indicator_union_of_disjoint hAB, Finset.sum_add_distrib]

lemma wsum_union_le (hf : ∀ v, 0 ≤ f v) : wsum f (A ∪ B) ≤ wsum f A + wsum f B := by
  rw [← Set.union_diff_self, wsum_union Set.disjoint_sdiff_right]
  gcongr
  exact wsum_mono hf Set.diff_subset

lemma wsum_diff (hBA : B ⊆ A) : wsum f (A \ B) = wsum f A - wsum f B := by
  conv_rhs => rw [← Set.diff_union_of_subset hBA, wsum_union Set.disjoint_sdiff_left]
  ring

lemma wsum_compl : wsum f Aᶜ = wsum f Set.univ - wsum f A := by
  rw [← wsum_diff (Set.subset_univ A), Set.compl_eq_univ_diff]

lemma wsum_add (g : V → ℝ) : wsum (f + g) A = wsum f A + wsum g A := by
  simp only [wsum, Set.indicator_add', Pi.add_apply, Finset.sum_add_distrib]

lemma wsum_smul (t : ℝ) : wsum (fun v => t * f v) A = t * wsum f A := by
  simp only [wsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ A <;> simp [hv]

lemma wsum_le_wsum (g : V → ℝ) (hfg : ∀ v ∈ A, f v ≤ g v) : wsum f A ≤ wsum g A :=
  Finset.sum_le_sum fun v _ => by
    by_cases hv : v ∈ A <;> simp [hv, hfg]

/-- Weights of sets in a subtype are weights of their images. -/
lemma wsum_subtype {R : Set V} [Fintype R] (A : Set R) :
    wsum (fun x : R => f x) A = wsum f (Subtype.val '' A) := by
  classical
  unfold wsum
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ R) ((Subtype.val '' A).indicator f)]
  have h0 : ∑ x : {x // x ∉ R}, (Subtype.val '' A).indicator f x = 0 := by
    refine Finset.sum_eq_zero fun x _ => Set.indicator_of_notMem ?_ _
    rintro ⟨y, _, hy⟩
    exact x.property (hy ▸ y.property)
  rw [h0, add_zero]
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun x _ => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_image_of_mem _ hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
    rintro ⟨y, hy, hyx⟩
    exact hx (Subtype.val_injective hyx ▸ hy)

end Weights

section Pieces

variable {G : SimpleGraph V}

lemma IsPiece.subset_of_connected {R P K : Set V} (hP : IsPiece G R P)
    (hK : (G.induce K).Connected) (hKR : K ⊆ R) (hKP : (K ∩ P).Nonempty) :
    K ⊆ P :=
  connected_closed_subset hK hKP fun _ hu v hv huv => hP.2.2.2 _ hu.2 v (hKR hv) huv

lemma exists_piece_superset {R K : Set V} (hK : (G.induce K).Connected) (hKR : K ⊆ R) :
    ∃ P, IsPiece G R P ∧ K ⊆ P := by
  obtain ⟨C, hC⟩ := connected_subset_deletedComponent (Z := Rᶜ) hK (by rwa [compl_compl])
  refine ⟨deletedComponent G Rᶜ C, ⟨?_, C.nonempty_supp.image _,
    deletedComponent_connected _ C, fun _ hu v hv huv => ?_⟩, hC⟩
  · simpa using deletedComponent_subset Rᶜ C
  · exact deletedComponent_closed Rᶜ C hu (by simpa using hv) huv

lemma isPiece_deletedComponent (Z : Set V) (C : (G.induce Zᶜ).ConnectedComponent) :
    IsPiece G Zᶜ (deletedComponent G Z C) :=
  ⟨deletedComponent_subset Z C, C.nonempty_supp.image _, deletedComponent_connected Z C,
    fun _ hu _ hv huv => deletedComponent_closed Z C hu hv huv⟩

/-- Every vertex of a piece's image lies in a component after deletion. -/
lemma IsPiece.eq_deletedComponent {Z P : Set V} (hP : IsPiece G Zᶜ P) :
    ∃ C : (G.induce Zᶜ).ConnectedComponent, P = deletedComponent G Z C := by
  obtain ⟨C, hC⟩ := connected_subset_deletedComponent hP.2.2.1 hP.1
  refine ⟨C, hC.antisymm (hP.subset_of_connected (deletedComponent_connected Z C)
    (deletedComponent_subset Z C) ?_)⟩
  obtain ⟨v, hv⟩ := hP.2.1
  exact ⟨v, hC hv, hv⟩

end Pieces

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Arrival.lean` -/



/-!
Vertex-weighted walks (Section 2 of `notes/adaptive_transport_draft.pdf`).

`arrival H c U v` is the arrival distance `a_U(v)`: the least total vertex cost
of a walk from `U` to `v`, excluding its first vertex. `cdist H c` is the
metric `d_c` with edge lengths `c u + c v`; for a walk, its length equals
`2 * walkCost c p + c x - c y`.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {W : Type*}

/-- Vertex cost of a walk, with multiplicity, excluding its first vertex. -/
def walkCost {H : SimpleGraph W} (c : W → ℝ) {u v : W} (p : H.Walk u v) : ℝ :=
  (p.support.tail.map c).sum

/-- The arrival distance `a_U(v)`. -/
noncomputable def arrival (H : SimpleGraph W) (c : W → ℝ) (U : Set W) (v : W) : ℝ :=
  sInf {x | ∃ u ∈ U, ∃ p : H.Walk u v, walkCost c p = x}

/-- The arrival ball `A_U(r)`. -/
def arrivalBall (H : SimpleGraph W) (c : W → ℝ) (U : Set W) (r : ℝ) : Set W :=
  {v | arrival H c U v ≤ r}

/-- The shortest-path metric `d_c` with edge lengths `c u + c v`. -/
noncomputable def cdist (H : SimpleGraph W) (c : W → ℝ) (x y : W) : ℝ :=
  sInf {d | ∃ p : H.Walk x y, 2 * walkCost c p + c x - c y = d}

variable {H : SimpleGraph W} {c : W → ℝ}

section Walks

lemma map_nonneg (hc : ∀ v, 0 ≤ c v) (l : List W) : ∀ x ∈ l.map c, 0 ≤ x := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact hc y

/-- A sum over a duplicate-free sublist-like list is at most the full sum. -/
lemma sum_map_le_of_nodup_subset {l₁ l₂ : List W} (hc : ∀ v, 0 ≤ c v) (hd : l₁.Nodup)
    (hs : l₁ ⊆ l₂) : (l₁.map c).sum ≤ (l₂.map c).sum := by
  obtain ⟨l, hl, hsub⟩ := hd.subperm hs
  rw [← (hl.map c).sum_eq]
  exact (hsub.map c).sum_le_sum (map_nonneg hc _)

lemma walkCost_add_eq {u v : W} (p : H.Walk u v) :
    walkCost c p + c u = (p.support.map c).sum := by
  rw [walkCost]
  conv_rhs => rw [← p.cons_tail_support]
  rw [List.map_cons, List.sum_cons, add_comm]

@[simp]
lemma walkCost_nil {u : W} : walkCost c (SimpleGraph.Walk.nil : H.Walk u u) = 0 := by
  simp [walkCost]

@[simp]
lemma walkCost_cons {u v w : W} (h : H.Adj u v) (p : H.Walk v w) :
    walkCost c (SimpleGraph.Walk.cons h p) = c v + walkCost c p := by
  rw [walkCost, SimpleGraph.Walk.support_cons, List.tail_cons, ← walkCost_add_eq, add_comm]

lemma walkCost_append {u v w : W} (p : H.Walk u v) (q : H.Walk v w) :
    walkCost c (p.append q) = walkCost c p + walkCost c q := by
  simp only [walkCost, SimpleGraph.Walk.support_append,
    List.tail_append_of_ne_nil p.support_ne_nil, List.map_append, List.sum_append]

lemma walkCost_reverse {u v : W} (p : H.Walk u v) :
    walkCost c p.reverse = walkCost c p + c u - c v := by
  have h1 := walkCost_add_eq (c := c) p
  have h2 := walkCost_add_eq (c := c) p.reverse
  rw [SimpleGraph.Walk.support_reverse, List.map_reverse, List.sum_reverse] at h2
  linarith

lemma le_walkCost_of_mem_tail (hc : ∀ v, 0 ≤ c v) {u v w : W} (p : H.Walk u v)
    (hw : w ∈ p.support.tail) : c w ≤ walkCost c p :=
  List.single_le_sum (map_nonneg hc _) _ (List.mem_map_of_mem hw)

lemma le_walkCost_end (hc : ∀ v, 0 ≤ c v) {u v : W} (p : H.Walk u v) :
    c v ≤ walkCost c p + c u := by
  by_cases huv : u = v
  · subst huv
    have : 0 ≤ (p.support.tail.map c).sum := List.sum_nonneg (map_nonneg hc _)
    rw [walkCost]; linarith
  · have := le_walkCost_of_mem_tail hc p (p.end_mem_tail_support_of_ne huv)
    linarith [hc u]

lemma walkCost_bypass_le [DecidableEq W] (hc : ∀ v, 0 ≤ c v) {u v : W} (p : H.Walk u v) :
    walkCost c p.bypass ≤ walkCost c p := by
  have hnd := p.bypass_isPath.support_nodup
  rw [(p.bypass.cons_tail_support).symm, List.nodup_cons] at hnd
  apply sum_map_le_of_nodup_subset hc hnd.2
  intro x hx
  have hx' : x ∈ p.support := p.support_bypass_subset (by
    rw [(p.bypass.cons_tail_support).symm]; exact List.mem_cons_of_mem _ hx)
  rw [(p.cons_tail_support).symm, List.mem_cons] at hx'
  rcases hx' with rfl | hx'
  · exact absurd hx hnd.1
  · exact hx'

lemma walkCost_takeUntil_le [DecidableEq W] (hc : ∀ v, 0 ≤ c v) {u v w : W} (p : H.Walk u v)
    (hw : w ∈ p.support) : walkCost c (p.takeUntil w hw) ≤ walkCost c p := by
  conv_rhs => rw [← p.take_spec hw]
  rw [walkCost_append]
  have : 0 ≤ walkCost c (p.dropUntil w hw) := List.sum_nonneg (map_nonneg hc _)
  linarith

/-- Minimization over walks ending at `v` and starting in `U`, for costs that do not
increase when the walk is replaced by a path. -/
lemma exists_walk_min [Finite W] (U : Set W) (v : W) (hne : ∃ u ∈ U, Nonempty (H.Walk u v))
    (g : ∀ u, H.Walk u v → ℝ) (hg : ∀ u (p : H.Walk u v), ∃ q : H.Walk u v, q.IsPath ∧ g u q ≤ g u p) :
    ∃ u ∈ U, ∃ p : H.Walk u v, ∀ u' ∈ U, ∀ q : H.Walk u' v, g u p ≤ g u' q := by
  classical
  have := Fintype.ofFinite W
  let s : Set (Σ u, H.Path u v) := {x | x.1 ∈ U}
  obtain ⟨u, hu, ⟨p⟩⟩ := hne
  obtain ⟨q, hq, -⟩ := hg u p
  obtain ⟨⟨a, b⟩, ha, hmin⟩ :=
    s.exists_min_image (fun x => g x.1 x.2.1) s.toFinite ⟨⟨u, ⟨q, hq⟩⟩, hu⟩
  refine ⟨a, ha, b.1, fun u' hu' q' => ?_⟩
  obtain ⟨r, hr, hrq⟩ := hg u' q'
  exact (hmin ⟨u', ⟨r, hr⟩⟩ hu').trans hrq

lemma walkCost_nonneg (hc : ∀ v, 0 ≤ c v) {u v : W} (p : H.Walk u v) :
    0 ≤ walkCost c p :=
  List.sum_nonneg (map_nonneg hc _)

/-- Vertex cost of the support of a walk, including its first vertex. -/
lemma wsum_support_le [Fintype W] (hc : ∀ v, 0 ≤ c v) {u v : W} (p : H.Walk u v) :
    wsum c {w | w ∈ p.support} ≤ walkCost c p + c u := by
  classical
  have hd : p.support.dedup.toFinset = p.support.toFinset := by ext; simp
  rw [walkCost_add_eq, ← List.coe_toFinset, wsum_coe_finset, ← hd,
    List.sum_toFinset _ p.support.nodup_dedup]
  exact (p.support.dedup_sublist.map c).sum_le_sum (map_nonneg hc _)

lemma support_connected {u v : W} (p : H.Walk u v) :
    (H.induce {w | w ∈ p.support}).Connected :=
  p.connected_induce_support

end Walks

section Arrival

variable {U : Set W}

lemma arrival_le_walkCost (hc : ∀ v, 0 ≤ c v) {u v : W} (hu : u ∈ U) (p : H.Walk u v) :
    arrival H c U v ≤ walkCost c p :=
  csInf_le ⟨0, by rintro _ ⟨_, _, q, rfl⟩; exact walkCost_nonneg hc q⟩ ⟨u, hu, p, rfl⟩

lemma arrival_nonneg (hc : ∀ v, 0 ≤ c v) (v : W) : 0 ≤ arrival H c U v :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, q, rfl⟩; exact walkCost_nonneg hc q)

lemma arrival_of_mem (hc : ∀ v, 0 ≤ c v) {u : W} (hu : u ∈ U) : arrival H c U u = 0 :=
  le_antisymm (by simpa using arrival_le_walkCost (H := H) hc hu SimpleGraph.Walk.nil)
    (arrival_nonneg hc u)

/-- An arrival-minimizing walk; all of its vertices arrive no later. -/
lemma exists_walk_arrival [Finite W] (hH : H.Connected) (hU : U.Nonempty)
    (hc : ∀ v, 0 ≤ c v) (v : W) :
    ∃ u ∈ U, ∃ p : H.Walk u v, walkCost c p = arrival H c U v ∧
      ∀ w ∈ p.support, arrival H c U w ≤ arrival H c U v := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨u, hu, p, hp⟩ := exists_walk_min (H := H) U v ⟨u₀, hu₀, hH.preconnected u₀ v⟩
    (fun _ p => walkCost c p) (fun _ p => ⟨p.bypass, p.bypass_isPath, walkCost_bypass_le hc p⟩)
  have hpa : walkCost c p = arrival H c U v := by
    refine le_antisymm (le_csInf ⟨_, u, hu, p, rfl⟩ ?_) (arrival_le_walkCost hc hu p)
    rintro _ ⟨u', hu', q, rfl⟩
    exact hp u' hu' q
  refine ⟨u, hu, p, hpa, fun w hw => ?_⟩
  rw [← hpa]
  exact (arrival_le_walkCost hc hu _).trans (walkCost_takeUntil_le hc p hw)

lemma arrival_le_of_adj (hH : H.Connected) (hU : U.Nonempty) (hc : ∀ v, 0 ≤ c v)
    {u v : W} (huv : H.Adj u v) : arrival H c U v ≤ arrival H c U u + c v := by
  obtain ⟨u₀, hu₀⟩ := hU
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, u₀, hu₀, (hH.preconnected u₀ u).some, rfl⟩ ?_
  rintro _ ⟨u', hu', p, rfl⟩
  have := arrival_le_walkCost (H := H) (U := U) hc hu' (p.concat huv)
  rw [SimpleGraph.Walk.concat_eq_append, walkCost_append, walkCost_cons, walkCost_nil] at this
  linarith

lemma le_arrival_of_not_mem [Finite W] (hH : H.Connected) (hU : U.Nonempty)
    (hc : ∀ v, 0 ≤ c v) {v : W} (hv : v ∉ U) : c v ≤ arrival H c U v := by
  obtain ⟨u₀, hu₀⟩ := hU
  refine le_csInf ⟨_, u₀, hu₀, (hH.preconnected u₀ v).some, rfl⟩ ?_
  rintro _ ⟨u, hu, p, rfl⟩
  exact le_walkCost_of_mem_tail hc p
    (p.end_mem_tail_support_of_ne (by rintro rfl; exact hv hu))

lemma arrivalBall_mono {r s : ℝ} (hrs : r ≤ s) :
    arrivalBall H c U r ⊆ arrivalBall H c U s :=
  fun _ hv => le_trans hv hrs

lemma subset_arrivalBall (hc : ∀ v, 0 ≤ c v) {r : ℝ} (hr : 0 ≤ r) :
    U ⊆ arrivalBall H c U r := fun _ hu => by
  simp only [arrivalBall, Set.mem_setOf_eq, arrival_of_mem hc hu, hr]

/-- Equation (2), in the direction used: frontier vertices of an arrival ball. -/
lemma mem_frontier (hH : H.Connected) (hU : U.Nonempty) (hc : ∀ v, 0 ≤ c v)
    {r : ℝ} {v : W} (hv : v ∈ externalNeighborhood H (arrivalBall H c U r)) :
    r < arrival H c U v ∧ arrival H c U v ≤ r + c v := by
  obtain ⟨hvA, u, hu, huv⟩ := hv
  exact ⟨lt_of_not_ge hvA, (arrival_le_of_adj hH hU hc huv).trans (by
    simp only [arrivalBall, Set.mem_setOf_eq] at hu; linarith)⟩

/-- Every vertex of an arrival ball is reached from `U` inside the ball. -/
lemma exists_walk_in_arrivalBall [Finite W] (hH : H.Connected) (hU : U.Nonempty)
    (hc : ∀ v, 0 ≤ c v) {r : ℝ} {v : W} (hv : v ∈ arrivalBall H c U r) :
    ∃ u ∈ U, ∃ p : H.Walk u v, ∀ w ∈ p.support, w ∈ arrivalBall H c U r := by
  obtain ⟨u, hu, p, -, hp⟩ := exists_walk_arrival hH hU hc v
  exact ⟨u, hu, p, fun w hw => (hp w hw).trans hv⟩

end Arrival

section Metric

lemma cdist_expr_nonneg (hc : ∀ v, 0 ≤ c v) {x y : W} (p : H.Walk x y) :
    0 ≤ 2 * walkCost c p + c x - c y := by
  linarith [le_walkCost_end hc p, walkCost_nonneg hc p]

lemma cdist_le (hc : ∀ v, 0 ≤ c v) {x y : W} (p : H.Walk x y) :
    cdist H c x y ≤ 2 * walkCost c p + c x - c y :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact cdist_expr_nonneg hc q⟩ ⟨p, rfl⟩

lemma exists_walk_cdist [Finite W] (hH : H.Connected) (hc : ∀ v, 0 ≤ c v) (x y : W) :
    ∃ p : H.Walk x y, 2 * walkCost c p + c x - c y = cdist H c x y := by
  classical
  obtain ⟨u, hu, p, hp⟩ := exists_walk_min (H := H) {x} y ⟨x, rfl, hH.preconnected x y⟩
    (fun u p => 2 * walkCost c p + c u - c y)
    (fun _ p => ⟨p.bypass, p.bypass_isPath, by linarith [walkCost_bypass_le hc p]⟩)
  obtain rfl : u = x := hu
  refine ⟨p, le_antisymm (le_csInf ⟨_, p, rfl⟩ ?_) (cdist_le hc p)⟩
  rintro _ ⟨q, rfl⟩
  exact hp u rfl q

lemma cdist_self (hc : ∀ v, 0 ≤ c v) (x : W) : cdist H c x x = 0 :=
  le_antisymm (by simpa using cdist_le (H := H) hc (SimpleGraph.Walk.nil : H.Walk x x))
    (Real.sInf_nonneg (by rintro _ ⟨q, rfl⟩; exact cdist_expr_nonneg hc q))

lemma cdist_nonneg (hc : ∀ v, 0 ≤ c v) (x y : W) :
    0 ≤ cdist H c x y :=
  Real.sInf_nonneg (by rintro _ ⟨q, rfl⟩; exact cdist_expr_nonneg hc q)

lemma cdist_comm (x y : W) :
    cdist H c x y = cdist H c y x := by
  have key : ∀ {a b : W} (p : H.Walk a b),
      2 * walkCost c p.reverse + c b - c a = 2 * walkCost c p + c a - c b := by
    intro a b p
    rw [walkCost_reverse]
    ring
  unfold cdist
  congr 1
  ext d
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, key p⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.reverse, key p⟩

lemma cdist_triangle [Finite W] (hH : H.Connected) (hc : ∀ v, 0 ≤ c v) (x y z : W) :
    cdist H c x z ≤ cdist H c x y + cdist H c y z := by
  obtain ⟨p, hp⟩ := exists_walk_cdist hH hc x y
  obtain ⟨q, hq⟩ := exists_walk_cdist hH hc y z
  have := cdist_le hc (p.append q)
  rw [walkCost_append] at this
  linarith

/-- A `d_c`-Lipschitz function grows by at most `2 a_U(v) + c u - c v` from `U`. -/
lemma exists_lipschitz_arrival [Finite W] (hH : H.Connected) {U : Set W} (hU : U.Nonempty)
    (hc : ∀ v, 0 ≤ c v) {f : W → ℝ} (hf : ∀ x y, f x - f y ≤ cdist H c x y) (v : W) :
    ∃ u ∈ U, f v - f u ≤ 2 * arrival H c U v + c u - c v := by
  obtain ⟨u, hu, p, hp, -⟩ := exists_walk_arrival hH hU hc v
  refine ⟨u, hu, (hf v u).trans ?_⟩
  rw [cdist_comm, ← hp]
  exact cdist_le hc p

end Metric

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Concentration.lean` -/



/-!
Section 2 of `notes/adaptive_transport_draft.pdf`: inequality (3), the
halving estimate (4), and Lemma 5 (weighted concentration).

The expansion hypothesis (1) is written multiplicatively:
`η(A) ≤ ℓ c(N_H(A))` whenever `0 < η(A)` and `2 η(A) ≤ η(H)`.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

open MeasureTheory in
/-- The integration step behind (3): a pointwise lower bound on a sum of
weighted interval indicators bounds the weighted overlap lengths. -/
theorem interval_cover {ι : Type*} [Fintype ι] (w p q : ι → ℝ)
    (s t K : ℝ) (hst : s ≤ t)
    (hK : ∀ r, s ≤ r → r < t → K ≤ ∑ i, if p i ≤ r ∧ r < q i then w i else 0) :
    K * (t - s) ≤ ∑ i, w i * max 0 (min (q i) t - max (p i) s) := by
  have hind : ∀ i, (fun r : ℝ => if p i ≤ r ∧ r < q i then w i else 0) =
      (Set.Ico (p i) (q i)).indicator (fun _ => w i) := by
    intro i; funext r; simp [Set.indicator_apply, Set.mem_Ico]
  have hint : ∀ i, IntegrableOn (fun r : ℝ => if p i ≤ r ∧ r < q i then w i else 0)
      (Set.Ico s t) volume := by
    intro i; rw [hind i]
    exact (integrableOn_const (by simp)).indicator measurableSet_Ico
  have h1 : ∫ r in Set.Ico s t, K = K * (t - s) := by
    rw [setIntegral_const]; simp [hst, mul_comm]
  have h2 : ∀ i, ∫ r in Set.Ico s t, (if p i ≤ r ∧ r < q i then w i else 0) =
      w i * max 0 (min (q i) t - max (p i) s) := by
    intro i
    rw [hind i, integral_indicator_const _ measurableSet_Ico]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico,
      Real.volume_Ico, ENNReal.toReal_ofReal', smul_eq_mul, mul_comm, max_comm]
  calc K * (t - s) = ∫ r in Set.Ico s t, K := h1.symm
    _ ≤ ∫ r in Set.Ico s t, ∑ i, (if p i ≤ r ∧ r < q i then w i else 0) := by
        apply setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_finsetSum _ fun i _ => hint i) measurableSet_Ico
        intro r hr; exact hK r hr.1 hr.2
    _ = ∑ i, ∫ r in Set.Ico s t, (if p i ≤ r ∧ r < q i then w i else 0) :=
        integral_finsetSum _ fun i _ => hint i
    _ = _ := Finset.sum_congr rfl fun i _ => h2 i

/-- The layer-cake bound behind Lemma 5, truncated at `N` layers. -/
lemma sq_min_le_steps {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 ≤ t) (N : ℕ) :
    min t ((4 * N + 1) * ℓ) ^ 2 ≤
      ℓ ^ 2 * (1 + ∑ j ∈ Finset.range N,
        (32 * (j : ℝ) + 24) * if (4 * (j : ℝ) + 1) * ℓ < t then 1 else 0) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Finset.range_zero,
      Finset.sum_empty, add_zero, mul_one]
    exact pow_le_pow_left₀ (le_min ht hℓ.le) (min_le_right _ _) 2
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    split_ifs with h
    · have hm : min t ((4 * (N : ℝ) + 1) * ℓ) = (4 * N + 1) * ℓ := min_eq_right h.le
      rw [hm] at ih
      have h0 : 0 ≤ min t ((4 * ((N : ℝ) + 1) + 1) * ℓ) := le_min ht (by positivity)
      have h1 : min t ((4 * ((N : ℝ) + 1) + 1) * ℓ) ≤ (4 * ((N : ℝ) + 1) + 1) * ℓ :=
        min_le_right _ _
      nlinarith [mul_le_mul h1 h1 h0 (by positivity)]
    · push Not at h
      have hm : min t ((4 * (N : ℝ) + 1) * ℓ) = t := min_eq_left h
      have hm' : min t ((4 * ((N : ℝ) + 1) + 1) * ℓ) = t := min_eq_left (by nlinarith)
      rw [hm] at ih; rw [hm']; linarith

/-- Partial sums of `∑ (32 j + 24) 2^{-j} = 112`. -/
lemma sum_steps_eq (N : ℕ) :
    ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) / 2 ^ j = 112 - (64 * N + 112) / 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

lemma sum_steps_le (N : ℕ) : ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) / 2 ^ j ≤ 112 := by
  rw [sum_steps_eq]
  have : 0 ≤ (64 * (N : ℝ) + 112) / 2 ^ N := by positivity
  linarith

/-- The variance is at most the second moment about any point. -/
lemma variance_le_moment {W : Type*} [Fintype W] (π f : W → ℝ) (hπ : ∑ x, π x = 1) (m : ℝ) :
    ∑ x, π x * (f x - ∑ y, π y * f y) ^ 2 ≤ ∑ x, π x * (f x - m) ^ 2 := by
  set μ := ∑ y, π y * f y
  have h : ∑ x, π x * (f x - m) ^ 2 =
      ∑ x, π x * (f x - μ) ^ 2 + (μ - m) * (2 * ∑ x, π x * f x - (μ + m) * ∑ x, π x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h, hπ]
  nlinarith [sq_nonneg (μ - m)]

/-- A weighted median. -/
lemma exists_median {W : Type*} [Fintype W] [Nonempty W] {η : W → ℝ} (hη : ∀ v, 0 ≤ η v)
    (f : W → ℝ) : ∃ m, wsum η Set.univ ≤ 2 * wsum η {x | f x ≤ m} ∧
      wsum η Set.univ ≤ 2 * wsum η {x | m ≤ f x} := by
  classical
  set S := Finset.univ.filter fun x => wsum η Set.univ ≤ 2 * wsum η {y | f y ≤ f x}
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := Finite.exists_max f
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : {y | f y ≤ f x} = Set.univ := Set.eq_univ_of_forall hx
    rw [this]; linarith [wsum_nonneg (A := Set.univ) hη]
  obtain ⟨x0, hx0S, hx0⟩ := S.exists_min_image f hS
  refine ⟨f x0, (Finset.mem_filter.mp hx0S).2, ?_⟩
  by_contra hlt
  push Not at hlt
  have hcompl : {x | f x0 ≤ f x}ᶜ = {x | f x < f x0} := by
    ext x; simp
  have hlow : wsum η Set.univ < 2 * wsum η {x | f x < f x0} := by
    rw [← hcompl, wsum_compl]; linarith
  have hne : (Finset.univ.filter fun x => f x < f x0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have : {x | f x < f x0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
      hemp (Finset.mem_univ x) hx
    rw [this, wsum_empty] at hlow
    linarith [wsum_nonneg (A := Set.univ) hη]
  obtain ⟨y, hyF, hy⟩ := Finset.exists_max_image _ f hne
  have hyx : f y < f x0 := (Finset.mem_filter.mp hyF).2
  have hset : {x | f x ≤ f y} = {x | f x < f x0} := by
    ext x
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h => h.trans_lt hyx,
      fun h => hy x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hset]; exact hlow.le⟩
  exact absurd (hx0 y hyS) (not_le.mpr hyx)

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {c η : W → ℝ} {ℓ : ℝ}
  {U : Set W}

/-- Inequality (3), integrated against a lower bound on frontier costs. -/
theorem frontier_integral (hH : H.Connected) (hU : U.Nonempty) (hℓ : 0 < ℓ)
    (hc : ∀ v, 0 < c v) (hcℓ : ∀ v, c v ≤ ℓ) (hη : ∀ v, c v ^ 2 ≤ η v) (s K : ℝ)
    (hK : ∀ r, s ≤ r → r ≤ s + ℓ →
      K ≤ wsum c (externalNeighborhood H (arrivalBall H c U r))) :
    ℓ * K ≤ wsum η (arrivalBall H c U (s + 2 * ℓ) \ arrivalBall H c U s) := by
  have hc0 : ∀ v, 0 ≤ c v := fun v => (hc v).le
  set a := arrival H c U with ha
  have key := interval_cover c (fun v => a v - c v) a s (s + ℓ) K (by linarith)
    (fun r hr1 hr2 => by
      refine (hK r hr1 hr2.le).trans ?_
      unfold wsum
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : v ∈ externalNeighborhood H (arrivalBall H c U r)
      · have := mem_frontier hH hU hc0 hv
        rw [Set.indicator_of_mem hv, if_pos ⟨by linarith, this.1⟩]
      · rw [Set.indicator_of_notMem hv]
        split_ifs
        · exact hc0 v
        · exact le_rfl)
  rw [show s + ℓ - s = ℓ by ring, mul_comm] at key
  refine key.trans ?_
  unfold wsum
  refine Finset.sum_le_sum fun v _ => ?_
  set o := max 0 (min (a v) (s + ℓ) - max (a v - c v) s)
  have ho0 : 0 ≤ o := le_max_left _ _
  rcases ho0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact Set.indicator_nonneg (fun v _ => (sq_nonneg _).trans (hη v)) v
  · have hpos' : 0 < min (a v) (s + ℓ) - max (a v - c v) s := by
      by_contra hn; push Not at hn
      exact absurd hpos (not_lt.mpr (max_le le_rfl hn))
    have h1 := min_le_left (a v) (s + ℓ)
    have h2 := min_le_right (a v) (s + ℓ)
    have h3 := le_max_left (a v - c v) s
    have h4 := le_max_right (a v - c v) s
    have hmem : v ∈ arrivalBall H c U (s + 2 * ℓ) \ arrivalBall H c U s := by
      refine ⟨?_, ?_⟩
      · show a v ≤ s + 2 * ℓ
        linarith [hcℓ v]
      · show ¬ a v ≤ s
        intro h; linarith
    have hoc : o ≤ c v := max_le (hc0 v) (by linarith)
    rw [Set.indicator_of_mem hmem]
    calc c v * o ≤ c v * c v := mul_le_mul_of_nonneg_left hoc (hc0 v)
      _ = c v ^ 2 := by ring
      _ ≤ η v := hη v

/-- Inequality (4). -/
theorem tail_halving (hH : H.Connected) (hU : U.Nonempty) (hℓ : 0 < ℓ)
    (hc : ∀ v, 0 < c v) (hcℓ : ∀ v, c v ≤ ℓ) (hη : ∀ v, c v ^ 2 ≤ η v)
    (hexp : ∀ A : Set W, 0 < wsum η A → 2 * wsum η A ≤ wsum η Set.univ →
      wsum η A ≤ ℓ * wsum c (externalNeighborhood H A))
    (s : ℝ) (hs : wsum η Set.univ ≤ 2 * wsum η (arrivalBall H c U s)) :
    2 * wsum η (arrivalBall H c U (s + 2 * ℓ))ᶜ ≤ wsum η (arrivalBall H c U s)ᶜ := by
  have hc0 : ∀ v, 0 ≤ c v := fun v => (hc v).le
  have hηpos : ∀ v, 0 < η v := fun v => (pow_pos (hc v) 2).trans_le (hη v)
  have hη0 : ∀ v, 0 ≤ η v := fun v => (hηpos v).le
  set A := arrivalBall H c U with hA
  set T := (A (s + 2 * ℓ))ᶜ
  have hdecomp : (A s)ᶜ = T ∪ (A (s + 2 * ℓ) \ A s) := by
    have hmono : A s ⊆ A (s + 2 * ℓ) := arrivalBall_mono (by linarith)
    ext v; simp only [T, Set.mem_compl_iff, Set.mem_union, Set.mem_diff]
    by_cases h : v ∈ A (s + 2 * ℓ)
    · tauto
    · exact ⟨fun _ => Or.inl h, fun _ hv => h (hmono hv)⟩
  have hdisj : Disjoint T (A (s + 2 * ℓ) \ A s) :=
    Set.disjoint_left.mpr fun v h1 h2 => h1 h2.1
  rw [hdecomp, wsum_union hdisj]
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, wsum_empty]
    linarith [wsum_nonneg (A := A (s + 2 * ℓ) \ A s) hη0]
  -- `K = η(T)/ℓ` bounds the frontier costs on `[s, s + ℓ]`.
  suffices h : ℓ * (wsum η T / ℓ) ≤ wsum η (A (s + 2 * ℓ) \ A s) by
    rw [mul_div_cancel₀ _ hℓ.ne'] at h; linarith
  refine frontier_integral hH hU hℓ hc hcℓ hη s _ fun r hr1 hr2 => ?_
  rw [div_le_iff₀' hℓ]
  set Z := externalNeighborhood H (A r)
  set B := (A r ∪ Z)ᶜ
  have hTB : T ⊆ B := by
    intro v hv
    simp only [T, hA, arrivalBall, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hv
    simp only [B, Set.mem_compl_iff, Set.mem_union, not_or]
    refine ⟨?_, fun hz => ?_⟩
    · simp only [hA, arrivalBall, Set.mem_setOf_eq, not_le]; linarith
    · have := mem_frontier hH hU hc0 hz
      linarith [hcℓ v]
  have hBs : B ⊆ (A s)ᶜ := by
    intro v hv hvs
    exact hv (Or.inl (arrivalBall_mono hr1 hvs))
  have hNB : externalNeighborhood H B ⊆ Z := by
    rintro v ⟨hvB, u, huB, huv⟩
    simp only [B, Set.mem_compl_iff, not_not, Set.mem_union] at hvB
    rcases hvB with hvA | hvZ
    · exact absurd (Or.inr ⟨fun huA => huB (Or.inl huA), v, hvA, huv.symm⟩) huB
    · exact hvZ
  have hBpos : 0 < wsum η B := wsum_pos hηpos (hT.mono hTB)
  have hBhalf : 2 * wsum η B ≤ wsum η Set.univ := by
    have h1 := wsum_mono hη0 hBs
    rw [wsum_compl (A := A s)] at h1
    linarith
  calc wsum η T ≤ wsum η B := wsum_mono hη0 hTB
    _ ≤ ℓ * wsum c (externalNeighborhood H B) := hexp B hBpos hBhalf
    _ ≤ ℓ * wsum c Z := mul_le_mul_of_nonneg_left (wsum_mono hc0 hNB) hℓ.le

/-- The upper tail of a `d_c`-Lipschitz function above a lower half-mass level,
by iterating (4). -/
lemma upper_tail (hH : H.Connected) (hℓ : 0 < ℓ)
    (hc : ∀ v, 0 < c v) (hcℓ : ∀ v, c v ≤ ℓ) (hη : ∀ v, c v ^ 2 ≤ η v)
    (hexp : ∀ A : Set W, 0 < wsum η A → 2 * wsum η A ≤ wsum η Set.univ →
      wsum η A ≤ ℓ * wsum c (externalNeighborhood H A))
    (f : W → ℝ) (hf : ∀ x y, f x - f y ≤ cdist H c x y) (m : ℝ)
    (hm : wsum η Set.univ ≤ 2 * wsum η {x | f x ≤ m}) (j : ℕ) :
    2 ^ j * (2 * wsum η {x | m + (4 * j + 1) * ℓ < f x}) ≤ wsum η Set.univ := by
  haveI := hH.nonempty
  have hc0 : ∀ v, 0 ≤ c v := fun v => (hc v).le
  have hηpos : ∀ v, 0 < η v := fun v => (pow_pos (hc v) 2).trans_le (hη v)
  have hη0 : ∀ v, 0 ≤ η v := fun v => (hηpos v).le
  have hM : 0 < wsum η Set.univ := wsum_pos hηpos Set.univ_nonempty
  set U := {x | f x ≤ m} with hUdef
  have hU : U.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, wsum_empty] at hm
    linarith
  set A := arrivalBall H c U with hA
  have hiter : ∀ k : ℕ, 2 ^ k * wsum η (A (2 * k * ℓ))ᶜ ≤ wsum η (A 0)ᶜ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : wsum η Set.univ ≤ 2 * wsum η (A (2 * k * ℓ)) :=
        hm.trans (by
          have := wsum_mono hη0 (subset_arrivalBall (H := H) hc0 (U := U)
            (show (0 : ℝ) ≤ 2 * k * ℓ by positivity))
          linarith)
      have h := tail_halving hH hU hℓ hc hcℓ hη hexp _ hs
      rw [show 2 * ((k + 1 : ℕ) : ℝ) * ℓ = 2 * k * ℓ + 2 * ℓ by push_cast; ring, pow_succ]
      have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h h2k]
  have h0 : 2 * wsum η (A 0)ᶜ ≤ wsum η Set.univ := by
    have hsub : (A 0)ᶜ ⊆ Uᶜ :=
      Set.compl_subset_compl.mpr (subset_arrivalBall hc0 le_rfl)
    have := wsum_mono hη0 hsub
    rw [wsum_compl (A := U)] at this
    linarith
  have hsub : {x | m + (4 * j + 1) * ℓ < f x} ⊆ (A (2 * j * ℓ))ᶜ := by
    intro v hv hvA
    simp only [Set.mem_setOf_eq] at hv
    simp only [hA, arrivalBall, Set.mem_setOf_eq] at hvA
    obtain ⟨u, hu, hfu⟩ := exists_lipschitz_arrival hH hU hc0 hf v
    simp only [hUdef, Set.mem_setOf_eq] at hu
    linarith [hcℓ u, hc0 v]
  have h1 := wsum_mono hη0 hsub
  have h2k : (0 : ℝ) ≤ 2 ^ j := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2k, hiter j]

/-- Lemma 5, with `π = η / η(H)`. -/
theorem lipschitz_variance_le (hH : H.Connected) (hℓ : 0 < ℓ)
    (hc : ∀ v, 0 < c v) (hcℓ : ∀ v, c v ≤ ℓ) (hη : ∀ v, c v ^ 2 ≤ η v)
    (hexp : ∀ A : Set W, 0 < wsum η A → 2 * wsum η A ≤ wsum η Set.univ →
      wsum η A ≤ ℓ * wsum c (externalNeighborhood H A))
    (f : W → ℝ) (hf : ∀ x y, f x - f y ≤ cdist H c x y) :
    ∑ x, η x / wsum η Set.univ *
      (f x - ∑ y, η y / wsum η Set.univ * f y) ^ 2 ≤ 113 * ℓ ^ 2 := by
  classical
  haveI := hH.nonempty
  have hc0 : ∀ v, 0 ≤ c v := fun v => (hc v).le
  have hηpos : ∀ v, 0 < η v := fun v => (pow_pos (hc v) 2).trans_le (hη v)
  have hη0 : ∀ v, 0 ≤ η v := fun v => (hηpos v).le
  set M := wsum η Set.univ with hMdef
  have hM : 0 < M := wsum_pos hηpos Set.univ_nonempty
  set π : W → ℝ := fun x => η x / M with hπdef
  have hπ0 : ∀ x, 0 ≤ π x := fun x => div_nonneg (hη0 x) hM.le
  have hπ1 : ∑ x, π x = 1 := by
    simp only [hπdef, ← Finset.sum_div, ← wsum_univ, hMdef]
    exact div_self hM.ne'
  obtain ⟨m, hm1, hm2⟩ := exists_median hη0 f
  -- tail bound for `|f - m|`
  have htail : ∀ j : ℕ, 2 ^ j * wsum η {x | (4 * j + 1) * ℓ < |f x - m|} ≤ M := by
    intro j
    have hA := upper_tail hH hℓ hc hcℓ hη hexp f hf m hm1 j
    have hB := upper_tail hH hℓ hc hcℓ hη hexp (fun x => -f x)
      (fun x y => by
        have := hf y x
        rw [cdist_comm] at this
        linarith) (-m)
      (by
        have : {x | -f x ≤ -m} = {x | m ≤ f x} := by ext x; simp
        rw [this]; exact hm2) j
    have hsub : {x | (4 * j + 1) * ℓ < |f x - m|} ⊆
        {x | m + (4 * j + 1) * ℓ < f x} ∪ {x | -m + (4 * j + 1) * ℓ < -f x} := by
      intro x hx
      simp only [Set.mem_setOf_eq, Set.mem_union] at hx ⊢
      rcases lt_abs.mp hx with h | h
      · left; linarith
      · right; linarith
    have h1 := (wsum_mono hη0 hsub).trans (wsum_union_le hη0)
    have h2k : (0 : ℝ) ≤ 2 ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2k]
  set I : ℕ → W → ℝ := fun j x => if (4 * (j : ℝ) + 1) * ℓ < |f x - m| then 1 else 0
    with hIdef
  have hI : ∀ j : ℕ, ∑ x, π x * I j x ≤ 1 / 2 ^ j := by
    intro j
    have : ∑ x, π x * I j x = wsum η {x | (4 * j + 1) * ℓ < |f x - m|} / M := by
      unfold wsum
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hπdef, hIdef, Set.indicator_apply, Set.mem_setOf_eq]
      split_ifs <;> simp
    rw [this, div_le_div_iff₀ hM (by positivity)]
    linarith [htail j]
  set N : ℕ := ⌈∑ x, |f x - m| / ℓ⌉₊
  have hN : ∀ x, |f x - m| ≤ (4 * N + 1) * ℓ := by
    intro x
    have h1 : |f x - m| / ℓ ≤ N :=
      (Finset.single_le_sum (fun y _ => div_nonneg (abs_nonneg (f y - m)) hℓ.le)
        (Finset.mem_univ x)).trans (Nat.le_ceil _)
    rw [div_le_iff₀ hℓ] at h1
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith
  have hpt : ∀ x, (f x - m) ^ 2 ≤
      ℓ ^ 2 * (1 + ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) * I j x) := by
    intro x
    have := sq_min_le_steps hℓ (abs_nonneg (f x - m)) N
    rwa [min_eq_left (hN x), sq_abs] at this
  calc ∑ x, η x / M * (f x - ∑ y, η y / M * f y) ^ 2
      ≤ ∑ x, π x * (f x - m) ^ 2 := variance_le_moment π f hπ1 m
    _ ≤ ∑ x, π x * (ℓ ^ 2 * (1 + ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) * I j x)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hπ0 x)
    _ = ℓ ^ 2 * (∑ x, π x + ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) *
          ∑ x, π x * I j x) := by
        have hx : ∀ x, π x * (ℓ ^ 2 * (1 + ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) * I j x))
            = ℓ ^ 2 * π x + ∑ j ∈ Finset.range N, ℓ ^ 2 * ((32 * (j : ℝ) + 24) * (π x * I j x)) := by
          intro x
          rw [show π x * (ℓ ^ 2 * (1 + ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) * I j x)) =
            ℓ ^ 2 * π x + ℓ ^ 2 * (π x * ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) * I j x)
            by ring, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_comm, mul_add]
        simp only [Finset.mul_sum]
    _ ≤ ℓ ^ 2 * (1 + ∑ j ∈ Finset.range N, (32 * (j : ℝ) + 24) / 2 ^ j) := by
        rw [hπ1]
        gcongr with j hj
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hI j) (by positivity)
    _ ≤ ℓ ^ 2 * (1 + 112) := by
        gcongr
        exact sum_steps_le N
    _ = 113 * ℓ ^ 2 := by ring

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Transport.lean` -/



/-!
Section 1 of `notes/adaptive_transport_draft.pdf`: Lemma 2.

Probabilities on a finite type are nonnegative functions with sum one.
A function `f` is `1`-Lipschitz for `d` when `f x - f y ≤ d x y` for all
`x, y`. The weighted norm `‖g‖_{2,π}^2` is `∑ x, π x * g x ^ 2`.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {X : Type*} [Fintype X]

/-- The marginals and cost of a plan on `X × X`. -/
noncomputable def planImage (d : X → X → ℝ) :
    (X × X → ℝ) →ₗ[ℝ] (X → ℝ) × (X → ℝ) × ℝ where
  toFun Γ := (fun x => ∑ y, Γ (x, y), fun y => ∑ x, Γ (x, y), ∑ x, ∑ y, d x y * Γ (x, y))
  map_add' Γ Γ' := by
    ext <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' c Γ := by
    ext <;> simp [Finset.mul_sum, mul_left_comm]

/-- A continuous linear functional on `(X → ℝ) × (X → ℝ) × ℝ` in coordinates. -/
lemma strongDual_apply_eq [DecidableEq X] (φ : StrongDual ℝ ((X → ℝ) × (X → ℝ) × ℝ))
    (u v : X → ℝ) (s : ℝ) :
    φ (u, v, s) = ∑ x, u x * φ (Pi.single x 1, 0, 0) + ∑ y, v y * φ (0, Pi.single y 1, 0) +
      s * φ (0, 0, 1) := by
  have hu : ((u, 0, 0) : (X → ℝ) × (X → ℝ) × ℝ) = ∑ x, u x • (Pi.single x 1, 0, 0) := by
    ext z <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hv : ((0, v, 0) : (X → ℝ) × (X → ℝ) × ℝ) = ∑ y, v y • (0, Pi.single y 1, 0) := by
    ext z <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hs : ((0, 0, s) : (X → ℝ) × (X → ℝ) × ℝ) = s • (0, 0, 1) := by ext <;> simp
  have : ((u, v, s) : (X → ℝ) × (X → ℝ) × ℝ) = (u, 0, 0) + (0, v, 0) + (0, 0, s) := by
    ext <;> simp
  rw [this, map_add, map_add, hu, hv, hs, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Finite Kantorovich duality, in the direction used: a dual bound gives a
coupling. -/
theorem exists_coupling_of_dual (d : X → X → ℝ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (α β : X → ℝ) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ x, 0 ≤ β x)
    (hα1 : ∑ x, α x = 1) (hβ1 : ∑ x, β x = 1) (t : ℝ)
    (ht : ∀ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) → ∑ x, (α x - β x) * f x ≤ t) :
    ∃ Γ : X → X → ℝ, (∀ x y, 0 ≤ Γ x y) ∧ (∀ x, ∑ y, Γ x y = α x) ∧
      (∀ y, ∑ x, Γ x y = β y) ∧ ∑ x, ∑ y, d x y * Γ x y ≤ t := by
  classical
  by_contra hcon
  push Not at hcon
  set L := planImage d
  set K := L '' stdSimplex ℝ (X × X)
  have hKconv : Convex ℝ K := (convex_stdSimplex ℝ _).linear_image L
  have hKclosed : IsClosed K :=
    ((isCompact_stdSimplex ℝ (X × X)).image L.continuous_of_finiteDimensional).isClosed
  have hmem : ((α, β, t) : (X → ℝ) × (X → ℝ) × ℝ) ∉ K := by
    rintro ⟨Γ, hΓ, hΓeq⟩
    simp only [L, planImage, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at hΓeq
    obtain ⟨h1, h2, h3⟩ := hΓeq
    have := hcon (fun x y => Γ (x, y)) (fun x y => hΓ.1 _) (fun x => congrFun h1 x)
      (fun y => congrFun h2 y)
    linarith
  obtain ⟨φ, u, hφu, hφK⟩ := geometric_hahn_banach_point_closed hKconv hKclosed hmem
  set a : X → ℝ := fun x => φ (Pi.single x 1, 0, 0)
  set b : X → ℝ := fun y => φ (0, Pi.single y 1, 0)
  set lam : ℝ := φ (0, 0, 1)
  have hφ : ∀ v w s, φ (v, w, s) = ∑ x, v x * a x + ∑ y, w y * b y + s * lam :=
    fun v w s => strongDual_apply_eq φ v w s
  -- the product coupling
  set Γ0 : X × X → ℝ := fun p => α p.1 * β p.2
  have hΓ0 : Γ0 ∈ stdSimplex ℝ (X × X) := by
    refine ⟨fun p => mul_nonneg (hα _) (hβ _), ?_⟩
    simp [Γ0, Fintype.sum_prod_type, ← Finset.mul_sum, hα1, hβ1]
  have hLΓ0 : L Γ0 = (α, β, ∑ x, ∑ y, d x y * Γ0 (x, y)) := by
    ext <;> simp [L, planImage, Γ0, ← Finset.mul_sum, ← Finset.sum_mul, hα1, hβ1]
  have hc0 := hcon (fun x y => Γ0 (x, y)) (fun x y => mul_nonneg (hα _) (hβ _))
    (fun x => by simp [Γ0, ← Finset.mul_sum, hβ1]) (fun y => by simp [Γ0, ← Finset.sum_mul, hα1])
  have hlam : 0 < lam := by
    have h1 := hφK _ ⟨Γ0, hΓ0, rfl⟩
    rw [hLΓ0, hφ] at h1
    rw [hφ] at hφu
    by_contra hneg
    push Not at hneg
    nlinarith
  have hvert : ∀ x y, u < a x + b y + d x y * lam := by
    intro x y
    have hs : (Pi.single (x, y) 1 : X × X → ℝ) ∈ stdSimplex ℝ (X × X) := single_mem_stdSimplex _ _
    have h1 := hφK _ ⟨_, hs, rfl⟩
    have hL : L (Pi.single (x, y) 1) = (Pi.single x 1, Pi.single y 1, d x y) := by
      ext z <;> simp [L, planImage, Pi.single_apply, Prod.mk.injEq, ite_and, mul_ite]
    rw [hL, hφ] at h1
    simpa [Pi.single_apply] using h1
  rw [hφ] at hφu
  have hne : (Finset.univ : Finset X).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hα1
  set f : X → ℝ := fun x => Finset.univ.inf' hne (fun y => d x y + b y / lam)
  have hflow : ∀ x, (u - a x) / lam < f x := by
    intro x
    refine (Finset.lt_inf'_iff hne).2 fun y _ => ?_
    rw [div_lt_iff₀ hlam, add_mul, div_mul_cancel₀ _ hlam.ne']
    linarith [hvert x y]
  have hfup : ∀ y, f y ≤ b y / lam := fun y =>
    (Finset.inf'_le _ (Finset.mem_univ y)).trans_eq (by simp [hd0])
  have hlip : ∀ x y, f x - f y ≤ d x y := by
    intro x y
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_inf' hne (fun z => d y z + b z / lam)
    have : f x ≤ d x z + b z / lam := Finset.inf'_le _ (Finset.mem_univ z)
    have hfy : f y = d y z + b z / lam := hz
    linarith [htri x y z]
  have hpos : ∃ x ∈ Finset.univ, (0 : ℝ) < α x := by
    apply Finset.exists_lt_of_sum_lt
    simp [hα1]
  have hA : ∑ x, α x * ((u - a x) / lam) < ∑ x, α x * f x := by
    refine Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hflow x).le (hα x)) ?_
    obtain ⟨x, hx, hx0⟩ := hpos
    exact ⟨x, hx, mul_lt_mul_of_pos_left (hflow x) hx0⟩
  have hB : ∑ y, β y * f y ≤ ∑ y, β y * (b y / lam) :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfup y) (hβ y)
  have hA' : ∑ x, α x * ((u - a x) / lam) = (u - ∑ x, α x * a x) / lam := by
    simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hα1, one_mul]
  have hB' : ∑ y, β y * (b y / lam) = (∑ y, β y * b y) / lam := by
    simp_rw [mul_div_assoc', ← Finset.sum_div]
  have key : t < (u - ∑ x, α x * a x) / lam - (∑ y, β y * b y) / lam := by
    rw [← sub_div, lt_div_iff₀ hlam]
    linarith
  have := ht f hlip
  simp_rw [sub_mul, Finset.sum_sub_distrib] at this
  linarith

/-- Lemma 2. -/
theorem exists_coupling_le (d : X → X → ℝ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (π : X → ℝ) (hπ : ∀ x, 0 < π x) (σ : ℝ) (hσ : 0 ≤ σ)
    (hvar : ∀ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) →
      ∑ x, π x * (f x - ∑ y, π y * f y) ^ 2 ≤ σ ^ 2)
    (α β : X → ℝ) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ x, 0 ≤ β x)
    (hα1 : ∑ x, α x = 1) (hβ1 : ∑ x, β x = 1) :
    ∃ Γ : X → X → ℝ, (∀ x y, 0 ≤ Γ x y) ∧ (∀ x, ∑ y, Γ x y = α x) ∧
      (∀ y, ∑ x, Γ x y = β y) ∧
      ∑ x, ∑ y, d x y * Γ x y ≤
        σ * Real.sqrt (∑ x, π x * (α x / π x - β x / π x) ^ 2) := by
  refine exists_coupling_of_dual d hd0 htri α β hα hβ hα1 hβ1 _ fun f hf => ?_
  set m := ∑ y, π y * f y
  set g : X → ℝ := fun x => α x / π x - β x / π x
  have hg : ∀ x, π x * g x = α x - β x := fun x => by
    simp only [g, mul_sub, mul_div_cancel₀ _ (hπ x).ne']
  have h1 : ∑ x, (α x - β x) * f x = ∑ x, π x * g x * (f x - m) := by
    have : ∑ x, (α x - β x) * m = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hα1, hβ1]; ring
    simp_rw [hg, mul_sub, Finset.sum_sub_distrib, this, sub_zero]
  have hN : 0 ≤ ∑ x, π x * g x ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ x).le (sq_nonneg _)
  have hcs : (∑ x, π x * g x * (f x - m)) ^ 2 ≤
      (∑ x, π x * g x ^ 2) * ∑ x, π x * (f x - m) ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun x _ => mul_nonneg (hπ x).le (sq_nonneg _))
      (fun x _ => mul_nonneg (hπ x).le (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  rw [h1]
  calc ∑ x, π x * g x * (f x - m) ≤ |∑ x, π x * g x * (f x - m)| := le_abs_self _
    _ ≤ √((∑ x, π x * g x ^ 2) * σ ^ 2) :=
      Real.abs_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left (hvar f hf) hN))
    _ = σ * √(∑ x, π x * g x ^ 2) := by rw [Real.sqrt_mul hN, Real.sqrt_sq hσ, mul_comm]

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Traversal.lean` -/



/-!
Section 1 of `notes/adaptive_transport_draft.pdf`: Lemma 3 (adaptive
traversal) and Corollary 4. The random process of Lemma 3 is replaced by
the corresponding finite averages over selected-label sets.

Labels are `Fin q`; the uniform `j`-subsets are `Finset.powersetCard j univ`.
`travCost d ν k B x` is the optimal cost of `k` further selections from the
state `(B, x)` (backward recursion). Lemma 3 bounds the average of
`travCost` over level `1` by the averaged coupling costs of all levels.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {X : Type*}

/-- Total successive distance along a list of points. -/
def tourLength (d : X → X → ℝ) : List X → ℝ
  | x :: y :: L => d x y + tourLength d (y :: L)
  | _ => 0

/-! ### Combinatorics of label subsets -/

/-- Reindexing pairs `(B, i)` with `|B| = j`, `i ∉ B` by `B' = B ∪ {i}`. -/
lemma sum_powersetCard_compl_insert {q : ℕ} (j : ℕ) (G : Finset (Fin q) → Fin q → ℝ) :
    ∑ B ∈ Finset.powersetCard j Finset.univ, ∑ i ∈ Bᶜ, G (insert i B) i =
      ∑ B ∈ Finset.powersetCard (j + 1) Finset.univ, ∑ i ∈ B, G B i := by
  have h1 : ∀ B : Finset (Fin q),
      ∑ i ∈ Bᶜ, G (insert i B) i = ∑ i, if i ∉ B then G (insert i B) i else 0 := by
    intro B; rw [← Finset.sum_filter]; congr 1; ext i; simp
  have h2 : ∀ B : Finset (Fin q), ∑ i ∈ B, G B i = ∑ i, if i ∈ B then G B i else 0 := by
    intro B; rw [← Finset.sum_filter]; congr 1; ext i; simp
  simp_rw [h1, h2]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.powersetCard (j + 1) _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (insert i) (fun B => B.erase i) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hB.2, hB.1.2]⟩,
      Finset.mem_insert_self _ _⟩
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase _ _⟩
    rw [Finset.card_erase_of_mem hB.2, hB.1.2]; rfl
  · intro B hB
    simp only [Finset.mem_filter] at hB
    exact Finset.erase_insert hB.2
  · intro B hB
    simp only [Finset.mem_filter] at hB
    exact Finset.insert_erase hB.2
  · intro B _; rfl

/-- The subset-averaging variance identity. -/
lemma sum_powersetCard_sq {q : ℕ} (a : Fin q → ℝ) (ha : ∑ i, a i = 0) (n : ℕ)
    (hq : q = n + 2) (j : ℕ) :
    ∑ B ∈ Finset.powersetCard (j + 1) Finset.univ, (∑ i ∈ B, a i) ^ 2 =
      (n.choose j : ℝ) * ∑ i, a i ^ 2 := by
  set A := ∑ i, a i ^ 2
  set P : ℕ → ℝ := fun j => ∑ B ∈ Finset.powersetCard j Finset.univ, ∑ i ∈ B, a i ^ 2
  set N : ℕ → ℝ := fun j => ∑ B ∈ Finset.powersetCard j Finset.univ, (∑ i ∈ B, a i) ^ 2
  have hcard : ∀ j, ∑ _B ∈ Finset.powersetCard j (Finset.univ : Finset (Fin q)), A =
      (q.choose j : ℝ) * A := by
    intro j; simp [Finset.card_powersetCard]
  have hP : ∀ j, P (j + 1) = (q.choose j : ℝ) * A - P j := by
    intro j
    have := sum_powersetCard_compl_insert j (fun _ i => a i ^ 2)
    simp only [P, ← this, ← hcard j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    have := Finset.sum_compl_add_sum B (fun i => a i ^ 2)
    simp only [A]; linarith
  have hN : ∀ j, N (j + 1) = P (j + 1) - N j := by
    intro j
    have := sum_powersetCard_compl_insert j (fun B i => a i * ∑ r ∈ B, a r)
    have e1 : N (j + 1) = ∑ B ∈ Finset.powersetCard (j + 1) Finset.univ,
        ∑ i ∈ B, a i * ∑ r ∈ B, a r := by
      simp only [N, sq, Finset.sum_mul]
    rw [e1, ← this, hP]
    simp only [P, N, ← hcard j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hs : ∑ i ∈ Bᶜ, a i = -∑ i ∈ B, a i := by
      have := Finset.sum_compl_add_sum B a; rw [ha] at this; linarith
    have hsq := Finset.sum_compl_add_sum B (fun i => a i ^ 2)
    have e2 : ∑ i ∈ Bᶜ, a i * ∑ r ∈ insert i B, a r =
        ∑ i ∈ Bᶜ, a i ^ 2 + (∑ i ∈ Bᶜ, a i) * ∑ i ∈ B, a i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert (Finset.mem_compl.1 hi)]; ring
    rw [e2, hs]; simp only [A] at hsq ⊢; nlinarith [hsq]
  have hP0 : P 0 = 0 := by simp [P]
  have hN0 : N 0 = 0 := by simp [N]
  have key : ∀ j, P (j + 1) = ((n + 1).choose j : ℝ) * A ∧ N (j + 1) = (n.choose j : ℝ) * A := by
    intro j
    induction j with
    | zero =>
      have h1 : P 1 = A := by rw [hP, hP0]; simp
      exact ⟨by simpa using h1, by rw [hN, h1, hN0]; simp⟩
    | succ j ih =>
      have h1 : P (j + 2) = ((n + 1).choose (j + 1) : ℝ) * A := by
        rw [hP, ih.1, hq, Nat.choose_succ_succ' (n + 1) j]; push_cast; ring
      refine ⟨h1, ?_⟩
      rw [hN, h1, ih.2, Nat.choose_succ_succ' n j]; push_cast; ring
  exact (key j).2

/-! ### The bound `∑ (j (q - j))^{-1/2} ≤ 4` -/

lemma sum_inv_sqrt_le (m : ℕ) :
    ∑ t ∈ Finset.Ico 1 (m + 1), 1 / Real.sqrt t ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]; push_cast
    have ha := Real.sqrt_nonneg (m : ℝ)
    have hb : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)
    have hb2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m + 1)
    have : 1 / Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1) - 2 * Real.sqrt m := by
      rw [div_le_iff₀ hb]; nlinarith [sq_nonneg (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) + 1))]
    linarith

lemma inv_sqrt_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / Real.sqrt (a * b) ≤ (1 / Real.sqrt a + 1 / Real.sqrt b) / Real.sqrt (a + b) := by
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have sab := Real.sqrt_pos.2 (add_pos ha hb)
  have hle : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [Real.sqrt_mul ha.le, div_le_div_iff₀ (by positivity) sab]
  field_simp
  nlinarith

lemma sum_inv_sqrt_mul_le (q : ℕ) (hq : 2 ≤ q) :
    ∑ t ∈ Finset.Ico 1 q, 1 / Real.sqrt ((t : ℝ) * ((q : ℝ) - t)) ≤ 4 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hterm : ∀ t ∈ Finset.Ico 1 q, 1 / Real.sqrt ((t : ℝ) * ((q : ℝ) - t)) ≤
      (1 / Real.sqrt (t : ℝ) + 1 / Real.sqrt (((q - t : ℕ) : ℝ))) / Real.sqrt q := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have h1 : (0 : ℝ) < t := by exact_mod_cast ht.1
    have h2 : (0 : ℝ) < (q : ℝ) - t := by
      have : (t : ℝ) < q := by exact_mod_cast ht.2
      linarith
    have := inv_sqrt_mul_le h1 h2
    rw [Nat.cast_sub ht.2.le]
    simpa using this
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hrefl : ∑ t ∈ Finset.Ico 1 q, 1 / Real.sqrt (((q - t : ℕ) : ℝ)) =
      ∑ t ∈ Finset.Ico 1 q, 1 / Real.sqrt (t : ℝ) := by
    have := Finset.sum_Ico_reflect (fun t : ℕ => 1 / Real.sqrt (t : ℝ)) 1 (m := q) (n := q)
      (by omega)
    simpa [show q + 1 - q = 1 by omega] using this
  rw [hrefl]
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hs := sum_inv_sqrt_le m
  have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  have hpos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hq0
  rw [div_le_iff₀ hpos]
  linarith

/-! ### The backward recursion -/

section Cost

variable [Fintype X] (d : X → X → ℝ) {q : ℕ} (ν : Fin q → X → ℝ)

/-- Valid moves from the selected-label set `B`: a new label and a point of its support. -/
noncomputable def travMoves (B : Finset (Fin q)) : Finset (Fin q × X) :=
  Finset.univ.filter fun p => p.1 ∉ B ∧ 0 < ν p.1 p.2

/-- Optimal cost of `k` further selections from the state `(B, x)`: each selection
moves to a point of the support of a new label. -/
noncomputable def travCost : ℕ → Finset (Fin q) → X → ℝ
  | 0, _, _ => 0
  | k + 1, B, x =>
    if h : (travMoves ν B).Nonempty then
      (travMoves ν B).inf' h fun p => d x p.2 + travCost k (insert p.1 B) p.2
    else 0

variable {d ν}

lemma travCost_le {k : ℕ} {B : Finset (Fin q)} {x : X} {i : Fin q} {y : X} (hi : i ∉ B)
    (hy : 0 < ν i y) : travCost d ν (k + 1) B x ≤ d x y + travCost d ν k (insert i B) y := by
  have hm : (i, y) ∈ travMoves ν B := by simp [travMoves, hi, hy]
  rw [travCost, dif_pos ⟨_, hm⟩]
  exact Finset.inf'_le (fun p : Fin q × X => d x p.2 + travCost d ν k (insert p.1 B) p.2) hm

lemma travCost_realize (hν : ∀ i, ∃ x, 0 < ν i x) :
    ∀ k (B : Finset (Fin q)), B.card + k = q → ∀ x, ∃ L : List X,
      tourLength d (x :: L) ≤ travCost d ν k B x ∧ ∀ i ∉ B, ∃ y ∈ L, 0 < ν i y := by
  intro k
  induction k with
  | zero =>
    intro B hB x
    refine ⟨[], by simp [tourLength, travCost], fun i hi => ?_⟩
    have : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hB)
    exact absurd (this ▸ Finset.mem_univ i) hi
  | succ k ih =>
    intro B hB x
    have hne : (travMoves ν B).Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, i ∉ B := by
        by_contra h
        push Not at h
        have : B = Finset.univ := Finset.eq_univ_of_forall h
        rw [this, Finset.card_univ, Fintype.card_fin] at hB
        omega
      obtain ⟨y, hy⟩ := hν i
      exact ⟨(i, y), by simp [travMoves, hi, hy]⟩
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hne
      (fun p : Fin q × X => d x p.2 + travCost d ν k (insert p.1 B) p.2)
    simp only [travMoves, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨L, hL, hLv⟩ := ih (insert p.1 B) (by rw [Finset.card_insert_of_notMem hp.1]; omega)
      p.2
    refine ⟨p.2 :: L, ?_, fun i hi => ?_⟩
    · rw [travCost, dif_pos hne, hpeq, tourLength]
      linarith
    · by_cases hip : i = p.1
      · exact ⟨p.2, List.mem_cons_self, hip ▸ hp.2⟩
      · obtain ⟨y, hy, hy'⟩ := hLv i (by simp [hip, hi])
        exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩



/-- One step of the averaged process: the cost at `(B, x)`, averaged against the row
marginal of a coupling `Γ` towards the complementary labels, is at most the cost of `Γ`
plus the averaged cost after one more selection. -/
lemma travCost_step (hν0 : ∀ i x, 0 ≤ ν i x) (B : Finset (Fin q)) (k : ℕ)
    (Γ : X → X → ℝ) (α : X → ℝ) (c : ℝ) (hc : 0 < c) (hΓ0 : ∀ x y, 0 ≤ Γ x y)
    (hrow : ∀ x, ∑ y, Γ x y = α x) (hcol : ∀ y, ∑ x, Γ x y = (∑ i ∈ Bᶜ, ν i y) / c) :
    ∑ x, α x * travCost d ν (k + 1) B x ≤
      ∑ x, ∑ y, d x y * Γ x y +
        (∑ i ∈ Bᶜ, ∑ y, ν i y * travCost d ν k (insert i B) y) / c := by
  set s : X → ℝ := fun y => ∑ i ∈ Bᶜ, ν i y with hs_def
  have hzero : ∀ x y, s y = 0 → Γ x y = 0 := by
    intro x y hs
    have h1 : ∑ x, Γ x y = 0 := by rw [hcol y]; change s y / c = 0; rw [hs, zero_div]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hΓ0 x y)).1 h1 x (Finset.mem_univ _)
  have hw : ∀ x y, ∑ i ∈ Bᶜ, Γ x y * ν i y / s y = Γ x y := by
    intro x y
    rw [← Finset.sum_div, ← Finset.mul_sum]
    by_cases hs : s y = 0
    · simp [hzero x y hs]
    · exact mul_div_cancel_right₀ _ hs
  have hw0 : ∀ x y i, 0 ≤ Γ x y * ν i y / s y := by
    intro x y i
    exact div_nonneg (mul_nonneg (hΓ0 x y) (hν0 i y))
      (Finset.sum_nonneg fun r _ => hν0 r y)
  have hpt : ∀ x, α x * travCost d ν (k + 1) B x ≤
      ∑ y, d x y * Γ x y + ∑ y, ∑ i ∈ Bᶜ, Γ x y * ν i y / s y * travCost d ν k (insert i B) y := by
    intro x
    calc α x * travCost d ν (k + 1) B x
        = ∑ y, ∑ i ∈ Bᶜ, Γ x y * ν i y / s y * travCost d ν (k + 1) B x := by
          rw [← hrow x, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, hw]
      _ ≤ ∑ y, ∑ i ∈ Bᶜ, Γ x y * ν i y / s y * (d x y + travCost d ν k (insert i B) y) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i hi => ?_
          rcases (hν0 i y).lt_or_eq with hpos | hz
          · exact mul_le_mul_of_nonneg_left (travCost_le (Finset.mem_compl.1 hi) hpos) (hw0 x y i)
          · simp [← hz]
      _ = ∑ y, d x y * Γ x y +
            ∑ y, ∑ i ∈ Bᶜ, Γ x y * ν i y / s y * travCost d ν k (insert i B) y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hd : d x y * Γ x y = ∑ i ∈ Bᶜ, Γ x y * ν i y / s y * d x y := by
            rw [← Finset.sum_mul, hw]; ring
          rw [hd, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl (le_of_eq ?_)
  have hswap : ∀ F : X → X → Fin q → ℝ,
      ∑ x, ∑ y, ∑ i ∈ Bᶜ, F x y i = ∑ i ∈ Bᶜ, ∑ y, ∑ x, F x y i := by
    intro F
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm
  rw [hswap, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsum : ∑ x, Γ x y * ν i y / s y * travCost d ν k (insert i B) y =
      (∑ x, Γ x y) * ν i y / s y * travCost d ν k (insert i B) y := by
    rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
  rw [hsum, hcol y]
  by_cases hs : s y = 0
  · have : ν i y = 0 := le_antisymm
      (hs ▸ Finset.single_le_sum (fun r _ => hν0 r y) hi) (hν0 i y)
    simp [this]
  · change s y / c * ν i y / s y * _ = _
    field_simp

end Cost

/-! ### Averaging over levels -/

section Level

variable [Fintype X]

/-- `levelSum d ν k j = ∑_{|B| = j} ∑_x (∑_{i ∈ B} ν_i(x)) travCost_k(B, x)`, i.e. `j C(q, j)`
times the average of `travCost` over the uniform level-`j` state. -/
noncomputable def levelSum (d : X → X → ℝ) {q : ℕ} (ν : Fin q → X → ℝ) (k j : ℕ) : ℝ :=
  ∑ B ∈ Finset.powersetCard j Finset.univ, ∑ x, (∑ i ∈ B, ν i x) * travCost d ν k B x

variable {d : X → X → ℝ} {q : ℕ} {ν : Fin q → X → ℝ}

lemma levelSum_zero (j : ℕ) : levelSum d ν 0 j = 0 := by
  simp [levelSum, travCost]

/-- One level of the averaged process (step (b) of the plan). -/
lemma levelSum_step (hν0 : ∀ i x, 0 ≤ ν i x) (k j : ℕ) (hjq : j < q)
    (Γ : Finset (Fin q) → X → X → ℝ)
    (hΓ : ∀ B ∈ Finset.powersetCard j Finset.univ, (∀ x y, 0 ≤ Γ B x y) ∧
      (∀ x, ∑ y, Γ B x y = (∑ i ∈ B, ν i x) / j) ∧
      (∀ y, ∑ x, Γ B x y = (∑ i ∈ Bᶜ, ν i y) / ((q : ℝ) - j))) :
    levelSum d ν (k + 1) j / j ≤
      ∑ B ∈ Finset.powersetCard j Finset.univ, ∑ x, ∑ y, d x y * Γ B x y +
        levelSum d ν k (j + 1) / ((q : ℝ) - j) := by
  have hc : (0 : ℝ) < q - j := by
    have : (j : ℝ) < q := by exact_mod_cast hjq
    linarith
  have hB : ∀ B ∈ Finset.powersetCard j Finset.univ,
      ∑ x, (∑ i ∈ B, ν i x) * travCost d ν (k + 1) B x / j ≤
        ∑ x, ∑ y, d x y * Γ B x y +
          (∑ i ∈ Bᶜ, ∑ y, ν i y * travCost d ν k (insert i B) y) / ((q : ℝ) - j) := by
    intro B hB
    obtain ⟨h0, hr, hcol⟩ := hΓ B hB
    refine le_of_eq_of_le ?_
      (travCost_step hν0 B k (Γ B) (fun x => (∑ i ∈ B, ν i x) / j) _ hc h0 hr hcol)
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hre := sum_powersetCard_compl_insert j
    (fun B' i => ∑ y, ν i y * travCost d ν k B' y)
  beta_reduce at hre
  calc levelSum d ν (k + 1) j / j
      = ∑ B ∈ Finset.powersetCard j Finset.univ,
          ∑ x, (∑ i ∈ B, ν i x) * travCost d ν (k + 1) B x / j := by
        rw [levelSum, Finset.sum_div]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_div]
    _ ≤ ∑ B ∈ Finset.powersetCard j Finset.univ, (∑ x, ∑ y, d x y * Γ B x y +
          (∑ i ∈ Bᶜ, ∑ y, ν i y * travCost d ν k (insert i B) y) / ((q : ℝ) - j)) :=
        Finset.sum_le_sum hB
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, hre]
        congr 2
        rw [levelSum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]

end Level

/-! ### Averaged coupling costs (step (c) of the plan) -/

lemma choose_identity (n m : ℕ) (hm : m ≤ n) :
    (n.choose m : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) - 1 : ℝ) =
      ((n + 2).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
  have h1 := Nat.add_one_mul_choose_eq n m
  have h2 := Nat.add_one_mul_choose_eq (n + 1) (m + 1)
  have h3 := Nat.choose_succ_right_eq (n + 2) (m + 1)
  have h4 : n + 2 - (m + 1) = (n - m) + 1 := by omega
  rw [h4] at h3
  have key : n.choose m * ((n + 2) * (n + 1)) =
      (n + 2).choose (m + 1) * ((m + 1) * ((n - m) + 1)) := by
    calc n.choose m * ((n + 2) * (n + 1)) = (n + 2) * ((n + 1) * n.choose m) := by ring
      _ = (n + 2) * (n + 1).choose (m + 1) * (m + 1) := by rw [h1]; ring
      _ = (n + 1 + 1).choose (m + 1 + 1) * (m + 1 + 1) * (m + 1) := by rw [← h2]
      _ = _ := by rw [h3]; ring
  have key' : ((n.choose m * ((n + 2) * (n + 1)) : ℕ) : ℝ) =
      (((n + 2).choose (m + 1) * ((m + 1) * ((n - m) + 1)) : ℕ) : ℝ) := by rw [key]
  push_cast [Nat.cast_sub hm] at key' ⊢
  linarith

/-- Step (c): the average over `|B| = j` of the Lemma 2 bound for the coupling from `ν_B`
to `ν_{B^c}` is at most `σ sqrt(qV/(q-1)) / sqrt(j(q-j))`. -/
lemma level_cost_le [Fintype X] (π : X → ℝ) (hπ : ∀ x, 0 < π x) {q : ℕ} (hq : 2 ≤ q)
    (ν : Fin q → X → ℝ) (j : ℕ) (hj : 0 < j) (hjq : j < q) (σ : ℝ) (hσ : 0 ≤ σ)
    (cost : Finset (Fin q) → ℝ)
    (hcost : ∀ B ∈ Finset.powersetCard j Finset.univ, cost B ≤ σ * Real.sqrt
      (∑ x, π x * ((∑ i ∈ B, ν i x) / j / π x - (∑ i ∈ Bᶜ, ν i x) / ((q : ℝ) - j) / π x) ^ 2)) :
    ∑ B ∈ Finset.powersetCard j Finset.univ, cost B ≤ (q.choose j : ℝ) *
      (σ * (Real.sqrt (q * (∑ i, ∑ x, π x * (ν i x / π x - (∑ r, ν r x / π x) / q) ^ 2) /
        (q - 1)) / Real.sqrt (j * ((q : ℝ) - j)))) := by
  obtain ⟨n, hn⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  set g : Fin q → X → ℝ := fun i x => ν i x / π x - (∑ r, ν r x / π x) / q with hg
  set V := ∑ i, ∑ x, π x * g i x ^ 2 with hV
  set jr : ℝ := ((m + 1 : ℕ) : ℝ) with hjr
  have hjr0 : 0 < jr := by positivity
  have hqj : jr < q := by rw [hjr]; exact_mod_cast hjq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqj0 : (0 : ℝ) < q - jr := by linarith
  have hq1 : (1 : ℝ) < q := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  set κ : ℝ := q / (jr * (q - jr)) with hκ
  set Q : Finset (Fin q) → ℝ := fun B =>
    ∑ x, π x * ((∑ i ∈ B, ν i x) / jr / π x - (∑ i ∈ Bᶜ, ν i x) / ((q : ℝ) - jr) / π x) ^ 2
    with hQdef
  set N : ℝ := (q.choose (m + 1) : ℝ) with hN
  have hN0 : 0 < N := by
    simp only [hN]; exact_mod_cast Nat.choose_pos hjq.le
  have hD : ∀ B ∈ Finset.powersetCard (m + 1) Finset.univ, ∀ x,
      (∑ i ∈ B, ν i x) / jr / π x - (∑ i ∈ Bᶜ, ν i x) / ((q : ℝ) - jr) / π x =
        κ * ∑ i ∈ B, g i x := by
    intro B hB x
    have hcard : (B.card : ℝ) = jr := by
      rw [(Finset.mem_powersetCard.1 hB).2]
    have hcomp : ∑ i ∈ Bᶜ, ν i x = ∑ r, ν r x - ∑ i ∈ B, ν i x := by
      rw [← Finset.sum_compl_add_sum B]; ring
    have hgs : ∑ i ∈ B, g i x = (∑ i ∈ B, ν i x) / π x - jr * ((∑ r, ν r x) / π x / q) := by
      simp only [hg]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.sum_div,
        ← Finset.sum_div]
    rw [hcomp, hgs, hκ]
    have := (hπ x).ne'
    field_simp
    ring
  have hQ : ∀ B ∈ Finset.powersetCard (m + 1) Finset.univ,
      Q B = κ ^ 2 * ∑ x, π x * (∑ i ∈ B, g i x) ^ 2 := by
    intro B hB
    simp only [hQdef]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hD B hB x]; ring
  have hgsum : ∀ x, ∑ i, g i x = 0 := by
    intro x
    simp only [hg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  have hsumQ : ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Q B =
      κ ^ 2 * (n.choose m : ℝ) * V := by
    rw [Finset.sum_congr rfl hQ, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hvx : ∀ x, ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, (∑ i ∈ B, g i x) ^ 2 =
        (n.choose m : ℝ) * ∑ i, g i x ^ 2 :=
      fun x => sum_powersetCard_sq (fun i => g i x) (hgsum x) n hn m
    simp_rw [hvx]
    rw [hV, Finset.sum_comm (s := Finset.univ (α := Fin q))]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hQ0 : ∀ B, 0 ≤ Q B := fun B =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ x).le (sq_nonneg _)
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ x).le (sq_nonneg _)
  -- Cauchy–Schwarz over the subsets
  have hCS : ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Real.sqrt (Q B) ≤
      Real.sqrt (N * ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Q B) := by
    rw [Real.le_sqrt (Finset.sum_nonneg fun B _ => Real.sqrt_nonneg _)
      (mul_nonneg hN0.le (Finset.sum_nonneg fun B _ => hQ0 B))]
    refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun B _ => Real.sq_sqrt (hQ0 B)
  -- evaluate `N ∑ Q`
  have hci := choose_identity n m (by omega)
  rw [← hn] at hci
  have hW : N * ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Q B =
      N ^ 2 * ((q * V / (q - 1)) / (jr * (q - jr))) := by
    rw [hsumQ, hκ]
    have hc : (n.choose m : ℝ) = N * jr * (q - jr) / (q * (q - 1)) := by
      rw [eq_div_iff (by nlinarith)]
      simpa [hN, hjr, mul_assoc] using hci
    rw [hc]
    field_simp
  have hsq : Real.sqrt (N * ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Q B) =
      N * (Real.sqrt (q * V / (q - 1)) / Real.sqrt (jr * (q - jr))) := by
    rw [hW, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN0.le,
      Real.sqrt_div' _ (mul_nonneg hjr0.le hqj0.le)]
  calc ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, cost B
      ≤ ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, σ * Real.sqrt (Q B) :=
        Finset.sum_le_sum hcost
    _ = σ * ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Real.sqrt (Q B) := by
        rw [Finset.mul_sum]
    _ ≤ σ * Real.sqrt (N * ∑ B ∈ Finset.powersetCard (m + 1) Finset.univ, Q B) :=
        mul_le_mul_of_nonneg_left hCS hσ
    _ = _ := by rw [hsq]; ring

/-! ### Lemma 3 -/

/-- Lemma 3 (adaptive traversal). For probabilities `ν_i` (`i : Fin q`), some tour starts in
the support of one label, visits the support of every label, and has length at most
`4 σ sqrt(q V / (q - 1))`, where `V = ∑_i ‖ν_i/π - mean‖²_{2,π}`. -/
theorem adaptive_traversal [Fintype X] (d : X → X → ℝ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (π : X → ℝ) (hπ : ∀ x, 0 < π x) (σ : ℝ) (hσ : 0 ≤ σ)
    (hvar : ∀ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) →
      ∑ x, π x * (f x - ∑ y, π y * f y) ^ 2 ≤ σ ^ 2)
    (q : ℕ) (hq : 2 ≤ q) (ν : Fin q → X → ℝ) (hν0 : ∀ i x, 0 ≤ ν i x)
    (hν1 : ∀ i, ∑ x, ν i x = 1) :
    ∃ L : List X, L ≠ [] ∧ (∀ i, ∃ x ∈ L, 0 < ν i x) ∧
      tourLength d L ≤ 4 * σ * Real.sqrt (q *
        (∑ i, ∑ x, π x * (ν i x / π x - (∑ r, ν r x / π x) / q) ^ 2) / (q - 1)) := by
  set K := Real.sqrt (q * (∑ i, ∑ x, π x * (ν i x / π x - (∑ r, ν r x / π x) / q) ^ 2) /
    (q - 1)) with hK
  -- couplings from Lemma 2
  have hcpl : ∀ B : Finset (Fin q), ∃ Γ : X → X → ℝ, 0 < B.card → B.card < q →
      (∀ x y, 0 ≤ Γ x y) ∧ (∀ x, ∑ y, Γ x y = (∑ i ∈ B, ν i x) / B.card) ∧
      (∀ y, ∑ x, Γ x y = (∑ i ∈ Bᶜ, ν i y) / ((q : ℝ) - B.card)) ∧
      ∑ x, ∑ y, d x y * Γ x y ≤ σ * Real.sqrt (∑ x, π x * ((∑ i ∈ B, ν i x) / B.card / π x -
        (∑ i ∈ Bᶜ, ν i x) / ((q : ℝ) - B.card) / π x) ^ 2) := by
    intro B
    by_cases hB : 0 < B.card ∧ B.card < q
    · have hc : (Bᶜ.card : ℝ) = q - B.card := by
        have h := Finset.card_add_card_compl B
        rw [Fintype.card_fin] at h
        have h' : ((B.card + Bᶜ.card : ℕ) : ℝ) = q := by rw [h]
        push_cast at h'
        linarith
      have hpos1 : (0 : ℝ) < B.card := by exact_mod_cast hB.1
      have hpos2 : (0 : ℝ) < q - B.card := by
        have : (B.card : ℝ) < q := by exact_mod_cast hB.2
        linarith
      have hsum : ∀ C : Finset (Fin q), ∑ x, ∑ i ∈ C, ν i x = C.card := by
        intro C
        rw [Finset.sum_comm]
        simp [hν1]
      obtain ⟨Γ, h1, h2, h3, h4⟩ := exists_coupling_le d hd0 htri π hπ σ hσ hvar
        (fun x => (∑ i ∈ B, ν i x) / B.card) (fun y => (∑ i ∈ Bᶜ, ν i y) / ((q : ℝ) - B.card))
        (fun x => div_nonneg (Finset.sum_nonneg fun i _ => hν0 i x) hpos1.le)
        (fun y => div_nonneg (Finset.sum_nonneg fun i _ => hν0 i y) hpos2.le)
        (by rw [← Finset.sum_div, hsum]; exact div_self hpos1.ne')
        (by rw [← Finset.sum_div, hsum, hc]; exact div_self hpos2.ne')
      exact ⟨Γ, fun _ _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hB⟩
  choose Γ hΓ using hcpl
  -- the averaged costs `e j` and the per-level bounds `b j`
  set e : ℕ → ℝ := fun j => levelSum d ν (q - j) j / (j * q.choose j) with he
  set b : ℕ → ℝ := fun t => σ * (K / Real.sqrt (t * ((q : ℝ) - t))) with hb
  have hrec : ∀ j, 0 < j → j < q → e j ≤ b j + e (j + 1) := by
    intro j hj hjq
    have hstep := levelSum_step (d := d) hν0 (q - (j + 1)) j hjq Γ (fun B hB => by
      have hc := (Finset.mem_powersetCard.1 hB).2
      obtain ⟨h1, h2, h3, -⟩ := hΓ B (hc ▸ hj) (hc ▸ hjq)
      rw [hc] at h2 h3
      exact ⟨h1, h2, h3⟩)
    have hcost := level_cost_le π hπ hq ν j hj hjq σ hσ
      (fun B => ∑ x, ∑ y, d x y * Γ B x y) (fun B hB => by
        have hc := (Finset.mem_powersetCard.1 hB).2
        have h4 := (hΓ B (hc ▸ hj) (hc ▸ hjq)).2.2.2
        rw [hc] at h4
        exact h4)
    rw [show q - (j + 1) + 1 = q - j by omega] at hstep
    have hNj : (0 : ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos hjq.le
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hqj : (0 : ℝ) < q - j := by
      have : (j : ℝ) < q := by exact_mod_cast hjq
      linarith
    have hch : ((q.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (q.choose j : ℝ) * ((q : ℝ) - j) := by
      have h := Nat.choose_succ_right_eq q j
      have h' : ((q.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((q.choose j * (q - j) : ℕ) : ℝ) := by
        rw [h]
      push_cast [Nat.cast_sub hjq.le] at h' ⊢
      exact h'
    set S := ∑ B ∈ Finset.powersetCard j Finset.univ, ∑ x, ∑ y, d x y * Γ B x y
    set L' := levelSum d ν (q - (j + 1)) (j + 1)
    have hbS : S / q.choose j ≤ b j := by
      rw [div_le_iff₀ hNj]; simp only [hb]; linarith
    calc e j = levelSum d ν (q - j) j / j / q.choose j := by simp only [he]; rw [div_div]
      _ ≤ (S + L' / ((q : ℝ) - j)) / q.choose j := div_le_div_of_nonneg_right hstep hNj.le
      _ = S / q.choose j + L' / (((j + 1 : ℕ) : ℝ) * q.choose (j + 1)) := by
          rw [add_div, div_div, mul_comm ((q : ℝ) - j), ← hch]
          ring
      _ ≤ b j + e (j + 1) := by
          simp only [he]
          linarith
  have htel : ∀ m, m + 1 ≤ q → e (q - m) ≤ ∑ t ∈ Finset.Ico (q - m) q, b t := by
    intro m
    induction m with
    | zero => intro _; simp [he, levelSum_zero]
    | succ m ih =>
      intro hm
      have h := hrec (q - (m + 1)) (by omega) (by omega)
      rw [show q - (m + 1) + 1 = q - m by omega] at h
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show q - (m + 1) + 1 = q - m by omega]
      linarith [ih (by omega)]
  have he1 : e 1 ≤ 4 * σ * K := by
    have h := htel (q - 1) (by omega)
    rw [show q - (q - 1) = 1 by omega] at h
    have hK0 : 0 ≤ σ * K := mul_nonneg hσ (Real.sqrt_nonneg _)
    calc e 1 ≤ ∑ t ∈ Finset.Ico 1 q, b t := h
      _ = σ * K * ∑ t ∈ Finset.Ico 1 q, 1 / Real.sqrt ((t : ℝ) * ((q : ℝ) - t)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [hb]; ring
      _ ≤ σ * K * 4 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_le q hq) hK0
      _ = 4 * σ * K := by ring
  -- extraction of a good starting state at level 1
  have hν : ∀ i, ∃ x, 0 < ν i x := by
    intro i
    by_contra h
    push Not at h
    have : ∑ x, ν i x ≤ 0 := Finset.sum_nonpos fun x _ => h x
    linarith [hν1 i]
  have hext : ∃ B ∈ Finset.powersetCard 1 Finset.univ, ∃ x, 0 < ∑ i ∈ B, ν i x ∧
      travCost d ν (q - 1) B x ≤ e 1 := by
    by_contra hcon
    push Not at hcon
    have hs0 : ∀ (B : Finset (Fin q)) x, 0 ≤ ∑ i ∈ B, ν i x :=
      fun B x => Finset.sum_nonneg fun i _ => hν0 i x
    have hle : ∀ B ∈ Finset.powersetCard 1 Finset.univ, ∀ x,
        (∑ i ∈ B, ν i x) * e 1 ≤ (∑ i ∈ B, ν i x) * travCost d ν (q - 1) B x := by
      intro B hB x
      rcases (hs0 B x).lt_or_eq with h | h
      · exact mul_le_mul_of_nonneg_left (hcon B hB x h).le h.le
      · rw [← h]; simp
    have hlt : ∑ B ∈ Finset.powersetCard 1 Finset.univ, ∑ x, (∑ i ∈ B, ν i x) * e 1 <
        levelSum d ν (q - 1) 1 := by
      refine Finset.sum_lt_sum (fun B hB => Finset.sum_le_sum fun x _ => hle B hB x) ?_
      have hq0 : 0 < q := by omega
      obtain ⟨x0, hx0⟩ := hν ⟨0, hq0⟩
      have hmem : ({⟨0, hq0⟩} : Finset (Fin q)) ∈ Finset.powersetCard 1 Finset.univ := by
        simp
      refine ⟨{⟨0, hq0⟩}, hmem, Finset.sum_lt_sum (fun x _ => hle _ hmem x) ⟨x0,
        Finset.mem_univ _, ?_⟩⟩
      have hp : 0 < ∑ i ∈ ({⟨0, hq0⟩} : Finset (Fin q)), ν i x0 := by simpa using hx0
      exact mul_lt_mul_of_pos_left (hcon _ hmem x0 hp) hp
    have htot : ∑ B ∈ Finset.powersetCard 1 Finset.univ, ∑ x, (∑ i ∈ B, ν i x) * e 1 =
        levelSum d ν (q - 1) 1 := by
      have h1 : ∀ B ∈ Finset.powersetCard 1 Finset.univ,
          ∑ x, (∑ i ∈ B, ν i x) * e 1 = e 1 := by
        intro B hB
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hB).2
        simp [← Finset.sum_mul, hν1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Nat.choose_one_right, nsmul_eq_mul]
      have hq0 : (0 : ℝ) < q := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      simp only [he, Nat.choose_one_right, Nat.cast_one, one_mul]
      field_simp
    linarith
  obtain ⟨B, hB, x, hxpos, hxC⟩ := hext
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_powersetCard.1 hB).2
  simp only [Finset.sum_singleton] at hxpos
  obtain ⟨L, hL, hLv⟩ := travCost_realize hν (q - 1) {i} (by simp; omega) x
  refine ⟨x :: L, List.cons_ne_nil _ _, fun r => ?_, by linarith⟩
  by_cases hr : r = i
  · exact ⟨x, List.mem_cons_self, hr ▸ hxpos⟩
  · obtain ⟨y, hy, hy'⟩ := hLv r (by simpa using hr)
    exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-! ### Corollary 4 -/

lemma sum_sub_mean_sq_le {q : ℕ} (hq : 0 < q) (a : Fin q → ℝ) :
    ∑ i, (a i - (∑ r, a r) / q) ^ 2 ≤ ∑ i, a i ^ 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h : ∑ i, (a i - (∑ r, a r) / q) ^ 2 = ∑ i, a i ^ 2 - (∑ r, a r) ^ 2 / q := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rw [← Finset.mul_sum]
    ring
  rw [h]
  have : 0 ≤ (∑ r, a r) ^ 2 / q := by positivity
  linarith

/-- Corollary 4. -/
theorem exists_short_tour [Fintype X] (d : X → X → ℝ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (π : X → ℝ) (hπ : ∀ x, 0 < π x) (σ : ℝ) (hσ : 0 ≤ σ)
    (hvar : ∀ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) →
      ∑ x, π x * (f x - ∑ y, π y * f y) ^ 2 ≤ σ ^ 2)
    (h q : ℕ) (hq : 2 ≤ q) (hqh : q ≤ h) (T : Fin q → Set X)
    (hT : ∀ i, 1 ≤ h * ∑ x, (T i).indicator π x) :
    ∃ L : List X, L ≠ [] ∧ (∀ i, ∃ x ∈ L, x ∈ T i) ∧
      tourLength d L ≤ 4 * Real.sqrt 2 * σ * h := by
  -- symmetry of `d` is not needed: couplings are traversed from `ν_B` to `ν_{B^c}`
  set m : Fin q → ℝ := fun i => ∑ x, (T i).indicator π x with hm
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqh' : (q : ℝ) ≤ h := by exact_mod_cast hqh
  have hm0 : ∀ i, 0 < m i := by
    intro i
    have h1 := hT i
    have : 0 ≤ m i := Finset.sum_nonneg fun x _ =>
      Set.indicator_nonneg (fun x _ => (hπ x).le) x
    rcases this.lt_or_eq with h2 | h2
    · exact h2
    · simp only [hm] at h2; rw [← h2] at h1; simp at h1; linarith
  have hmh : ∀ i, 1 / m i ≤ h := by
    intro i
    rw [div_le_iff₀ (hm0 i)]; simpa [mul_comm] using hT i
  set ν : Fin q → X → ℝ := fun i x => (T i).indicator π x / m i with hν
  have hν0 : ∀ i x, 0 ≤ ν i x := fun i x =>
    div_nonneg (Set.indicator_nonneg (fun x _ => (hπ x).le) x) (hm0 i).le
  have hν1 : ∀ i, ∑ x, ν i x = 1 := by
    intro i
    simp only [hν]
    rw [← Finset.sum_div]
    exact div_self (hm0 i).ne'
  obtain ⟨L, hL, hvis, hlen⟩ := adaptive_traversal d hd0 htri π hπ σ hσ hvar q hq ν hν0 hν1
  refine ⟨L, hL, fun i => ?_, hlen.trans ?_⟩
  · obtain ⟨x, hx, hpos⟩ := hvis i
    refine ⟨x, hx, ?_⟩
    by_contra hxT
    simp [hν, Set.indicator_of_notMem hxT] at hpos
  -- `V ≤ ∑_i ‖ν_i/π‖² = ∑_i 1/π(T_i) ≤ q h`
  set V := ∑ i, ∑ x, π x * (ν i x / π x - (∑ r, ν r x / π x) / q) ^ 2 with hV
  have hnorm : ∀ i, ∑ x, π x * (ν i x / π x) ^ 2 = 1 / m i := by
    intro i
    have hpt : ∀ x, π x * (ν i x / π x) ^ 2 = (T i).indicator π x / m i ^ 2 := by
      intro x
      have := (hπ x).ne'
      have := (hm0 i).ne'
      by_cases hx : x ∈ T i
      · simp only [hν, Set.indicator_of_mem hx]; field_simp
      · simp [hν, Set.indicator_of_notMem hx]
    rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.sum_div,
      show ∑ x, (T i).indicator π x = m i from rfl]
    have := (hm0 i).ne'
    field_simp
  have hV1 : V ≤ ∑ i, ∑ x, π x * (ν i x / π x) ^ 2 := by
    simp only [hV]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sub_mean_sq_le (by omega) _) (hπ x).le
  have hV2 : V ≤ q * h := by
    refine hV1.trans ?_
    simp only [hnorm]
    calc ∑ i, 1 / m i ≤ ∑ _i : Fin q, (h : ℝ) := Finset.sum_le_sum fun i _ => hmh i
      _ = q * h := by simp
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hπ x).le (sq_nonneg _)
  have hbound : q * V / (q - 1) ≤ 2 * (h : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : q * V ≤ q * (q * h) := mul_le_mul_of_nonneg_left hV2 (by linarith)
    nlinarith
  have hsq : Real.sqrt (q * V / (q - 1)) ≤ Real.sqrt 2 * h := by
    calc Real.sqrt (q * V / (q - 1)) ≤ Real.sqrt (2 * (h : ℝ) ^ 2) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt 2 * h := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  calc 4 * σ * Real.sqrt (q * V / (q - 1)) ≤ 4 * σ * (Real.sqrt 2 * h) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 * Real.sqrt 2 * σ * h := by ring

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Connector.lean` -/



/-! Lemma 6 of `notes/adaptive_transport_draft.pdf`: a small weighted connector. -/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {c η : W → ℝ} {ℓ : ℝ}

/-- Concatenating optimal walks along a list gives one walk visiting the whole list. -/
lemma exists_walk_tour (hH : H.Connected) (hc : ∀ v, 0 ≤ c v) (L : List W) (x : W) :
    ∃ y, ∃ p : H.Walk x y, (∀ z ∈ x :: L, z ∈ p.support) ∧
      2 * walkCost c p + c x - c y ≤ tourLength (cdist H c) (x :: L) := by
  induction L generalizing x with
  | nil =>
    refine ⟨x, SimpleGraph.Walk.nil, ?_, ?_⟩
    · simp
    · simp [walkCost, tourLength]
  | cons z L ih =>
    obtain ⟨y, p', hp'L, hp'⟩ := ih z
    obtain ⟨p0, hp0⟩ := exists_walk_cdist hH hc x z
    refine ⟨y, p0.append p', ?_, ?_⟩
    · intro t ht
      rw [SimpleGraph.Walk.mem_support_append_iff]
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inl p0.start_mem_support
      · exact Or.inr (hp'L t ht)
    · rw [walkCost_append]
      simp only [tourLength]
      linarith

/-- Weights are subadditive over finite unions. -/
lemma wsum_iUnion_le {ι : Type*} [Fintype ι] {f : W → ℝ} (hf : ∀ v, 0 ≤ f v)
    (B : ι → Set W) : wsum f (⋃ i, B i) ≤ ∑ i, wsum f (B i) := by
  classical
  unfold wsum
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ ⋃ i, B i
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    rw [Set.indicator_of_mem hv]
    calc f v = (B j).indicator f v := (Set.indicator_of_mem hj f).symm
      _ ≤ ∑ i, (B i).indicator f v :=
        Finset.single_le_sum (f := fun i => (B i).indicator f v)
          (fun i _ => Set.indicator_nonneg (fun w _ => hf w) v) (Finset.mem_univ j)
  · rw [Set.indicator_of_notMem hv]
    exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun w _ => hf w) v

/-- Lemma 6. -/
theorem exists_weighted_connector (hH : H.Connected) (hℓ : 0 < ℓ)
    (hc : ∀ v, 0 < c v) (hcℓ : ∀ v, c v ≤ ℓ) (hη : ∀ v, c v ^ 2 ≤ η v)
    (hexp : ∀ A : Set W, 0 < wsum η A → 2 * wsum η A ≤ wsum η Set.univ →
      wsum η A ≤ ℓ * wsum c (externalNeighborhood H A))
    (h : ℕ) (hh : 2 ≤ h) {q : ℕ} (hqh : q ≤ h) (U : Fin q → Set W)
    (hU : ∀ i, (U i).Nonempty)
    (hball : ∀ i, wsum η Set.univ ≤ h * wsum η (arrivalBall H c (U i) (2 * ℓ))) :
    ∃ T : Set W, T.Nonempty ∧ (H.induce T).Connected ∧ (∀ i, (T ∩ U i).Nonempty) ∧
      wsum c T ≤ 64 * h * ℓ := by
  have hc0 : ∀ v, 0 ≤ c v := fun v => (hc v).le
  have hh1 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  by_cases hq : q < 2
  · -- At most one target set: a single vertex suffices.
    obtain ⟨v, hv⟩ : ∃ v : W, ∀ i : Fin q, v ∈ U i := by
      rcases Nat.lt_succ_iff.mp hq |>.lt_or_eq with hq0 | rfl
      · obtain ⟨v⟩ := hH.nonempty
        refine ⟨v, fun i => ?_⟩
        have := i.isLt
        omega
      · obtain ⟨v, hv⟩ := hU 0
        refine ⟨v, fun i => ?_⟩
        rwa [Fin.fin_one_eq_zero i]
    refine ⟨{v}, Set.singleton_nonempty v, ?_, fun i => ⟨v, rfl, hv i⟩, ?_⟩
    · simp
    · rw [wsum_singleton]
      nlinarith [hcℓ v]
  push Not at hq
  -- The probability measure `π = η / η(H)`.
  set S := wsum η Set.univ with hS
  have hηpos : ∀ v, 0 < η v := fun v => lt_of_lt_of_le (pow_pos (hc v) 2) (hη v)
  have hSpos : 0 < S := by
    obtain ⟨v⟩ := hH.nonempty
    exact wsum_pos hηpos ⟨v, Set.mem_univ v⟩
  have hπsum : ∀ A : Set W, ∑ x, A.indicator (fun x => η x / S) x = wsum η A / S := by
    intro A
    unfold wsum
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  -- Corollary 4.
  set T : Fin q → Set W := fun i => arrivalBall H c (U i) (2 * ℓ)
  have hσ : 0 ≤ Real.sqrt 113 * ℓ := mul_nonneg (Real.sqrt_nonneg _) hℓ.le
  obtain ⟨L, hLne, hLT, hLlen⟩ := exists_short_tour (cdist H c) (cdist_self hc0)
    (cdist_triangle hH hc0) (fun x => η x / S)
    (fun x => div_pos (hηpos x) hSpos)
    (Real.sqrt 113 * ℓ) hσ
    (fun f hf => by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact lipschitz_variance_le hH hℓ hc hcℓ hη hexp f hf)
    h q hq hqh T
    (fun i => by
      rw [hπsum, mul_div_assoc', le_div_iff₀ hSpos, one_mul]
      exact hball i)
  -- The walk through the tour.
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hLne
  obtain ⟨y, p, hpL, hp⟩ := exists_walk_tour hH hc0 L' x
  -- Arrival walks into each `U i`.
  have hpick : ∀ i, ∃ z ∈ x :: L', z ∈ T i := hLT
  choose z hzL hzT using hpick
  have harr : ∀ i, ∃ u ∈ U i, ∃ r : H.Walk u (z i), walkCost c r ≤ 2 * ℓ := by
    intro i
    obtain ⟨u, hu, r, hr, -⟩ := exists_walk_arrival hH (hU i) hc0 (z i)
    exact ⟨u, hu, r, hr ▸ hzT i⟩
  choose u hu r hr using harr
  set P : Set W := {w | w ∈ p.support}
  set R : Fin q → Set W := fun i => {w | w ∈ (r i).support}
  have hzP : ∀ i, z i ∈ P := fun i => hpL _ (hzL i)
  have hzR : ∀ i, z i ∈ R i := fun i => (r i).end_mem_support
  refine ⟨P ∪ ⋃ i, R i, ⟨x, Or.inl p.start_mem_support⟩, ?_, ?_, ?_⟩
  · apply SimpleGraph.induce_connected_of_patches x (Or.inl p.start_mem_support)
    intro v hv
    rcases hv with hv | hv
    · exact ⟨P, Set.subset_union_left, p.start_mem_support, hv,
        p.connected_induce_support ⟨x, _⟩ ⟨v, hv⟩⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      have hconn : (H.induce (P ∪ R i)).Connected :=
        SimpleGraph.induce_union_connected p.connected_induce_support.preconnected
          (r i).connected_induce_support.preconnected ⟨z i, hzP i, hzR i⟩
      exact ⟨P ∪ R i, Set.union_subset_union_right _ (Set.subset_iUnion R i),
        Or.inl p.start_mem_support, Or.inr hi, hconn ⟨x, _⟩ ⟨v, _⟩⟩
  · intro i
    exact ⟨u i, Or.inr (Set.mem_iUnion.mpr ⟨i, (r i).start_mem_support⟩), hu i⟩
  · -- Cost bookkeeping.
    have hP : wsum c P ≤ 2 * Real.sqrt 2 * Real.sqrt 113 * ℓ * h + ℓ := by
      have h1 := wsum_support_le hc0 p
      have hwc : 2 * walkCost c p ≤ 4 * Real.sqrt 2 * (Real.sqrt 113 * ℓ) * h - c x + c y := by
        linarith
      nlinarith [hcℓ x, hcℓ y, hc x]
    have hR : ∀ i, wsum c (R i) ≤ 3 * ℓ := by
      intro i
      have := wsum_support_le hc0 (r i)
      linarith [hr i, hcℓ (u i)]
    have hRsum : ∑ i, wsum c (R i) ≤ q * (3 * ℓ) := by
      calc ∑ i, wsum c (R i) ≤ ∑ _i : Fin q, 3 * ℓ := Finset.sum_le_sum fun i _ => hR i
        _ = q * (3 * ℓ) := by simp
    have hsq : Real.sqrt 2 * Real.sqrt 113 ≤ 16 := by
      rw [← Real.sqrt_mul (by norm_num)]
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hqR : (q : ℝ) ≤ h := by exact_mod_cast hqh
    calc wsum c (P ∪ ⋃ i, R i) ≤ wsum c P + wsum c (⋃ i, R i) := wsum_union_le hc0
      _ ≤ wsum c P + ∑ i, wsum c (R i) := by linarith [wsum_iUnion_le hc0 R]
      _ ≤ 64 * h * ℓ := by
        have hhℓ : 0 ≤ (h : ℝ) * ℓ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hsq hhℓ, mul_le_mul_of_nonneg_right hqR hℓ.le]

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Proposition.lean` -/



/-!
Proposition 7 of `notes/adaptive_transport_draft.pdf`: the extremal clique
model. A half-balanced separator leaves every component, here a piece of
the complement, with at most half of the total `η`-mass.

The proof follows Section 3 of the notes. Assuming no cheap half-balanced
separator exists, we consider configurations (`HalfConfig`): an active region
`H`, a discarded set `X`, and a clique model of branches next to `H`. A
configuration whose region has the fewest vertices admits none of the three
moves (weighted expansion, absorbing a warm attachment set, adding a branch),
and the last move is always available by Lemma 6.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

variable {V : Type*} [Fintype V]

section Helpers

variable {G : SimpleGraph V}

private lemma wsum_biUnion_le {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (B : Finset (Set V))
    (F : Set V → Set V) : wsum f (⋃ C ∈ B, F C) ≤ ∑ C ∈ B, wsum f (F C) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [wsum_empty]
  | insert C B hC ih =>
    rw [Finset.sum_insert hC, Finset.set_biUnion_insert]
    exact (wsum_union_le hf).trans (by linarith)

/-- Two sets each carrying more than half of the total mass intersect. -/
private lemma heavy_inter_nonempty {η : V → ℝ} (hη : ∀ v, 0 ≤ η v) {A B : Set V}
    (hA : wsum η Set.univ < 2 * wsum η A) (hB : wsum η Set.univ < 2 * wsum η B) :
    (A ∩ B).Nonempty := by
  by_contra hn
  have hd : Disjoint A B :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn)
  have h1 := wsum_union (f := η) hd
  have h2 := wsum_mono hη (Set.subset_univ (A ∪ B))
  linarith

/-- A heavy connected set avoiding the boundary of a light set misses it. -/
private lemma heavy_disjoint {η : V → ℝ} (hη : ∀ v, 0 ≤ η v) {M : ℝ} {R A K : Set V}
    (hK : (G.induce K).Connected) (hKR : K ⊆ R \ internalBoundary G R A)
    (hA : 2 * wsum η A ≤ M) (hKh : M < 2 * wsum η K) : Disjoint K A := by
  apply Set.disjoint_left.mpr
  intro u hu huA
  have hKA : K ⊆ A := by
    apply connected_closed_subset hK ⟨u, hu, huA⟩
    intro x hx y hy hxy
    by_contra hyA
    exact (hKR hy).2 ⟨⟨(hKR hy).1, x, hx.2, hxy⟩, hyA⟩
  have := wsum_mono hη hKA
  linarith

omit [Fintype V] in
/-- A connected set together with connected sets attached to it is connected. -/
private lemma connected_union_of_attached {C A : Set V} (hC : (G.induce C).Connected)
    (hA : ∀ x ∈ A, ∃ S ⊆ C ∪ A, x ∈ S ∧ (G.induce S).Connected ∧ (S ∩ C).Nonempty) :
    (G.induce (C ∪ A)).Connected := by
  have hlift : ∀ S (hS : S ⊆ C ∪ A), (G.induce S).Connected → ∀ x (hx : x ∈ S) y (hy : y ∈ S),
      (G.induce (C ∪ A)).Reachable ⟨x, hS hx⟩ ⟨y, hS hy⟩ := by
    intro S hS hc x hx y hy
    exact (hc ⟨x, hx⟩ ⟨y, hy⟩).map (G.induceHomOfLE hS).toHom
  obtain ⟨c0⟩ := hC.nonempty
  have hC' : C ⊆ C ∪ A := Set.subset_union_left
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨c0.val, hC' c0.property⟩, ?_⟩
  rintro ⟨x, hx | hx⟩
  · exact hlift C hC' hC _ c0.property x hx
  · obtain ⟨S, hS, hxS, hcS, y, hyS, hyC⟩ := hA x hx
    exact (hlift C hC' hC _ c0.property y hyC).trans (hlift S hS hcS y hyS x hxS)

end Helpers

/-- The fixed data of the proof of Proposition 7, under the assumption that
no half-balanced separator of cost at most `K = (h + 1) a + 3M/ℓ` exists. -/
structure HalfSetting (G : SimpleGraph V) (h : ℕ) (c η : V → ℝ) (ℓ a b M : ℝ) :
    Prop where
  two_le : 2 ≤ h
  minor_free : ¬HasCliqueMinor G h
  cost_pos : ∀ v, 0 < c v
  cost_sq : ∀ v, c v ^ 2 ≤ η v
  scale_pos : 0 < ℓ
  a_eq : a = 64 * h * ℓ
  b_eq : b = M / (h * ℓ)
  mass_eq : wsum η Set.univ = M
  no_separator : ∀ Z : Set V, wsum c Z ≤ (h + 1) * a + 3 * M / ℓ →
    ∃ P, IsPiece G Zᶜ P ∧ M < 2 * wsum η P

/-- A configuration `(H, X, C₁, …, C_q)` of Section 3. -/
structure HalfConfig (G : SimpleGraph V) (c η : V → ℝ) (ℓ a b M : ℝ) where
  region : Set V
  discarded : Set V
  branches : Finset (Set V)
  connected : (G.induce region).Connected
  heavy : M < 2 * wsum η region
  region_cost : ∀ v ∈ region, c v ≤ ℓ
  branch_connected : ∀ C ∈ branches, (G.induce C).Connected
  region_branch : ∀ C ∈ branches, Disjoint region C
  branch_disjoint : (↑branches : Set (Set V)).Pairwise Disjoint
  branch_adjacent : ∀ C ∈ branches, ∀ D ∈ branches, C ≠ D →
    ∃ u ∈ C, ∃ v ∈ D, G.Adj u v
  boundary : ∀ u ∈ region, ∀ v, G.Adj u v → v ∉ region →
    v ∈ discarded ∨ ∃ C ∈ branches, v ∈ C
  budget : wsum η region + ℓ * wsum c discarded ≤ M
  branch_bound : ∀ C ∈ branches, wsum c C ≤ a ∨ wsum c (neighborsIn G region C) ≤ b

section Configurations

variable {G : SimpleGraph V} {h : ℕ} {c η : V → ℝ} {ℓ a b M : ℝ}

namespace HalfSetting

variable (St : HalfSetting G h c η ℓ a b M)
include St

lemma cost_nonneg : ∀ v, 0 ≤ c v := fun v => (St.cost_pos v).le

lemma mass_pos : ∀ v, 0 < η v := fun v => (pow_pos (St.cost_pos v) 2).trans_le (St.cost_sq v)

lemma mass_nonneg : ∀ v, 0 ≤ η v := fun v => (St.mass_pos v).le

lemma M_nonneg : 0 ≤ M := St.mass_eq ▸ wsum_nonneg St.mass_nonneg

lemma h_pos : (0 : ℝ) < h := by
  have := St.two_le
  have : (2 : ℝ) ≤ h := by exact_mod_cast this
  linarith

lemma a_nonneg : 0 ≤ a := by
  rw [St.a_eq]
  have := St.h_pos
  have := St.scale_pos
  positivity

lemma b_nonneg : 0 ≤ b := by
  rw [St.b_eq]
  have := St.h_pos
  have := St.scale_pos
  have := St.M_nonneg
  positivity

lemma h_mul_b : (h : ℝ) * b = M / ℓ := by
  rw [St.b_eq]
  have := St.h_pos
  have := St.scale_pos
  field_simp

lemma b_le : b ≤ M / ℓ := by
  have h1 := St.h_mul_b
  have h2 := St.b_nonneg
  have h3 : (2 : ℝ) ≤ h := by exact_mod_cast St.two_le
  nlinarith

lemma div_h_le_half : M / h ≤ M / 2 := by
  have h3 : (2 : ℝ) ≤ h := by exact_mod_cast St.two_le
  exact div_le_div_of_nonneg_left St.M_nonneg (by norm_num) h3

lemma wsum_le_M (A : Set V) : wsum η A ≤ M :=
  St.mass_eq ▸ wsum_mono St.mass_nonneg (Set.subset_univ A)

end HalfSetting

omit [Fintype V] in
private lemma connected_nonempty {A : Set V} (hc : (G.induce A).Connected) : A.Nonempty := by
  obtain ⟨u⟩ := hc.nonempty
  exact ⟨u, u.property⟩

namespace HalfConfig

lemma card_lt (D : HalfConfig G c η ℓ a b M) (hm : ¬HasCliqueMinor G h) :
    D.branches.card < h := by
  classical
  by_contra! hh
  let e := (Fintype.equivFin ↥D.branches).symm
  let f : Fin h → ↥D.branches := fun i => e (Fin.castLE (by simpa using hh) i)
  have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective _)
  apply hm
  refine ⟨fun i => (f i).val, ?_, ?_, ?_, ?_⟩
  · intro i; exact connected_nonempty (D.branch_connected _ (f i).property)
  · intro i; exact D.branch_connected _ (f i).property
  · intro i j hij
    exact D.branch_disjoint (f i).property (f j).property
      (fun he => hij (hf (Subtype.ext he)))
  · intro i j hij
    exact D.branch_adjacent _ (f i).property _ (f j).property
      (fun he => hij (hf (Subtype.ext he)))

/-- `F_i`: the branch itself if it is cheap, and its attachment set otherwise. -/
noncomputable def cut (D : HalfConfig G c η ℓ a b M) (C : Set V) : Set V :=
  if wsum c C ≤ a then C else neighborsIn G D.region C

/-- Robustness (5), in the form of a heavy component of `H - Y` whose
boundary inside `H` lies in `Y`. -/
lemma robust (St : HalfSetting G h c η ℓ a b M) (D : HalfConfig G c η ℓ a b M)
    (Y : Set V) (hY : wsum c Y ≤ a + M / ℓ) :
    ∃ H', H' ⊆ D.region \ Y ∧ (G.induce H').Connected ∧ M < 2 * wsum η H' ∧
      ∀ u ∈ H', ∀ v ∈ D.region, G.Adj u v → v ∉ H' → v ∈ Y := by
  have hc0 := St.cost_nonneg
  have hη0 := St.mass_nonneg
  have ha0 := St.a_nonneg
  have hb0 := St.b_nonneg
  let F := ⋃ C ∈ D.branches, D.cut C
  have hcut : ∀ C ∈ D.branches, wsum c (D.cut C) ≤ a + b := by
    intro C hC
    unfold cut
    split_ifs with hs
    · linarith
    · have := (D.branch_bound C hC).resolve_left hs
      linarith
  have hq : (D.branches.card : ℝ) ≤ h := by exact_mod_cast (D.card_lt St.minor_free).le
  have hF : wsum c F ≤ h * a + M / ℓ := by
    calc
      wsum c F ≤ ∑ C ∈ D.branches, wsum c (D.cut C) := wsum_biUnion_le hc0 _ _
      _ ≤ ∑ _C ∈ D.branches, (a + b) := Finset.sum_le_sum hcut
      _ = D.branches.card * (a + b) := by simp [mul_add]
      _ ≤ h * (a + b) := mul_le_mul_of_nonneg_right hq (by linarith)
      _ = h * a + M / ℓ := by rw [mul_add, St.h_mul_b]
  have hX : wsum c D.discarded ≤ M / ℓ := by
    rw [le_div_iff₀ St.scale_pos]
    have := D.budget
    have := wsum_nonneg (A := D.region) hη0
    linarith
  let Z := D.discarded ∪ F ∪ Y
  have hZ : wsum c Z ≤ (h + 1) * a + 3 * M / ℓ := by
    have h1 := wsum_union_le (A := D.discarded ∪ F) (B := Y) hc0
    have h2 := wsum_union_le (A := D.discarded) (B := F) hc0
    have h3 : 3 * M / ℓ = 3 * (M / ℓ) := by ring
    rw [h3]
    linarith
  obtain ⟨P, hP, hPh⟩ := St.no_separator Z hZ
  have hPR : P ⊆ D.region := by
    apply connected_closed_subset hP.2.2.1
      (heavy_inter_nonempty hη0 (St.mass_eq ▸ hPh) (St.mass_eq ▸ D.heavy))
    intro u hu v hv huv
    by_contra hvR
    have hvZ : v ∉ Z := hP.1 hv
    have huZ : u ∉ Z := hP.1 hu.1
    rcases D.boundary u hu.2 v huv hvR with hvX | ⟨B, hB, hvB⟩
    · exact hvZ (Or.inl (Or.inl hvX))
    · by_cases hs : wsum c B ≤ a
      · exact hvZ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨B, hB, by
          simpa [cut, hs] using hvB⟩)))
      · exact huZ (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨B, hB, by
          simp only [cut, if_neg hs, neighborsIn, Set.mem_setOf_eq]
          exact ⟨hu.2, v, hvB, huv.symm⟩⟩)))
  obtain ⟨H', hPH', hH', hcH', hbH'⟩ := exists_region_component (G := G) hP.2.2.1
    (fun x hx => ⟨hPR hx, fun hy => hP.1 hx (Or.inr hy)⟩)
  exact ⟨H', hH', hcH', lt_of_lt_of_le hPh (by linarith [wsum_mono hη0 hPH']), hbH'⟩

lemma branch_bound_mono (D : HalfConfig G c η ℓ a b M) (hc0 : ∀ v, 0 ≤ c v) {H : Set V}
    (hH : H ⊆ D.region) :
    ∀ C ∈ D.branches, wsum c C ≤ a ∨ wsum c (neighborsIn G H C) ≤ b := by
  intro C hC
  rcases D.branch_bound C hC with hs | hs
  · exact Or.inl hs
  · exact Or.inr ((wsum_mono hc0 (neighborsIn_mono hH)).trans hs)

/-- Discard branches with no neighbor in the region. -/
noncomputable def trim (D : HalfConfig G c η ℓ a b M) : HalfConfig G c η ℓ a b M := by
  classical
  exact { D with
    branches := D.branches.filter (fun C => (neighborsIn G D.region C).Nonempty)
    branch_connected := fun C hC => D.branch_connected C (Finset.mem_filter.mp hC).1
    region_branch := fun C hC => D.region_branch C (Finset.mem_filter.mp hC).1
    branch_disjoint := fun C hC B hB hne => D.branch_disjoint
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hB).1 hne
    branch_adjacent := fun C hC B hB hne => D.branch_adjacent C
      (Finset.mem_filter.mp hC).1 B (Finset.mem_filter.mp hB).1 hne
    boundary := by
      intro u hu v huv hv
      rcases D.boundary u hu v huv hv with hx | ⟨C, hC, hvC⟩
      · exact Or.inl hx
      · exact Or.inr ⟨C, Finset.mem_filter.mpr ⟨hC, u, hu, v, hvC, huv.symm⟩, hvC⟩
    branch_bound := fun C hC => D.branch_bound C (Finset.mem_filter.mp hC).1 }

lemma exists_minimal (hex : Nonempty (HalfConfig G c η ℓ a b M)) :
    ∃ D : HalfConfig G c η ℓ a b M,
      (∀ E : HalfConfig G c η ℓ a b M, D.region.ncard ≤ E.region.ncard) ∧
      ∀ C ∈ D.branches, (neighborsIn G D.region C).Nonempty := by
  classical
  have hn : ∃ n : ℕ, ∃ D : HalfConfig G c η ℓ a b M, D.region.ncard = n := by
    obtain ⟨D⟩ := hex
    exact ⟨_, D, rfl⟩
  obtain ⟨D, hD⟩ := Nat.find_spec hn
  refine ⟨D.trim, ?_, ?_⟩
  · intro E
    change D.region.ncard ≤ E.region.ncard
    rw [hD]
    exact Nat.find_min' hn ⟨E, rfl⟩
  · intro C hC
    exact (Finset.mem_filter.mp hC).2

/-- The expansion move: shrink the region, discarding the cut `Y`. -/
def shrink (D : HalfConfig G c η ℓ a b M) (hc0 : ∀ v, 0 ≤ c v) (H Y : Set V)
    (hH : H ⊆ D.region) (hc : (G.induce H).Connected) (hh : M < 2 * wsum η H)
    (hb : ∀ u ∈ H, ∀ v ∈ D.region, G.Adj u v → v ∉ H → v ∈ Y)
    (hbudget : wsum η H + ℓ * wsum c (D.discarded ∪ Y) ≤ M) :
    HalfConfig G c η ℓ a b M where
  region := H
  discarded := D.discarded ∪ Y
  branches := D.branches
  connected := hc
  heavy := hh
  region_cost := fun v hv => D.region_cost v (hH hv)
  branch_connected := D.branch_connected
  region_branch := fun C hC => (D.region_branch C hC).mono_left hH
  branch_disjoint := D.branch_disjoint
  branch_adjacent := D.branch_adjacent
  boundary := by
    intro u hu v huv hv
    by_cases hvR : v ∈ D.region
    · exact Or.inl (Or.inr (hb u hu v hvR huv hv))
    · rcases D.boundary u (hH hu) v huv hvR with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
  budget := hbudget
  branch_bound := D.branch_bound_mono hc0 hH

/-- The warm-attachment move: enlarge the branch `C` by `A`. -/
noncomputable def absorb (D : HalfConfig G c η ℓ a b M) (hc0 : ∀ v, 0 ≤ c v)
    (hη0 : ∀ v, 0 ≤ η v) (C : Set V) (hC : C ∈ D.branches) (H A : Set V)
    (hH : H ⊆ D.region \ A) (hA : A ⊆ D.region)
    (hcH : (G.induce H).Connected) (hh : M < 2 * wsum η H)
    (hcA : (G.induce (C ∪ A)).Connected)
    (hb : ∀ u ∈ H, ∀ v ∈ D.region, G.Adj u v → v ∉ H → v ∈ A)
    (hbound : wsum c (neighborsIn G H (C ∪ A)) ≤ b) :
    HalfConfig G c η ℓ a b M := by
  classical
  have hHR : H ⊆ D.region := fun _ hx => (hH hx).1
  have hdis : ∀ B ∈ D.branches.erase C, Disjoint (C ∪ A) B := by
    intro B hB
    obtain ⟨hne, hB⟩ := Finset.mem_erase.mp hB
    exact (Set.disjoint_union_left).mpr
      ⟨D.branch_disjoint hC hB hne.symm, (D.region_branch B hB).mono_left hA⟩
  have hadj : ∀ B ∈ D.branches.erase C, ∃ u ∈ C ∪ A, ∃ v ∈ B, G.Adj u v := by
    intro B hB
    obtain ⟨hne, hB⟩ := Finset.mem_erase.mp hB
    obtain ⟨u, hu, v, hv, huv⟩ := D.branch_adjacent C hC B hB hne.symm
    exact ⟨u, Or.inl hu, v, hv, huv⟩
  have hcover : ∀ B ∈ D.branches, ∀ v ∈ B,
      ∃ B' ∈ insert (C ∪ A) (D.branches.erase C), v ∈ B' := by
    intro B hB v hv
    by_cases he : B = C
    · subst B; exact ⟨C ∪ A, Finset.mem_insert_self _ _, Or.inl hv⟩
    · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hB⟩), hv⟩
  exact {
    region := H
    discarded := D.discarded
    branches := insert (C ∪ A) (D.branches.erase C)
    connected := hcH
    heavy := hh
    region_cost := fun v hv => D.region_cost v (hHR hv)
    branch_connected := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hcA
      · exact D.branch_connected B (Finset.mem_erase.mp hB).2
    region_branch := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Set.disjoint_union_right.mpr
          ⟨(D.region_branch C hC).mono_left hHR,
            Set.disjoint_left.mpr (fun _ hx => (hH hx).2)⟩
      · exact (D.region_branch B (Finset.mem_erase.mp hB).2).mono_left hHR
    branch_disjoint := by
      intro B hB E hE hne
      rcases Finset.mem_insert.mp hB with he | hB
      · subst B
        rcases Finset.mem_insert.mp hE with he | hE
        · exact (hne he.symm).elim
        · exact hdis E hE
      · rcases Finset.mem_insert.mp hE with he | hE
        · subst E; exact (hdis B hB).symm
        · exact D.branch_disjoint (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hE).2 hne
    branch_adjacent := by
      intro B hB E hE hne
      rcases Finset.mem_insert.mp hB with he | hB
      · subst B
        rcases Finset.mem_insert.mp hE with he | hE
        · exact (hne he.symm).elim
        · exact hadj E hE
      · rcases Finset.mem_insert.mp hE with he | hE
        · subst E
          obtain ⟨u, hu, v, hv, huv⟩ := hadj B hB
          exact ⟨v, hv, u, hu, huv.symm⟩
        · exact D.branch_adjacent B (Finset.mem_erase.mp hB).2 E (Finset.mem_erase.mp hE).2 hne
    boundary := by
      intro u hu v huv hv
      by_cases hvR : v ∈ D.region
      · exact Or.inr ⟨C ∪ A, Finset.mem_insert_self _ _, Or.inr (hb u hu v hvR huv hv)⟩
      · rcases D.boundary u (hHR hu) v huv hvR with hx | ⟨B, hB, hvB⟩
        · exact Or.inl hx
        · exact Or.inr (hcover B hB v hvB)
    budget := by
      have := wsum_mono hη0 hHR
      linarith [D.budget]
    branch_bound := by
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Or.inr hbound
      · exact D.branch_bound_mono hc0 hHR B (Finset.mem_erase.mp hB).2 }

/-- Adding the connector `T` as a new branch. -/
noncomputable def addBranch (D : HalfConfig G c η ℓ a b M) (hc0 : ∀ v, 0 ≤ c v)
    (hη0 : ∀ v, 0 ≤ η v) (H T : Set V) (hH : H ⊆ D.region \ T) (hT : T ⊆ D.region)
    (hcH : (G.induce H).Connected) (hh : M < 2 * wsum η H)
    (hcT : (G.induce T).Connected) (hsize : wsum c T ≤ a)
    (hb : ∀ u ∈ H, ∀ v ∈ D.region, G.Adj u v → v ∉ H → v ∈ T)
    (hadj : ∀ C ∈ D.branches, ∃ u ∈ T, ∃ v ∈ C, G.Adj u v) :
    HalfConfig G c η ℓ a b M := by
  classical
  have hHR : H ⊆ D.region := fun _ hx => (hH hx).1
  have hdT : ∀ C ∈ D.branches, Disjoint T C := fun C hC => (D.region_branch C hC).mono_left hT
  exact {
    region := H
    discarded := D.discarded
    branches := insert T D.branches
    connected := hcH
    heavy := hh
    region_cost := fun v hv => D.region_cost v (hHR hv)
    branch_connected := by
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hcT
      · exact D.branch_connected C hC
    region_branch := by
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact Set.disjoint_left.mpr (fun _ hx => (hH hx).2)
      · exact (D.region_branch C hC).mono_left hHR
    branch_disjoint := by
      intro C hC B hB hne
      rcases Finset.mem_insert.mp hC with he | hC
      · subst C
        rcases Finset.mem_insert.mp hB with he | hB
        · exact (hne he.symm).elim
        · exact hdT B hB
      · rcases Finset.mem_insert.mp hB with he | hB
        · subst B; exact (hdT C hC).symm
        · exact D.branch_disjoint hC hB hne
    branch_adjacent := by
      intro C hC B hB hne
      rcases Finset.mem_insert.mp hC with he | hC
      · subst C
        rcases Finset.mem_insert.mp hB with he | hB
        · exact (hne he.symm).elim
        · exact hadj B hB
      · rcases Finset.mem_insert.mp hB with he | hB
        · subst B
          obtain ⟨u, hu, v, hv, huv⟩ := hadj C hC
          exact ⟨v, hv, u, hu, huv.symm⟩
        · exact D.branch_adjacent C hC B hB hne
    boundary := by
      intro u hu v huv hv
      by_cases hvR : v ∈ D.region
      · exact Or.inr ⟨T, Finset.mem_insert_self _ _, hb u hu v hvR huv hv⟩
      · rcases D.boundary u (hHR hu) v huv hvR with hx | ⟨C, hC, hvC⟩
        · exact Or.inl hx
        · exact Or.inr ⟨C, Finset.mem_insert_of_mem hC, hvC⟩
    budget := by
      have := wsum_mono hη0 hHR
      linarith [D.budget]
    branch_bound := by
      intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact Or.inl hsize
      · exact D.branch_bound_mono hc0 hHR C hC }

end HalfConfig

section Minimal

variable (St : HalfSetting G h c η ℓ a b M) (D : HalfConfig G c η ℓ a b M)
  (hmin : ∀ E : HalfConfig G c η ℓ a b M, D.region.ncard ≤ E.region.ncard)
include St hmin

omit St in
/-- A move to a configuration on a proper subset of the region is impossible. -/
lemma region_not_shrink {H : Set V} (hH : H ⊆ D.region) {x : V} (hx : x ∈ D.region)
    (hxH : x ∉ H) (E : HalfConfig G c η ℓ a b M) (hE : E.region = H) : False := by
  have h1 := hmin E
  rw [hE] at h1
  have h2 := Set.ncard_lt_ncard (Set.ssubset_iff_of_subset hH |>.mpr ⟨x, hx, hxH⟩)
  omega

/-- Weighted expansion (hypothesis (1)) in the minimal configuration. -/
lemma expansion_ambient (A : Set V) (hAR : A ⊆ D.region) (hpos : 0 < wsum η A)
    (hsize : 2 * wsum η A ≤ wsum η D.region) :
    wsum η A ≤ ℓ * wsum c (internalBoundary G D.region A) := by
  have hc0 := St.cost_nonneg
  have hη0 := St.mass_nonneg
  have hℓ := St.scale_pos
  refine le_of_not_gt fun hlt => ?_
  set Y := internalBoundary G D.region A
  have hY : wsum c Y ≤ a + M / ℓ := by
    have h1 : ℓ * wsum c Y ≤ M := by linarith [St.wsum_le_M A]
    have h2 : wsum c Y ≤ M / ℓ := by rw [le_div_iff₀ hℓ]; linarith
    linarith [St.a_nonneg]
  obtain ⟨H', hH', hcH', hhH', hbH'⟩ := D.robust St Y hY
  have hAM : 2 * wsum η A ≤ M := by
    have := mul_nonneg hℓ.le (wsum_nonneg (A := D.discarded) hc0)
    linarith [D.budget]
  have hHA : Disjoint H' A := heavy_disjoint hη0 hcH' hH' hAM hhH'
  have hHR : H' ⊆ D.region := fun _ hx => (hH' hx).1
  have hbudget : wsum η H' + ℓ * wsum c (D.discarded ∪ Y) ≤ M := by
    have h1 := mul_le_mul_of_nonneg_left (wsum_union_le (A := D.discarded) (B := Y) hc0) hℓ.le
    have h2 := wsum_union (f := η) hHA
    have h3 := wsum_mono hη0 (Set.union_subset hHR hAR)
    linarith [D.budget]
  obtain ⟨x, hxA⟩ : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, wsum_empty] at hpos
    exact lt_irrefl _ hpos
  exact region_not_shrink D hmin hHR (hAR hxA) (Set.disjoint_right.mp hHA hxA)
    (D.shrink hc0 H' Y hHR hcH' hhH' hbH' hbudget) rfl

/-- Claim (6) in ambient form: a warm attachment set cannot be absorbed. -/
lemma absorb_impossible (C : Set V) (hC : C ∈ D.branches) (A : Set V)
    (hAR : A ⊆ D.region) (hNA : neighborsIn G D.region C ⊆ A)
    (hN : (neighborsIn G D.region C).Nonempty)
    (hcA : (G.induce (C ∪ A)).Connected) (hηA : wsum η A ≤ M / h)
    (hcY : wsum c (internalBoundary G D.region A) ≤ b) : False := by
  have hc0 := St.cost_nonneg
  have hη0 := St.mass_nonneg
  set Y := internalBoundary G D.region A
  have hY : wsum c Y ≤ a + M / ℓ := by linarith [St.b_le, St.a_nonneg]
  obtain ⟨K, hK, hcK, hhK, -⟩ := D.robust St Y hY
  have hKA : Disjoint K A :=
    heavy_disjoint hη0 hcK hK (by linarith [St.div_h_le_half]) hhK
  obtain ⟨H', hKH', hH', hcH', hbH'⟩ := exists_region_component (G := G) hcK
    (fun x hx => ⟨(hK hx).1, Set.disjoint_left.mp hKA hx⟩)
  have hhH' : M < 2 * wsum η H' := lt_of_lt_of_le hhK (by linarith [wsum_mono hη0 hKH'])
  have hHR : H' ⊆ D.region := fun _ hx => (hH' hx).1
  have hbound : wsum c (neighborsIn G H' (C ∪ A)) ≤ b := by
    refine le_trans (wsum_mono hc0 ?_) hcY
    rintro v ⟨hv, u, hu | hu, huv⟩
    · exact ((hH' hv).2 (hNA ⟨hHR hv, u, hu, huv⟩)).elim
    · exact ⟨⟨hHR hv, u, hu, huv⟩, (hH' hv).2⟩
  obtain ⟨x, hx⟩ := hN
  exact region_not_shrink D hmin hHR hx.1 (fun hxH => (hH' hxH).2 (hNA hx))
    (D.absorb hc0 hη0 C hC H' A hH' hAR hcH' hhH' hcA hbH' hbound) rfl

/-- Adding a cheap connector meeting every attachment set is impossible. -/
lemma connector_impossible (T : Set V) (hT : T ⊆ D.region) (hcT : (G.induce T).Connected)
    (hsize : wsum c T ≤ a) (hadj : ∀ C ∈ D.branches, ∃ u ∈ T, ∃ v ∈ C, G.Adj u v) :
    False := by
  have hc0 := St.cost_nonneg
  have hη0 := St.mass_nonneg
  have hY : wsum c T ≤ a + M / ℓ := by
    have : 0 ≤ M / ℓ := div_nonneg St.M_nonneg St.scale_pos.le
    linarith
  obtain ⟨H', hH', hcH', hhH', hbH'⟩ := D.robust St T hY
  have hHR : H' ⊆ D.region := fun _ hx => (hH' hx).1
  obtain ⟨x, hx⟩ := connected_nonempty hcT
  exact region_not_shrink D hmin hHR (hT hx) (fun hxH => (hH' hxH).2 hx)
    (D.addBranch hc0 hη0 H' T hH' hT hcH' hhH' hcT hsize hbH' hadj) rfl

/-- The minimal configuration admits a connector by Lemma 6, a contradiction. -/
lemma minimal_false (htouch : ∀ C ∈ D.branches, (neighborsIn G D.region C).Nonempty) :
    False := by
  classical
  have hc0 := St.cost_nonneg
  have hη0 := St.mass_nonneg
  have hℓ := St.scale_pos
  set R := D.region with hRdef
  have hRuniv : Subtype.val '' (Set.univ : Set R) = R := by simp
  have hc' : ∀ v : R, 0 < c v := fun v => St.cost_pos v
  have hc0' : ∀ v : R, 0 ≤ c v := fun v => hc0 v
  have hcℓ' : ∀ v : R, c v ≤ ℓ := fun v => D.region_cost v v.property
  have hη' : ∀ v : R, c v ^ 2 ≤ η v := fun v => St.cost_sq v
  have hexp : ∀ A : Set R, 0 < wsum (fun x : R => η x) A →
      2 * wsum (fun x : R => η x) A ≤ wsum (fun x : R => η x) Set.univ →
      wsum (fun x : R => η x) A ≤
        ℓ * wsum (fun x : R => c x) (externalNeighborhood (G.induce R) A) := by
    intro A h1 h2
    rw [wsum_subtype] at h1
    rw [wsum_subtype, wsum_subtype, hRuniv] at h2
    rw [wsum_subtype, wsum_subtype, lift_internalBoundary]
    exact expansion_ambient St D hmin _ (by rintro _ ⟨x, -, rfl⟩; exact x.property) h1 h2
  let U : Set V → Set R := fun C => {x | x.val ∈ neighborsIn G R C}
  have hU : ∀ C ∈ D.branches, (U C).Nonempty := by
    intro C hC
    obtain ⟨v, hv⟩ := htouch C hC
    exact ⟨⟨v, hv.1⟩, hv⟩
  have hball : ∀ C ∈ D.branches, M ≤ h * wsum (fun x : R => η x)
      (arrivalBall (G.induce R) (fun x : R => c x) (U C) (2 * ℓ)) := by
    intro C hC
    refine le_of_not_gt fun hlt => ?_
    have hK : ∀ r, 0 ≤ r → r ≤ 0 + ℓ → b ≤ wsum (fun x : R => c x)
        (externalNeighborhood (G.induce R)
          (arrivalBall (G.induce R) (fun x : R => c x) (U C) r)) := by
      intro r hr0 hrℓ
      refine le_of_not_gt fun hlt2 => ?_
      set A' := arrivalBall (G.induce R) (fun x : R => c x) (U C) r with hA'
      apply absorb_impossible St D hmin C hC (Subtype.val '' A')
      · rintro _ ⟨x, -, rfl⟩
        exact x.property
      · intro v hv
        exact ⟨⟨v, hv.1⟩, subset_arrivalBall hc0' hr0 (show (⟨v, hv.1⟩ : R) ∈ U C from hv), rfl⟩
      · exact htouch C hC
      · apply connected_union_of_attached (D.branch_connected C hC)
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨u, hu, p, hp⟩ := exists_walk_in_arrivalBall D.connected (hU C hC) hc0' hy
        obtain ⟨w, hwC, hwu⟩ := hu.2
        refine ⟨C ∪ Subtype.val '' {z | z ∈ p.support}, ?_, ?_, ?_, ?_⟩
        · exact Set.union_subset_union_right _ (Set.image_mono hp)
        · exact Or.inr ⟨y, p.end_mem_support, rfl⟩
        · exact SimpleGraph.connected_induce_union (D.branch_connected C hC).preconnected
            (induce_connected_lift p.connected_induce_support).preconnected hwC
            ⟨u, p.start_mem_support, rfl⟩ hwu
        · exact ⟨w, Or.inl hwC, hwC⟩
      · rw [← wsum_subtype]
        have hmono := wsum_mono (fun x : R => hη0 x)
          (arrivalBall_mono (H := G.induce R) (c := fun x : R => c x) (U := U C)
            (show r ≤ 2 * ℓ by linarith))
        refine hmono.trans ?_
        rw [le_div_iff₀ St.h_pos]
        linarith
      · rw [← lift_internalBoundary, ← wsum_subtype]
        exact hlt2.le
    have hfi := frontier_integral D.connected (hU C hC) hℓ hc' hcℓ' hη' 0 b hK
    rw [zero_add] at hfi
    have hsub := wsum_mono (fun x : R => hη0 x)
      (Set.diff_subset (s := arrivalBall (G.induce R) (fun x : R => c x) (U C) (2 * ℓ))
        (t := arrivalBall (G.induce R) (fun x : R => c x) (U C) 0))
    have hb : (h : ℝ) * (ℓ * b) = M := by
      rw [St.b_eq]
      have := St.h_pos
      field_simp
    have := mul_le_mul_of_nonneg_left (hfi.trans hsub) St.h_pos.le
    linarith
  let e := D.branches.equivFin.symm
  obtain ⟨T', -, hTc, hTU, hTcost⟩ := exists_weighted_connector (H := G.induce R)
    (c := fun x : R => c x) (η := fun x : R => η x) D.connected hℓ hc' hcℓ' hη' hexp h
    St.two_le (q := D.branches.card) (D.card_lt St.minor_free).le (fun i => U (e i).val)
    (fun i => hU _ (e i).property) (fun i => by
      have h1 := hball _ (e i).property
      have h2 : wsum (fun x : R => η x) Set.univ ≤ M := by
        rw [wsum_subtype, hRuniv]
        exact St.wsum_le_M R
      exact h2.trans h1)
  apply connector_impossible St D hmin (Subtype.val '' T')
    (by rintro _ ⟨x, -, rfl⟩; exact x.property) (induce_connected_lift hTc)
    (by rw [← wsum_subtype, St.a_eq]; exact hTcost)
  intro C hC
  obtain ⟨x, hxT, hxU⟩ := hTU (e.symm ⟨C, hC⟩)
  have hxU' : x.val ∈ neighborsIn G R C := by
    simpa [U, Equiv.apply_symm_apply] using hxU
  obtain ⟨-, w, hwC, hwx⟩ := hxU'
  exact ⟨x.val, ⟨x, hxT, rfl⟩, w, hwC, hwx.symm⟩

end Minimal

end Configurations

/-- Proposition 7. -/
theorem half_separator (G : SimpleGraph V) {h : ℕ} (hh : 2 ≤ h)
    (hG : ¬HasCliqueMinor G h) (c η : V → ℝ) (hc : ∀ v, 0 < c v)
    (hη : ∀ v, c v ^ 2 ≤ η v) :
    ∃ S : Set V, wsum c S ≤ 99 * h * Real.sqrt (wsum η Set.univ) ∧
      ∀ P, IsPiece G Sᶜ P → 2 * wsum η P ≤ wsum η Set.univ := by
  classical
  set M := wsum η Set.univ with hMdef
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, ?_, ?_⟩
    · rw [wsum_empty]
      positivity
    · intro P hP
      obtain ⟨x, -⟩ := hP.2.1
      exact (IsEmpty.false x).elim
  have hηpos : ∀ v, 0 < η v := fun v => (pow_pos (hc v) 2).trans_le (hη v)
  have hM : 0 < M := wsum_pos hηpos Set.univ_nonempty
  set s := Real.sqrt M with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hM
  have hsq : s ^ 2 = M := Real.sq_sqrt hM.le
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (0 : ℝ) < h := by linarith
  set ℓ := s / h with hℓ_def
  have hℓ : 0 < ℓ := div_pos hs hh0
  set a := 64 * h * ℓ with ha_def
  set b := M / (h * ℓ) with hb_def
  have haeq : a = 64 * s := by
    rw [ha_def, hℓ_def]
    field_simp
  have hMℓ : M / ℓ = h * s := by
    rw [hℓ_def, ← hsq]
    field_simp
  have h3 : 3 * M / ℓ = 3 * (M / ℓ) := by ring
  have hK : (h + 1) * a + 3 * M / ℓ ≤ 99 * h * s := by
    rw [h3, hMℓ, haeq]
    nlinarith [mul_le_mul_of_nonneg_right hhR hs.le]
  by_contra hcon
  have hsep : ∀ Z : Set V, wsum c Z ≤ (h + 1) * a + 3 * M / ℓ →
      ∃ P, IsPiece G Zᶜ P ∧ M < 2 * wsum η P := by
    intro Z hZ
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    exact hcon ⟨Z, hZ.trans hK, hno⟩
  have St : HalfSetting G h c η ℓ a b M :=
    { two_le := hh, minor_free := hG, cost_pos := hc, cost_sq := hη, scale_pos := hℓ,
      a_eq := rfl, b_eq := rfl, mass_eq := rfl, no_separator := hsep }
  let X0 : Set V := {v | ℓ < c v}
  have hX0 : ℓ * wsum c X0 ≤ wsum η X0 := by
    rw [← wsum_smul]
    apply wsum_le_wsum
    intro v hv
    have : ℓ * c v ≤ c v * c v := mul_le_mul_of_nonneg_right (le_of_lt hv) (hc v).le
    nlinarith [hη v]
  have hX0K : wsum c X0 ≤ (h + 1) * a + 3 * M / ℓ := by
    have h1 := St.wsum_le_M X0
    have h2 : wsum c X0 ≤ M / ℓ := by
      rw [le_div_iff₀ hℓ]
      linarith
    have : 0 ≤ (h + 1) * a := by positivity
    have : 0 ≤ M / ℓ := by positivity
    linarith
  obtain ⟨P, hP, hPh⟩ := hsep X0 hX0K
  have hinit : Nonempty (HalfConfig G c η ℓ a b M) := ⟨{
    region := P
    discarded := X0
    branches := ∅
    connected := hP.2.2.1
    heavy := hPh
    region_cost := fun v hv => not_lt.mp (hP.1 hv)
    branch_connected := by simp
    region_branch := by simp
    branch_disjoint := by simp
    branch_adjacent := by simp
    boundary := by
      intro u hu v huv hv
      left
      by_contra hvX
      exact hv (hP.2.2.2 u hu v hvX huv)
    budget := by
      have hd : Disjoint P X0 := Set.disjoint_left.mpr (fun x hx => hP.1 hx)
      have h1 := wsum_union (f := η) hd
      have h2 := St.wsum_le_M (P ∪ X0)
      linarith
    branch_bound := by simp }⟩
  obtain ⟨D, hmin, htouch⟩ := HalfConfig.exists_minimal hinit
  exact minimal_false St D hmin htouch

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-! ### Source section: `Adaptive/Main.lean` -/



/-!
Section 4 of `notes/adaptive_transport_draft.pdf`: Theorem 1 for arbitrary
balancing masses and nonnegative deletion costs, and its unweighted case.
-/

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

/-- Every graph has a `K_0` minor. -/
private lemma hasCliqueMinor_zero {V : Type*} (G : SimpleGraph V) : HasCliqueMinor G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Every nonempty graph has a `K_1` minor. -/
private lemma hasCliqueMinor_one {V : Type*} (G : SimpleGraph V) (v : V) :
    HasCliqueMinor G 1 := by
  refine ⟨fun _ => {v}, fun _ => Set.singleton_nonempty v, fun _ => ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine connected_of_root_walks _ v rfl fun x hx => ?_
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨SimpleGraph.Walk.nil, by simp⟩

/-- The perturbation `ε` of the costs costs at most a factor `200 / 198`. -/
private lemma exists_perturbation {V : Type*} [Fintype V] (c : V → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hQ : 0 < ∑ v, c v ^ 2) :
    ∃ ε : ℝ, 0 < ε ∧
      198 * Real.sqrt (∑ v, (c v + ε) ^ 2) ≤ 200 * Real.sqrt (∑ v, c v ^ 2) := by
  set Q := ∑ v, c v ^ 2
  set s := ∑ v, c v
  set n := (Fintype.card V : ℝ)
  have hs : 0 ≤ s := Finset.sum_nonneg fun v _ => hc v
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hD : 0 < 100 * (2 * s + n + 1) := by positivity
  set ε := min 1 (Q / (100 * (2 * s + n + 1)))
  have hε : 0 < ε := lt_min one_pos (div_pos hQ hD)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεQ : ε * (100 * (2 * s + n + 1)) ≤ Q :=
    (le_div_iff₀ hD).mp (min_le_right _ _)
  have hexp : ∑ v, (c v + ε) ^ 2 = Q + 2 * ε * s + n * ε ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, Q, s, n]
    ring
  refine ⟨ε, hε, ?_⟩
  have hle : 198 ^ 2 * ∑ v, (c v + ε) ^ 2 ≤ 200 ^ 2 * Q := by
    rw [hexp]
    nlinarith [mul_le_mul_of_nonneg_left hε1 hε.le, mul_nonneg hn hε.le]
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (by norm_num)] at this

/-- Theorem 1. -/
theorem adaptive_weighted_separator (V : Type) [Fintype V] (G : SimpleGraph V) (h : ℕ)
    (hG : ¬HasCliqueMinor G h) (μ c : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) (hc : ∀ v, 0 ≤ c v) :
    ∃ S : Finset V, IsWeightedBalancedSeparator G μ S ∧
      ∑ v ∈ S, c v ≤ 200 * h * Real.sqrt (∑ v, c v ^ 2) := by
  classical
  set M := ∑ v, μ v
  set Q := ∑ v, c v ^ 2
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun v _ => hμ v
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun v _ => sq_nonneg (c v)
  have hmass : ∀ A : Set V, ∑ v, A.indicator μ v ≤ M := fun A => by
    simpa [wsum] using wsum_mono (f := μ) hμ (Set.subset_univ A)
  -- Zero total mass: delete nothing.
  rcases hM0.eq_or_lt with hM | hM
  · refine ⟨∅, fun C => ?_, by simp; positivity⟩
    have := hmass (Subtype.val '' C.supp)
    linarith
  -- Zero costs: delete everything.
  rcases hQ0.eq_or_lt with hQ | hQ
  · have hc0 : ∀ v, c v = 0 := fun v => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (c v)).mp hQ.symm v
        (Finset.mem_univ v)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    refine ⟨Finset.univ, fun C => ?_, by simp [hc0]; positivity⟩
    obtain ⟨x, _⟩ := C.nonempty_supp
    exact absurd x.property (by simp)
  -- Otherwise `V` is nonempty, so `h ≥ 2`.
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp [M] at hM
  have hh : 2 ≤ h := by
    rcases h with _ | _ | h
    · exact absurd (hasCliqueMinor_zero G) hG
    · exact absurd (hasCliqueMinor_one G v₀) hG
    · omega
  -- Perturb the costs and apply Proposition 7.
  obtain ⟨ε, hε, hεQ⟩ := exists_perturbation c hc hQ
  set cε : V → ℝ := fun v => c v + ε
  have hcε : ∀ v, 0 < cε v := fun v => add_pos_of_nonneg_of_pos (hc v) hε
  set Qε := ∑ v, cε v ^ 2
  have hQε : 0 < Qε := Finset.sum_pos (fun v _ => pow_pos (hcε v) 2) ⟨v₀, Finset.mem_univ _⟩
  set t := 3 * Qε / M
  set η : V → ℝ := fun v => cε v ^ 2 + t * μ v
  have ht : 0 ≤ t := by positivity
  have hηV : wsum η Set.univ = 4 * Qε := by
    rw [wsum_univ]
    simp only [η, Finset.sum_add_distrib, ← Finset.mul_sum]
    change Qε + t * M = _
    simp only [t]
    field_simp
    ring
  obtain ⟨S, hScost, hSbal⟩ := half_separator G hh hG cε η hcε
    (fun v => le_add_of_nonneg_right (mul_nonneg ht (hμ v)))
  set T := S.toFinset
  have hT : (T : Set V) = S := Set.coe_toFinset S
  have hbal : ∀ P, IsPiece G (T : Set V)ᶜ P → 3 * wsum μ P ≤ 2 * M := by
    rw [hT]
    intro P hP
    have h1 := hSbal P hP
    have h2 : wsum (fun v => t * μ v) P ≤ wsum η P :=
      wsum_le_wsum _ fun v _ => le_add_of_nonneg_left (sq_nonneg _)
    rw [wsum_smul, hηV] at *
    have h3 : 2 * (t * wsum μ P) ≤ 4 * Qε := by linarith
    simp only [t] at h3
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hM] at h3
    nlinarith
  refine ⟨T, fun C => hbal _ (isPiece_deletedComponent _ C), ?_⟩
  rw [← wsum_coe_finset, hT]
  calc wsum c S ≤ wsum cε S := wsum_le_wsum _ fun v _ => le_add_of_nonneg_right hε.le
    _ ≤ 99 * h * Real.sqrt (4 * Qε) := hηV ▸ hScost
    _ = h * (198 * Real.sqrt Qε) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    _ ≤ h * (200 * Real.sqrt Q) := by gcongr
    _ = 200 * h * Real.sqrt Q := by ring

/-- The unweighted case `μ = c = 1` of Theorem 1. -/
theorem adaptive_separator (V : Type) [Fintype V] (G : SimpleGraph V) (h : ℕ)
    (hG : ¬HasCliqueMinor G h) :
    ∃ S : Finset V, IsBalancedSeparator G S ∧
      (S.card : ℝ) ≤ 200 * h * Real.sqrt (Fintype.card V) := by
  classical
  obtain ⟨S, hS, hcost⟩ := adaptive_weighted_separator V G h hG (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one)
  refine ⟨S, fun C => ?_, by simpa using hcost⟩
  have h1 := hS C
  have h2 : ∑ v, (Subtype.val '' C.supp).indicator (fun _ => (1 : ℝ)) v =
      (C.supp.ncard : ℝ) := by
    have := wsum_coe_finset (f := fun _ => (1 : ℝ)) (Subtype.val '' C.supp).toFinset
    rw [Set.coe_toFinset] at this
    rw [← deletedComponent_ncard (G := G) _ C, deletedComponent,
      Set.ncard_eq_toFinset_card']
    simpa [wsum] using this
  rw [h2] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

end Formalgo.Algorithms.DirectedSpectralCuts.Math.MinorFreeSep

end AdaptiveSeparatorProof

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## 1. Graph Minors and `K_h`-Minor-Freeness -/

/-- `H` is a minor of `G` when the vertices of `H` can be represented by pairwise
disjoint connected branch sets in `G`, with adjacent branch sets joined by an edge. -/
def IsGraphMinor {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ branch : W → Set V,
    (Pairwise fun x y => Disjoint (branch x) (branch y)) ∧
    (∀ x, (G.induce (branch x)).Connected) ∧
    ∀ ⦃x y⦄, H.Adj x y → ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v

/-- A simple graph `G` is `K_h`-minor-free when `K_h` is not one of its minors. -/
def IsKhMinorFree {V : Type*} (G : SimpleGraph V) (h : ℕ) : Prop :=
  ¬ IsGraphMinor (SimpleGraph.completeGraph (Fin h)) G

/-- Equivalence between `IsKhMinorFree G h` and `¬ MinorFreeSep.HasCliqueMinor G h`. -/
theorem isKhMinorFree_iff_not_hasCliqueMinor {V : Type*} (G : SimpleGraph V) (h : ℕ) :
    IsKhMinorFree G h ↔ ¬ MinorFreeSep.HasCliqueMinor G h := by
  unfold IsKhMinorFree IsGraphMinor MinorFreeSep.HasCliqueMinor
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨branch, hdisj, hconn, hadj⟩
    refine ⟨branch, fun i => ?_, hconn, fun i j hij => hdisj hij, fun i j hij => hadj hij⟩
    haveI : Nonempty (branch i) := (hconn i).nonempty
    exact Set.nonempty_coe_sort.mp ‹Nonempty (branch i)›
  · rintro ⟨bags, _, hconn, hdisj, hadj⟩
    exact ⟨bags, fun i j hij => hdisj i j hij, hconn, fun i j hij => hadj i j hij⟩

/-- Any induced subgraph (`comap` along an embedding) of a `K_h`-minor-free graph is
`K_h`-minor-free. -/
theorem IsKhMinorFree.comap {V W : Type*} {G : SimpleGraph V} {h : ℕ}
    (hG : IsKhMinorFree G h) (ι : W ↪ V) :
    IsKhMinorFree (G.comap ι) h := by
  rw [isKhMinorFree_iff_not_hasCliqueMinor] at hG ⊢
  intro ⟨bags, hne, hconn, hdisj, hadj⟩
  apply hG
  refine ⟨fun i => ι '' bags i, fun i => (hne i).image ι, fun i => ?_,
    fun i j hij => Set.disjoint_image_of_injective ι.injective (hdisj i j hij),
    fun i j hij => ?_⟩
  · haveI : Nonempty (ι '' bags i) := Set.nonempty_coe_sort.mpr ((hne i).image ι)
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
    rcases hu with ⟨u₀, hu₀, rfl⟩
    rcases hv with ⟨v₀, hv₀, rfl⟩
    obtain ⟨w⟩ := (hconn i).preconnected ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩
    let f : ((G.comap ι).induce (bags i)) →g (G.induce (ι '' bags i)) :=
      { toFun := fun x => ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := fun hxy => hxy }
    exact ⟨w.map f⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := hadj i j hij
    exact ⟨ι u, ⟨u, hu, rfl⟩, ι v, ⟨v, hv, rfl⟩, huv⟩

/-- Any induced subgraph `G.induce s` of a `K_h`-minor-free graph is `K_h`-minor-free. -/
theorem IsKhMinorFree.induce {V : Type*} {G : SimpleGraph V} {h : ℕ}
    (hG : IsKhMinorFree G h) (s : Set V) :
    IsKhMinorFree (G.induce s) h :=
  hG.comap (Function.Embedding.subtype _)

/-- Helper: lift reachability along a contraction quotient `φ` from a subset `B` of the
quotient to its preimage `φ ⁻¹' B`. -/
private theorem contractionQuotient_preimage_connected {n m : ℕ}
    {Γ : SimpleGraph (Fin n)} {Γ' : SimpleGraph (Fin m)}
    (φ : Fin n → Fin m)
    (hsurj : Function.Surjective φ)
    (hfib : ∀ y : Fin m, (Γ.induce {v : Fin n | φ v = y}).Connected)
    (hadj : ∀ y₁ y₂ : Fin m,
      Γ'.Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ ∃ u v : Fin n, φ u = y₁ ∧ φ v = y₂ ∧ Γ.Adj u v)
    (B : Set (Fin m)) (hB : (Γ'.induce B).Connected) :
    (Γ.induce (φ ⁻¹' B)).Connected := by
  have hneB : B.Nonempty := Set.nonempty_coe_sort.mp hB.nonempty
  obtain ⟨y₀, hy₀⟩ := hneB
  obtain ⟨x₀, hx₀⟩ := hsurj y₀
  haveI : Nonempty (φ ⁻¹' B) := ⟨⟨x₀, by simp [hx₀, hy₀]⟩⟩
  have hfiber_reach : ∀ (a b : φ ⁻¹' B), φ a.1 = φ b.1 →
      (Γ.induce (φ ⁻¹' B)).Reachable a b := by
    intro a b hab
    obtain ⟨w⟩ := (hfib (φ a.1)).preconnected ⟨a.1, rfl⟩ ⟨b.1, hab.symm⟩
    let f : (Γ.induce {v : Fin n | φ v = φ a.1}) →g (Γ.induce (φ ⁻¹' B)) :=
      { toFun := fun z => ⟨z.1, by
          have hz : φ z.1 = φ a.1 := z.2
          exact show φ z.1 ∈ B by rw [hz]; exact a.2⟩
        map_rel' := fun h => h }
    exact ⟨w.map f⟩
  have hwalk_lift : ∀ {u' v' : B} (w : (Γ'.induce B).Walk u' v'),
      ∀ (a b : φ ⁻¹' B), φ a.1 = u'.1 → φ b.1 = v'.1 →
        (Γ.induce (φ ⁻¹' B)).Reachable a b := by
    intro u' v' w
    induction w with
    | nil =>
      intro a b ha hb
      exact hfiber_reach a b (ha.trans hb.symm)
    | @cons u' v' z' huv w' ih =>
      intro a b ha hb
      have hstep : Γ'.Adj u'.1 v'.1 := huv
      obtain ⟨_, p, q, hp, hq, hpq⟩ := (hadj u'.1 v'.1).mp hstep
      have hpB : p ∈ φ ⁻¹' B := by show φ p ∈ B; rw [hp]; exact u'.2
      have hqB : q ∈ φ ⁻¹' B := by show φ q ∈ B; rw [hq]; exact v'.2
      have r1 : (Γ.induce (φ ⁻¹' B)).Reachable a ⟨p, hpB⟩ :=
        hfiber_reach a ⟨p, hpB⟩ (ha.trans hp.symm)
      have r2 : (Γ.induce (φ ⁻¹' B)).Reachable ⟨p, hpB⟩ ⟨q, hqB⟩ :=
        SimpleGraph.Adj.reachable hpq
      have r3 : (Γ.induce (φ ⁻¹' B)).Reachable ⟨q, hqB⟩ b :=
        ih ⟨q, hqB⟩ b hq hb
      exact (r1.trans r2).trans r3
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨w⟩ := hB.preconnected ⟨φ a.1, a.2⟩ ⟨φ b.1, b.2⟩
  exact hwalk_lift w a b rfl rfl

/-- Any contraction quotient of a `K_h`-minor-free graph is `K_h`-minor-free. -/
theorem IsKhMinorFree.contractionQuotient {n m : ℕ} {Γ : SimpleGraph (Fin n)}
    {Γ' : SimpleGraph (Fin m)} {h : ℕ}
    (hΓ : IsKhMinorFree Γ h) (hq : IsContractionQuotient Γ Γ') :
    IsKhMinorFree Γ' h := by
  rw [isKhMinorFree_iff_not_hasCliqueMinor] at hΓ ⊢
  obtain ⟨φ, hsurj, hfib, hadj⟩ := hq
  intro ⟨bags, hne, hconn, hdisj, hbag_adj⟩
  apply hΓ
  refine ⟨fun i => φ ⁻¹' bags i, fun i => ?_, fun i => ?_,
    fun i j hij => (hdisj i j hij).preimage φ, fun i j hij => ?_⟩
  · obtain ⟨y, hy⟩ := hne i
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, by show φ x ∈ bags i; rw [hx]; exact hy⟩
  · exact contractionQuotient_preimage_connected φ hsurj hfib hadj (bags i) (hconn i)
  · obtain ⟨u', hu', v', hv', huv'⟩ := hbag_adj i j hij
    obtain ⟨_, u, v, hu, hv, huv⟩ := (hadj u' v').mp huv'
    exact ⟨u, by show φ u ∈ bags i; rw [hu]; exact hu',
      v, by show φ v ∈ bags j; rw [hv]; exact hv', huv⟩

/-! ## 2. Bridge from `MinorFreeSep.adaptive_weighted_separator` to `HasMinorClosedCostWeightedSeparator` -/

/-- Every `K_h`-minor-free graph on `Fin n` satisfies `HasCostWeightedSeparator Γ (200 * h)`. -/
theorem isKhMinorFree_hasCostWeightedSeparator {n : ℕ} {Γ : SimpleGraph (Fin n)} {h : ℕ}
    (hΓ : IsKhMinorFree Γ h) :
    HasCostWeightedSeparator Γ (200 * (h : ℝ)) := by
  classical
  intro U β γ hβ hγ
  let V_U := {v : Fin n // v ∈ U}
  let H : SimpleGraph V_U := Γ.induce {v : Fin n | v ∈ U}
  have hH : ¬ MinorFreeSep.HasCliqueMinor H h :=
    (isKhMinorFree_iff_not_hasCliqueMinor H h).mp (hΓ.induce {v : Fin n | v ∈ U})
  obtain ⟨S, hSbal, hScost⟩ :=
    MinorFreeSep.adaptive_weighted_separator V_U H h hH
      (fun v => β v.1) (fun v => γ v.1)
      (fun v => hβ v.1 v.2) (fun v => hγ v.1 v.2)
  let Z : Finset (Fin n) := S.map (Function.Embedding.subtype (· ∈ U))
  have hZU : Z ⊆ U := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨⟨u, hu⟩, _, rfl⟩
    exact hu
  have hmemZ : ∀ (x : V_U), x.1 ∈ Z ↔ x ∈ S := by
    intro x
    simp [Z]
  have hsumU : ∀ (f : Fin n → ℝ), (∑ x : V_U, f x.1) = ∑ v ∈ U, f v := fun f => by
    rw [← Finset.sum_coe_sort U f]
  have hsumZ : (∑ v ∈ Z, γ v) = ∑ x ∈ S, γ x.1 := by
    dsimp only [Z]
    rw [Finset.sum_map]
    rfl
  -- Build the graph isomorphism between `Γ.induce (U \ Z)` and `H.induce (Sᶜ)`.
  let iso : (Γ.induce {v : Fin n | v ∈ U \ Z}) ≃g (H.induce ((S : Set V_U)ᶜ)) :=
    { toFun := fun x =>
        ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, by
          intro hxS
          exact (Finset.mem_sdiff.mp x.2).2 ((hmemZ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩).mpr hxS)⟩
      invFun := fun y =>
        ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.1.2, by
          intro hyZ
          exact y.2 ((hmemZ y.1).mp hyZ)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨Z, hZU, ?_, ?_⟩
  · intro c
    let c' : (H.induce ((S : Set V_U)ᶜ)).ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map iso.toHom c
    have hbal_c' := hSbal c'
    have hcomp_sum :
        (∑ v ∈ inducedCompVerts Γ (U \ Z) c, β v) =
          ∑ x : V_U, (Subtype.val '' c'.supp).indicator (fun w : V_U => β w.1) x := by
      have hind_eq : ∀ x : V_U,
          (Subtype.val '' c'.supp).indicator (fun w : V_U => β w.1) x =
            if x.1 ∈ inducedCompVerts Γ (U \ Z) c then β x.1 else 0 := by
        intro x
        by_cases hx : x ∈ Subtype.val '' c'.supp
        · rw [Set.indicator_of_mem hx]
          rcases hx with ⟨⟨x', hxS⟩, hx'c', rfl⟩
          have hxUZ : x'.1 ∈ U \ Z :=
            Finset.mem_sdiff.mpr ⟨x'.2, fun hZ => hxS ((hmemZ x').mp hZ)⟩
          have hmk : (Γ.induce {v : Fin n | v ∈ U \ Z}).connectedComponentMk ⟨x'.1, hxUZ⟩ = c := by
            have h1 : SimpleGraph.ConnectedComponent.map iso.toHom
                ((Γ.induce {v : Fin n | v ∈ U \ Z}).connectedComponentMk ⟨x'.1, hxUZ⟩) = c' := by
              rw [SimpleGraph.ConnectedComponent.map_mk]
              exact hx'c'
            have hinj : Function.Injective (SimpleGraph.ConnectedComponent.map iso.toHom) := by
              intro a b hab
              have hinv := congrArg (SimpleGraph.ConnectedComponent.map iso.symm.toHom) hab
              simp only [SimpleGraph.ConnectedComponent.map_comp] at hinv
              simpa [SimpleGraph.ConnectedComponent.map_id] using hinv
            exact hinj h1
          have hmem : x'.1 ∈ inducedCompVerts Γ (U \ Z) c := by
            unfold inducedCompVerts
            exact Finset.mem_filter.mpr ⟨hxUZ, hxUZ, hmk⟩
          simp [hmem]
        · rw [Set.indicator_of_notMem hx]
          have hnotmem : x.1 ∉ inducedCompVerts Γ (U \ Z) c := by
            intro hmem
            unfold inducedCompVerts at hmem
            rcases Finset.mem_filter.mp hmem with ⟨hxUZ, _, hmk⟩
            apply hx
            refine ⟨iso.toHom ⟨x.1, hxUZ⟩, ?_, rfl⟩
            change (H.induce ((S : Set V_U)ᶜ)).connectedComponentMk (iso.toHom ⟨x.1, hxUZ⟩) = c'
            rw [← SimpleGraph.ConnectedComponent.map_mk iso.toHom, hmk]
          simp [hnotmem]
      calc
        ∑ v ∈ inducedCompVerts Γ (U \ Z) c, β v
            = ∑ v ∈ U, if v ∈ inducedCompVerts Γ (U \ Z) c then β v else 0 := by
              rw [← Finset.sum_filter]
              congr 1
              ext v
              simp only [Finset.mem_filter]
              exact ⟨fun hv => ⟨by
                unfold inducedCompVerts at hv
                exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1, hv⟩,
                fun h => h.2⟩
        _ = ∑ x : V_U, if x.1 ∈ inducedCompVerts Γ (U \ Z) c then β x.1 else 0 :=
              (hsumU (fun v => if v ∈ inducedCompVerts Γ (U \ Z) c then β v else 0)).symm
        _ = ∑ x : V_U, (Subtype.val '' c'.supp).indicator (fun w : V_U => β w.1) x :=
              Finset.sum_congr rfl (fun x _ => (hind_eq x).symm)
    rw [hcomp_sum, ← hsumU β]
    linarith
  · rw [hsumZ]
    have hsq : (∑ x : V_U, (γ x.1) ^ 2) = ∑ v ∈ U, (γ v) ^ 2 := hsumU (fun v => (γ v) ^ 2)
    rw [← hsq]
    exact hScost

/-- Every `K_h`-minor-free graph on `Fin n` satisfies
`HasMinorClosedCostWeightedSeparator Γ (200 * h)`. -/
theorem isKhMinorFree_hasMinorClosedCostWeightedSeparator {n : ℕ}
    {Γ : SimpleGraph (Fin n)} {h : ℕ} (hΓ : IsKhMinorFree Γ h) :
    HasMinorClosedCostWeightedSeparator Γ (200 * (h : ℝ)) := by
  intro k m ι Γ' hq
  exact isKhMinorFree_hasCostWeightedSeparator ((hΓ.comap ι).contractionQuotient hq)

/-! ## 3. Polynomial Edge Density from Hereditary Balanced Separators -/

open Classical in
/-- Twice the number of edges in the induced subgraph `Γ[U]`. -/
private noncomputable def dirEdgeCount {n : ℕ} (Γ : SimpleGraph (Fin n))
    (U : Finset (Fin n)) : ℕ :=
  ∑ v ∈ U, (U.filter (fun u => Γ.Adj v u)).card

private theorem dirEdgeCount_univ {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    dirEdgeCount Γ Finset.univ = ∑ v : Fin n, deg Γ v := by
  classical
  unfold dirEdgeCount deg
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1

private theorem dirEdgeCount_le_sq {n : ℕ} (Γ : SimpleGraph (Fin n))
    (U : Finset (Fin n)) :
    (dirEdgeCount Γ U : ℝ) ≤ (U.card : ℝ) ^ 2 := by
  classical
  have hnat : dirEdgeCount Γ U ≤ U.card * U.card := by
    unfold dirEdgeCount
    calc
      ∑ v ∈ U, (U.filter (fun u => Γ.Adj v u)).card
          ≤ ∑ _v ∈ U, U.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
      _ = U.card * U.card := by simp
  have hcast : (dirEdgeCount Γ U : ℝ) ≤ ((U.card * U.card : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa [sq] using hcast

/-- If `A` and `B` partition `U \ S` with no `Γ`-edges between `A` and `B`, then every
directed edge of `Γ[U]` lies in `Γ[S ∪ A]` or `Γ[S ∪ B]`. -/
private theorem dirEdgeCount_le_union_split {n : ℕ} (Γ : SimpleGraph (Fin n))
    {U S A B : Finset (Fin n)}
    (hU : U = S ∪ (A ∪ B))
    (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b) :
    dirEdgeCount Γ U ≤ dirEdgeCount Γ (S ∪ A) + dirEdgeCount Γ (S ∪ B) := by
  classical
  have hSA_sub : S ∪ A ⊆ U := by
    intro v hv; rw [hU]
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have hSB_sub : S ∪ B ⊆ U := by
    intro v hv; rw [hU]
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  have hsum_eq : ∀ W : Finset (Fin n),
      dirEdgeCount Γ W = ∑ v ∈ W, ∑ u ∈ W, if Γ.Adj v u then 1 else 0 := fun W => by
    unfold dirEdgeCount
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  have hpad : ∀ W : Finset (Fin n), W ⊆ U →
      dirEdgeCount Γ W =
        ∑ v ∈ U, ∑ u ∈ U, if v ∈ W ∧ u ∈ W ∧ Γ.Adj v u then 1 else 0 := fun W hWU => by
    rw [hsum_eq]
    have hinner : ∀ v ∈ U,
        (∑ u ∈ U, if v ∈ W ∧ u ∈ W ∧ Γ.Adj v u then 1 else 0) =
          if v ∈ W then ∑ u ∈ W, if Γ.Adj v u then 1 else 0 else 0 := by
      intro v _
      by_cases hv : v ∈ W
      · simp only [hv, true_and, ↓reduceIte]
        rw [← Finset.sum_subset hWU]
        · refine Finset.sum_congr rfl fun u hu => by simp [hu]
        · intro u _ huW; simp [huW]
      · simp [hv]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_subset hWU]
    · refine Finset.sum_congr rfl fun v hv => by simp [hv]
    · intro v _ hvW; simp [hvW]
  rw [hsum_eq U, hpad (S ∪ A) hSA_sub, hpad (S ∪ B) hSB_sub, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases hadj : Γ.Adj v u
  · have hv' : v ∈ S ∨ v ∈ A ∨ v ∈ B := by
      rw [hU] at hv; simpa [Finset.mem_union] using hv
    have hu' : u ∈ S ∨ u ∈ A ∨ u ∈ B := by
      rw [hU] at hu; simpa [Finset.mem_union] using hu
    have hor : (v ∈ S ∪ A ∧ u ∈ S ∪ A) ∨ (v ∈ S ∪ B ∧ u ∈ S ∪ B) := by
      rcases hv' with hvS | hvA | hvB
      · rcases hu' with huS | huA | huB
        · exact Or.inl ⟨Finset.mem_union_left _ hvS, Finset.mem_union_left _ huS⟩
        · exact Or.inl ⟨Finset.mem_union_left _ hvS, Finset.mem_union_right _ huA⟩
        · exact Or.inr ⟨Finset.mem_union_left _ hvS, Finset.mem_union_right _ huB⟩
      · rcases hu' with huS | huA | huB
        · exact Or.inl ⟨Finset.mem_union_right _ hvA, Finset.mem_union_left _ huS⟩
        · exact Or.inl ⟨Finset.mem_union_right _ hvA, Finset.mem_union_right _ huA⟩
        · exact absurd hadj (hnoAB v hvA u huB)
      · rcases hu' with huS | huA | huB
        · exact Or.inr ⟨Finset.mem_union_right _ hvB, Finset.mem_union_left _ huS⟩
        · exact absurd hadj.symm (hnoAB u huA v hvB)
        · exact Or.inr ⟨Finset.mem_union_right _ hvB, Finset.mem_union_right _ huB⟩
    rcases hor with ⟨hv1, hu1⟩ | ⟨hv2, hu2⟩
    · simp [hadj, hv1, hu1]
    · simp [hadj, hv2, hu2]
  · simp [hadj]

/-- Elementary concavity inequality: if `x, y ≥ k / 3` and `x + y ≥ k ≥ 0`, then
`√x + √y ≥ 1.39 √k`. -/
private theorem sqrt_add_sqrt_ge_of_balanced {x y k : ℝ}
    (hk : 0 ≤ k) (hx : k / 3 ≤ x) (hy : k / 3 ≤ y) (hxy : k ≤ x + y) :
    (1.39 : ℝ) * Real.sqrt k ≤ Real.sqrt x + Real.sqrt y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hprod : (2 / 9 : ℝ) * k ^ 2 ≤ x * y := by
    by_cases hx2 : x ≤ 2 / 3 * k
    · have hy' : k - x ≤ y := by linarith
      have h1 : x * (k - x) ≤ x * y := mul_le_mul_of_nonneg_left hy' hx0
      have h2 : (2 / 9 : ℝ) * k ^ 2 ≤ x * (k - x) := by nlinarith
      linarith
    · nlinarith
  have hsqrt_prod : (0.47 : ℝ) * k ≤ Real.sqrt (x * y) := by
    have hsq : ((0.47 : ℝ) * k) ^ 2 ≤ x * y := by nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hsq_sum : ((1.39 : ℝ) * Real.sqrt k) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have hsqk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
    have hmul : Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) := (Real.sqrt_mul hx0 y).symm
    nlinarith
  have hnn : 0 ≤ Real.sqrt x + Real.sqrt y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg k]

/-- Partition the connected components of `Γ[U \ S]` (each of size at most `(2/3)|U|`) into
two disjoint nonempty unions `A` and `B` of components, each of size at most `(2/3)|U|`,
whenever `|S| < |U| / 20` and `|U| > 0`. -/
private theorem exists_balanced_component_partition {n : ℕ} (Γ : SimpleGraph (Fin n))
    {U S : Finset (Fin n)} (hSU : S ⊆ U)
    (hS_small : (S.card : ℝ) < (U.card : ℝ) / 20)
    (hU_pos : 0 < U.card)
    (hcomp : ∀ c : (Γ.induce {v : Fin n | v ∈ U \ S}).ConnectedComponent,
      ((inducedCompVerts Γ (U \ S) c).card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ)) :
    ∃ A B : Finset (Fin n),
      Disjoint A B ∧ A ∪ B = U \ S ∧
      0 < A.card ∧ 0 < B.card ∧
      (A.card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ) ∧
      (B.card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ) ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b) := by
  classical
  let G' := Γ.induce {v : Fin n | v ∈ U \ S}
  let compOf : Fin n → Option G'.ConnectedComponent := fun v =>
    if hv : v ∈ U \ S then some (G'.connectedComponentMk ⟨v, hv⟩) else none
  have hmem_comp : ∀ (c : G'.ConnectedComponent) (v : Fin n),
      v ∈ inducedCompVerts Γ (U \ S) c ↔ compOf v = some c := by
    intro c v
    unfold inducedCompVerts compOf
    by_cases hv : v ∈ U \ S
    · simp only [Finset.mem_filter, hv, true_and, dif_pos, Option.some.injEq]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩
    · simp [hv]
  have hdisj_comps : ∀ c₁ c₂ : G'.ConnectedComponent, c₁ ≠ c₂ →
      Disjoint (inducedCompVerts Γ (U \ S) c₁) (inducedCompVerts Γ (U \ S) c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [hmem_comp] at hv1 hv2
    exact hne (Option.some.inj (hv1.symm.trans hv2))
  have hbiUnion_all :
      (Finset.univ : Finset G'.ConnectedComponent).biUnion (inducedCompVerts Γ (U \ S)) = U \ S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩
      unfold inducedCompVerts at hc
      exact (Finset.mem_filter.mp hc).1
    · intro hv
      refine ⟨G'.connectedComponentMk ⟨v, hv⟩, ?_⟩
      unfold inducedCompVerts
      exact Finset.mem_filter.mpr ⟨hv, hv, rfl⟩
  have hno_cross : ∀ (I : Finset G'.ConnectedComponent),
      ∀ a ∈ I.biUnion (inducedCompVerts Γ (U \ S)),
      ∀ b ∈ Iᶜ.biUnion (inducedCompVerts Γ (U \ S)), ¬ Γ.Adj a b := by
    intro I a ha b hb hadj
    rcases Finset.mem_biUnion.mp ha with ⟨c₁, hc₁I, ha₁⟩
    rcases Finset.mem_biUnion.mp hb with ⟨c₂, hc₂I, hb₂⟩
    unfold inducedCompVerts at ha₁ hb₂
    rcases Finset.mem_filter.mp ha₁ with ⟨haUZ, _, hca⟩
    rcases Finset.mem_filter.mp hb₂ with ⟨hbUZ, _, hcb⟩
    have heq : c₁ = c₂ := by
      rw [← hca, ← hcb]
      exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
    rw [heq] at hc₁I
    exact (Finset.mem_compl.mp hc₂I) hc₁I
  have hcard_union : ∀ (I : Finset G'.ConnectedComponent),
      (I.biUnion (inducedCompVerts Γ (U \ S))).card =
        ∑ c ∈ I, (inducedCompVerts Γ (U \ S) c).card := fun I =>
    Finset.card_biUnion (fun c₁ _ c₂ _ hne => hdisj_comps c₁ c₂ hne)
  have hdisj_pair : ∀ (I : Finset G'.ConnectedComponent),
      Disjoint (I.biUnion (inducedCompVerts Γ (U \ S)))
               (Iᶜ.biUnion (inducedCompVerts Γ (U \ S))) := fun I => by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv1 with ⟨c₁, hc₁I, hv₁⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨c₂, hc₂I, hv₂⟩
    rw [hmem_comp] at hv₁ hv₂
    have heq : c₁ = c₂ := Option.some.inj (hv₁.symm.trans hv₂)
    rw [heq] at hc₁I
    exact (Finset.mem_compl.mp hc₂I) hc₁I
  have hunion_pair : ∀ (I : Finset G'.ConnectedComponent),
      (I.biUnion (inducedCompVerts Γ (U \ S))) ∪
        (Iᶜ.biUnion (inducedCompVerts Γ (U \ S))) = U \ S := fun I => by
    rw [← Finset.union_biUnion, Finset.union_compl, hbiUnion_all]
  have hU_pos_r : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos
  have hcard_sdiff : ((U \ S).card : ℝ) = (U.card : ℝ) - (S.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hSU]
    have hle : S.card ≤ U.card := Finset.card_le_card hSU
    exact Nat.cast_sub hle
  -- Find a subset `I` of components with `(1/3)|U| ≤ |A| ≤ (2/3)|U|`.
  have hexists_I : ∃ I : Finset G'.ConnectedComponent,
      (1 / 3 : ℝ) * (U.card : ℝ) ≤ ((I.biUnion (inducedCompVerts Γ (U \ S))).card : ℝ) ∧
      ((I.biUnion (inducedCompVerts Γ (U \ S))).card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ) := by
    by_cases hbig : ∃ c : G'.ConnectedComponent,
        (1 / 3 : ℝ) * (U.card : ℝ) < ((inducedCompVerts Γ (U \ S) c).card : ℝ)
    · rcases hbig with ⟨c₀, hc₀⟩
      refine ⟨{c₀}, ?_, ?_⟩
      · rw [Finset.singleton_biUnion]; exact le_of_lt hc₀
      · rw [Finset.singleton_biUnion]; exact hcomp c₀
    · push Not at hbig
      -- Inductively add components from `Finset.univ` until the size reaches `(1/3)|U|`.
      have hstep : ∀ (T : Finset G'.ConnectedComponent),
          (1 / 3 : ℝ) * (U.card : ℝ) ≤ ((T.biUnion (inducedCompVerts Γ (U \ S))).card : ℝ) →
          ∃ I ⊆ T,
            (1 / 3 : ℝ) * (U.card : ℝ) ≤ ((I.biUnion (inducedCompVerts Γ (U \ S))).card : ℝ) ∧
            ((I.biUnion (inducedCompVerts Γ (U \ S))).card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro h0
          simp at h0
          linarith
        | @insert c T hcT ih =>
          intro hge
          by_cases hT : (1 / 3 : ℝ) * (U.card : ℝ) ≤
              ((T.biUnion (inducedCompVerts Γ (U \ S))).card : ℝ)
          · obtain ⟨I, hIT, hI1, hI2⟩ := ih hT
            exact ⟨I, hIT.trans (Finset.subset_insert c T), hI1, hI2⟩
          · push Not at hT
            refine ⟨insert c T, Finset.Subset.refl _, hge, ?_⟩
            rw [hcard_union, Finset.sum_insert hcT, ← hcard_union]
            push_cast
            linarith [hbig c]
      have huniv_ge : (1 / 3 : ℝ) * (U.card : ℝ) ≤
          (((Finset.univ : Finset G'.ConnectedComponent).biUnion
            (inducedCompVerts Γ (U \ S))).card : ℝ) := by
        rw [hbiUnion_all, hcard_sdiff]
        linarith
      obtain ⟨I, _, hI1, hI2⟩ := hstep Finset.univ huniv_ge
      exact ⟨I, hI1, hI2⟩
  obtain ⟨I, hA_ge, hA_le⟩ := hexists_I
  let A := I.biUnion (inducedCompVerts Γ (U \ S))
  let B := Iᶜ.biUnion (inducedCompVerts Γ (U \ S))
  have hAB_card : (A.card : ℝ) + (B.card : ℝ) = (U.card : ℝ) - (S.card : ℝ) := by
    have hnat : A.card + B.card = (U \ S).card := by
      rw [← Finset.card_union_of_disjoint (hdisj_pair I), hunion_pair I]
    have hcast : (A.card : ℝ) + (B.card : ℝ) = ((U \ S).card : ℝ) := by exact_mod_cast hnat
    linarith [hcard_sdiff]
  have hA_pos : 0 < A.card := by
    have : (0 : ℝ) < (A.card : ℝ) := by linarith
    exact_mod_cast this
  have hB_pos : 0 < B.card := by
    have : (0 : ℝ) < (B.card : ℝ) := by linarith
    exact_mod_cast this
  have hB_le : (B.card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ) := by
    have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨A, B, hdisj_pair I, hunion_pair I, hA_pos, hB_pos, hA_le, hB_le, hno_cross I⟩

/-- **General Polynomial Edge-Density Theorem from Hereditary Balanced Separators**:
if `Γ` on `Fin n` satisfies `HasCostWeightedSeparator Γ C` with `1 ≤ C`, then
`∑_v deg_Γ(v) ≤ 48000 * C² * n`. -/
theorem sum_deg_le_of_costWeightedSeparator {n : ℕ} (Γ : SimpleGraph (Fin n))
    {C : ℝ} (hC : 1 ≤ C) (hsep : HasCostWeightedSeparator Γ C) :
    ∑ v : Fin n, (deg Γ v : ℝ) ≤ 48000 * C ^ 2 * (n : ℝ) := by
  classical
  let M : ℝ := 24000 * C ^ 2
  let K : ℝ := 4 * M * C
  let N₀ : ℝ := 400 * C ^ 2
  let L : ℝ := 4 * M * C ^ 2 + N₀ ^ 2
  have hC_pos : 0 < C := by linarith
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hL_le : L ≤ 11 * M * C ^ 2 := by
    dsimp only [L, N₀, M]
    have hC4 : 0 ≤ C ^ 4 := by positivity
    nlinarith
  -- Potential bound: `dirEdgeCount Γ U ≤ M |U| - K √|U| + L` for every `U : Finset (Fin n)`.
  have hpot : ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k →
      (dirEdgeCount Γ U : ℝ) ≤ M * (k : ℝ) - K * Real.sqrt (k : ℝ) + L := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro U hUk
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      by_cases hsmall : (k : ℝ) ≤ N₀
      · have hsq_le : (k : ℝ) ^ 2 ≤ N₀ ^ 2 := by nlinarith
        have hcomp_sq : M * (k : ℝ) - K * Real.sqrt (k : ℝ) + 4 * M * C ^ 2 =
            M * (Real.sqrt (k : ℝ) - 2 * C) ^ 2 := by
          dsimp only [K]
          have hsk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nn
          nlinarith
        have hge : N₀ ^ 2 ≤ M * (k : ℝ) - K * Real.sqrt (k : ℝ) + L := by
          dsimp only [L]
          have : 0 ≤ M * (Real.sqrt (k : ℝ) - 2 * C) ^ 2 := by positivity
          linarith
        have hdir := dirEdgeCount_le_sq Γ U
        rw [hUk] at hdir
        linarith
      · push Not at hsmall
        have hk_pos_r : (0 : ℝ) < (k : ℝ) := lt_trans (by dsimp only [N₀]; positivity) hsmall
        have hk_pos : 0 < k := by exact_mod_cast hk_pos_r
        have hsqrtk_gt : 20 * C < Real.sqrt (k : ℝ) := by
          have h1 : (20 * C) ^ 2 < (k : ℝ) := by dsimp only [N₀] at hsmall; nlinarith
          have h2 := Real.sqrt_lt_sqrt (by positivity) h1
          rwa [Real.sqrt_sq (by linarith)] at h2
        -- Apply `HasCostWeightedSeparator` on `U` with unit weights and costs.
        obtain ⟨S, hSU, hSbal, hScost⟩ := hsep U (fun _ => 1) (fun _ => 1)
          (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
        have hS_card : (S.card : ℝ) ≤ C * Real.sqrt (k : ℝ) := by
          simpa [hUk] using hScost
        have hS_small : (S.card : ℝ) < (U.card : ℝ) / 20 := by
          rw [hUk]
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
            Real.mul_self_sqrt hk_nn
          nlinarith
        have hcomp_card : ∀ c : (Γ.induce {v : Fin n | v ∈ U \ S}).ConnectedComponent,
            ((inducedCompVerts Γ (U \ S) c).card : ℝ) ≤ (2 / 3 : ℝ) * (U.card : ℝ) := by
          intro c
          simpa using hSbal c
        obtain ⟨A, B, hAB_disj, hAB_union, hA_pos, hB_pos, hA_le, hB_le, hnoAB⟩ :=
          exists_balanced_component_partition Γ hSU hS_small (by omega) hcomp_card
        have hU_eq : U = S ∪ (A ∪ B) := by
          rw [hAB_union, Finset.union_sdiff_of_subset hSU]
        have hSA_disj : Disjoint S A := by
          rw [Finset.disjoint_left]
          intro v hvS hvA
          have : v ∈ U \ S := by rw [← hAB_union]; exact Finset.mem_union_left _ hvA
          exact (Finset.mem_sdiff.mp this).2 hvS
        have hSB_disj : Disjoint S B := by
          rw [Finset.disjoint_left]
          intro v hvS hvB
          have : v ∈ U \ S := by rw [← hAB_union]; exact Finset.mem_union_right _ hvB
          exact (Finset.mem_sdiff.mp this).2 hvS
        have hcard_total : S.card + A.card + B.card = k := by
          have h1 : A.card + B.card = (U \ S).card := by
            rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
          have h2 : S.card + (U \ S).card = U.card := by
            rw [Finset.card_sdiff_of_subset hSU]
            have := Finset.card_le_card hSU
            omega
          omega
        set x := (S ∪ A).card
        set y := (S ∪ B).card
        have hx_eq : x = S.card + A.card := Finset.card_union_of_disjoint hSA_disj
        have hy_eq : y = S.card + B.card := Finset.card_union_of_disjoint hSB_disj
        have hx_lt : x < k := by omega
        have hy_lt : y < k := by omega
        have hx_ge : (k : ℝ) / 3 ≤ (x : ℝ) := by
          have hnat : x + B.card = k := by omega
          have hcast : (x : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hnat
          rw [hUk] at hB_le
          linarith
        have hy_ge : (k : ℝ) / 3 ≤ (y : ℝ) := by
          have hnat : y + A.card = k := by omega
          have hcast : (y : ℝ) + (A.card : ℝ) = (k : ℝ) := by exact_mod_cast hnat
          rw [hUk] at hA_le
          linarith
        have hxy_eq : (x : ℝ) + (y : ℝ) = (k : ℝ) + (S.card : ℝ) := by
          have hnat : x + y = k + S.card := by omega
          exact_mod_cast hnat
        have hxy_ge : (k : ℝ) ≤ (x : ℝ) + (y : ℝ) := by
          have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
          linarith
        have hsqrt_sum := sqrt_add_sqrt_ge_of_balanced hk_nn hx_ge hy_ge hxy_ge
        have hdir_split : (dirEdgeCount Γ U : ℝ) ≤
            (dirEdgeCount Γ (S ∪ A) : ℝ) + (dirEdgeCount Γ (S ∪ B) : ℝ) := by
          exact_mod_cast dirEdgeCount_le_union_split Γ hU_eq hnoAB
        have ihx := ih x hx_lt (S ∪ A) rfl
        have ihy := ih y hy_lt (S ∪ B) rfl
        have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
        have hcomb :
            M * (S.card : ℝ) - K * (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ) - Real.sqrt (k : ℝ)) + L ≤
              0 := by
          have h1 : M * (S.card : ℝ) ≤ M * (C * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_card (le_of_lt hM_pos)
          have h2 : (0.39 : ℝ) * K * Real.sqrt (k : ℝ) ≤
              K * (Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ) - Real.sqrt (k : ℝ)) := by
            nlinarith
          have h3 : M * (C * Real.sqrt (k : ℝ)) - (0.39 : ℝ) * K * Real.sqrt (k : ℝ) =
              -(0.56 : ℝ) * M * C * Real.sqrt (k : ℝ) := by
            dsimp only [K]; ring
          have h4 : (0.56 : ℝ) * M * C * (20 * C) ≤ (0.56 : ℝ) * M * C * Real.sqrt (k : ℝ) := by
            have : 0 ≤ (0.56 : ℝ) * M * C := by positivity
            nlinarith
          have h5 : 11 * M * C ^ 2 ≤ (0.56 : ℝ) * M * C * (20 * C) := by
            have : 0 ≤ M * C ^ 2 := by positivity
            nlinarith
          linarith
        have hMxy : M * (x : ℝ) + M * (y : ℝ) = M * (k : ℝ) + M * (S.card : ℝ) := by
          linear_combination M * hxy_eq
        linarith
  have hsum_cast : (∑ v : Fin n, (deg Γ v : ℝ)) = (dirEdgeCount Γ Finset.univ : ℝ) := by
    rw [dirEdgeCount_univ, Nat.cast_sum]
  rw [hsum_cast]
  by_cases hn_small : (n : ℝ) ≤ N₀
  · have hdir := dirEdgeCount_le_sq Γ Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hdir
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [N₀] at hn_small
    nlinarith [sq_nonneg C]
  · push Not at hn_small
    have h1 := hpot n Finset.univ (by simp)
    have hK_nn : 0 ≤ K * Real.sqrt (n : ℝ) := by dsimp only [K]; positivity
    have hL_le_Mn : L ≤ M * (n : ℝ) := by
      have : 11 * C ^ 2 ≤ (n : ℝ) := by dsimp only [N₀] at hn_small; nlinarith [sq_nonneg C]
      have : 11 * M * C ^ 2 ≤ M * (n : ℝ) := by nlinarith
      linarith
    have h2M : 2 * M * (n : ℝ) = 48000 * C ^ 2 * (n : ℝ) := by dsimp only [M]; ring
    linarith

/-- Unconditional polynomial edge-density bound for `K_h`-minor-free graphs (`1 ≤ h`):
`∑_v deg_Γ(v) ≤ 48000 * (200 * h)² * n`. -/
theorem isKhMinorFree_sum_deg_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {h : ℕ}
    (hh : 1 ≤ h) (hΓ : IsKhMinorFree Γ h) :
    ∑ v : Fin n, (deg Γ v : ℝ) ≤ 48000 * (200 * (h : ℝ)) ^ 2 * (n : ℝ) := by
  have hC : (1 : ℝ) ≤ 200 * (h : ℝ) := by
    have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  exact sum_deg_le_of_costWeightedSeparator Γ hC (isKhMinorFree_hasCostWeightedSeparator hΓ)

/-! ## 4. Unconditional `K_h`-Minor-Free Eigenvalue, Ball-Entropy, and Separator Theorems -/

/-- Universal constant for the unconditional `K_h`-minor-free reweighted eigenvalue bound. -/
noncomputable def minorFreeUncondLamConst : ℝ :=
  3 * minorFreeEigenConst * 200 ^ 2 * (1 + Real.log 200)

theorem minorFreeUncondLamConst_nonneg : 0 ≤ minorFreeUncondLamConst := by
  unfold minorFreeUncondLamConst minorFreeEigenConst
  have : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
  positivity

/-- **Unconditional Reweighted Second-Eigenvalue Bound for `K_h`-Minor-Free Graphs**:
from `IsKhMinorFree Γ h` (`3 ≤ h`) alone, with zero external separator hypotheses,
`lambda2Star Γ μ ≤ minorFreeUncondLamConst * h² * log h * M` whenever `∀ v, μ v ≤ M`. -/
theorem isKhMinorFree_lambda2Star_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (μ : ProbMeasure n)
    {h : ℕ} (hh : 3 ≤ h) (hΓ : IsKhMinorFree Γ h)
    {M : ℝ} (hM : ∀ v : Fin n, μ v ≤ M) :
    lambda2Star Γ μ ≤ minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) * M := by
  have hh_r : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  exact lambda2Star_le_minorFree_of_costWeightedSeparator Γ μ hh_r (by norm_num : (1 : ℝ) ≤ 200)
    hM (isKhMinorFree_hasMinorClosedCostWeightedSeparator hΓ)

/-- **Unconditional Ball-Entropy Bound for `K_h`-Minor-Free Graphs**:
under the uniform measure `π(v) = 1 / n` (`n ≥ 2`), `IsKhMinorFree Γ h` (`3 ≤ h`) alone
implies `ballEntropyProfile π Γ ≤ 24 * Real.log h`. -/
theorem isKhMinorFree_ballEntropy_le {n : ℕ} {π : ProbMeasure n}
    (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) {h : ℕ} (hh : 3 ≤ h) (hΓ : IsKhMinorFree Γ h) :
    ballEntropyProfile π Γ ≤ 24 * Real.log (h : ℝ) := by
  have hh1 : 1 ≤ h := by omega
  have hh_r : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hedge := isKhMinorFree_sum_deg_le hh1 hΓ
  let d : ℝ := 24000 * (200 * (h : ℝ)) ^ 2
  have hd_nn : 0 ≤ d := by dsimp only [d]; positivity
  have hedge' : ∑ v : Fin n, (deg Γ v : ℝ) ≤ 2 * d * (n : ℝ) := by
    dsimp only [d]; linarith
  have h1 := ballEntropyProfile_uniform_le_two_add_log hn hπ Γ hd_nn hedge'
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at this; linarith
  have hlogh_ge1 : (1 : ℝ) ≤ Real.log (h : ℝ) :=
    hlog3_ge1.trans (Real.log_le_log (by norm_num) hh_r)
  have hpow : (3 : ℝ) ^ 20 ≤ (h : ℝ) ^ 20 := pow_le_pow_left₀ (by norm_num) hh_r 20
  have harg : 1 + 2 * d ≤ (h : ℝ) ^ 22 := by
    dsimp only [d]
    have hconst : (1920000001 : ℝ) ≤ (3 : ℝ) ^ 20 := by norm_num
    have hh2_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
    have hstep1 : 1 + 2 * (24000 * (200 * (h : ℝ)) ^ 2) ≤ 1920000001 * (h : ℝ) ^ 2 := by
      nlinarith
    have hstep2 : 1920000001 * (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 20 * (h : ℝ) ^ 2 := by
      have : (1920000001 : ℝ) ≤ (h : ℝ) ^ 20 := hconst.trans hpow
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hstep3 : (h : ℝ) ^ 20 * (h : ℝ) ^ 2 = (h : ℝ) ^ 22 := by ring
    linarith
  have hlog_arg : Real.log (1 + 2 * d) ≤ 22 * Real.log (h : ℝ) := by
    have hle := Real.log_le_log (by positivity) harg
    rw [Real.log_pow] at hle
    simpa using hle
  linarith

/-- **Unconditional `O(h log h √n)` Balanced Vertex Separator for `K_h`-Minor-Free Graphs**:
from `IsKhMinorFree Γ h` (`3 ≤ h`) ALONE — with zero external separator, eigenvalue, or
edge-density assumptions — every accepted output of `DirectedCutInput.accepts` yields a
constant-fraction balanced vertex cut with directed vertex expansion
`O(h log h / √n + δ)` and vertex separator size `O(h log h √n + n δ)`. -/
theorem accepts_minorFree_unconditional (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    {h : ℕ} (hh : 3 ≤ h) (hΓ : IsKhMinorFree Γ h) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
          ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
          ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  have hn2 : 2 ≤ x.1.n := by omega
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by exact_mod_cast (by omega : 0 < x.1.n)
  have hh_r : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have hlogh_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by linarith)
  have hClam_nn : 0 ≤ minorFreeUncondLamConst := minorFreeUncondLamConst_nonneg
  have hpi_half : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := by
    intro v
    rw [hπ v]
    have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast hn2
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hhered : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
      (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
      lambda2Star (Γ.comap ι) μ ≤
        minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) * (2 / (x.1.n : ℝ)) := by
    intro k ι μ hμ
    refine isKhMinorFree_lambda2Star_le (Γ.comap ι) μ hh (hΓ.comap ι) fun i => ?_
    have h1 := hμ i
    rw [hπ (ι i)] at h1
    linarith [show (2 : ℝ) * (1 / (x.1.n : ℝ)) = 2 / (x.1.n : ℝ) by ring]
  obtain ⟨hbal, hexp⟩ := DirectedCutInput.accepts_undirected_of_hereditary_lambda2Star
    x y hacc hbi hc hpi_half hk hκ (by positivity) hhered
  have hXi_le : ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
      24 * Real.log (h : ℝ) := by
    rw [shadowGraph_vertexCapacities_bidirected hbi π]
    exact isKhMinorFree_ballEntropy_le hn2 hπ Γ hh hΓ
  have hprod :
      minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        (48 * minorFreeUncondLamConst) * (((h : ℝ) * Real.log (h : ℝ)) ^ 2 / (x.1.n : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hXi_le
      (by positivity : 0 ≤ minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) *
        (2 / (x.1.n : ℝ)))
    have h2 : minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) * (2 / (x.1.n : ℝ)) *
        (24 * Real.log (h : ℝ)) =
        (48 * minorFreeUncondLamConst) * (((h : ℝ) * Real.log (h : ℝ)) ^ 2 / (x.1.n : ℝ)) := by
      ring
    linarith
  have hsqrt :
      Real.sqrt (minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        Real.sqrt (48 * minorFreeUncondLamConst) *
          ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) := by
    calc
      Real.sqrt (minorFreeUncondLamConst * (h : ℝ) ^ 2 * Real.log (h : ℝ) * (2 / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt ((48 * minorFreeUncondLamConst) *
              (((h : ℝ) * Real.log (h : ℝ)) ^ 2 / (x.1.n : ℝ))) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (48 * minorFreeUncondLamConst) *
            Real.sqrt (((h : ℝ) * Real.log (h : ℝ)) ^ 2 / (x.1.n : ℝ)) :=
            Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (48 * minorFreeUncondLamConst) *
            ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp' : directedVertexExpansion G π S ≤
      2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
        ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by linarith : 0 ≤ 2 * cutExpansionConst)
    linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp' hbal_pos
  have hcard_eq : (x.1.n : ℝ) *
      (2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
        ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * x.1.δ) =
      2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
        ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    have hsn_ne : Real.sqrt (x.1.n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hdiv : (x.1.n : ℝ) / Real.sqrt (x.1.n : ℝ) = Real.sqrt (x.1.n : ℝ) := by
      rw [div_eq_iff hsn_ne, Real.mul_self_sqrt (le_of_lt hn_pos)]
    calc
      (x.1.n : ℝ) *
          (2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
            ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * x.1.δ)
          = 2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
              ((h : ℝ) * Real.log (h : ℝ) * ((x.1.n : ℝ) / Real.sqrt (x.1.n : ℝ))) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
      _ = 2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
            ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by rw [hdiv]
  exact ⟨hbal, hexp', hcard.trans_eq hcard_eq⟩

/-- **Unconditional Word-RAM `TDirectedSpectralCut` Corollary for `K_h`-Minor-Free Graphs**:
connects straight from `IsKhMinorFree Γ h` (`3 ≤ h`) alone to a near-linear-time Word-RAM
solver producing constant-fraction balanced `O(h log h √n + n δ)` vertex separators! -/
theorem tDirectedSpectralCut_minorFree_unconditional
    (a : ℕ) (h_alg : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
                ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
                ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  h_alg.mono (fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_h} hh hΓ =>
      accepts_minorFree_unconditional x y hacc hn4 hbi hπ hc hk hκ hh hΓ⟩)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
