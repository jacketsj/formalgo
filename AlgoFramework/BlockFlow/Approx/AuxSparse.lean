import BlockFlow.Approx.AuxGraph
import BlockFlow.Approx.AuxList
import BlockFlow.Approx.Trimming

/-!
# The sparse auxiliary approximator

LRW Lemma 5.5, with an explicit enumerated family of the cuts of the
auxiliary graph. The original graph is allowed to be disconnected.
The auxiliary capacities can vanish and the guarantee is witnessed
by actual routings, including on zero-capacity edges.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

-- Sketch: Level zero labels are injective, so the corresponding refinement
-- cell is the singleton, even when several levels refine the same partition.
theorem Hyp.singleton_mem_family {G : Digraph n m} {c : Fin m → ℝ}
    {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (h : Hyp G c P L α β) (v : Fin n) :
    {v} ∈ cutFamily P L := by
  refine Finset.mem_image.mpr ⟨(0, v), ?_, ?_⟩
  · simp [h.pos_L]
  · ext u
    simp only [refCluster, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hu => h.singletons (hu 0 (Nat.le_refl 0) h.pos_L), fun hu => by subst u; simp⟩

-- Sketch: The restricted list misses only empty cuts. Extend the row bounds to
-- the full auxiliary family by the zero cut sum on ∅ and apply LRW Lemma 5.5.
theorem aux_list_routable (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (h : Hyp G c P L α β)
    (cuts : List (Finset (Fin n))) (henum : ∀ C, C ∈ cuts ↔ C ∈ cutFamily P L)
    (A : Finset (Fin n)) {γ β' : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ' : 1 ≤ β')
    (sw tw : Fin n → ℝ) (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    (hstar : ∀ C ∈ cutFamily P L,
      cutDemand sw (C ∩ A) + cutDemand tw (C ∩ A) + γ * G.boundary c (C ∩ A) ≤
        β' * G.boundary c C)
    (b : Fin (n + 3) → ℝ) (hb : ZeroSum b)
    (hcut : ∀ D ∈ auxCutList cuts A,
      |cutDemand b D| ≤ (auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw) D) :
    Routable (auxGraph G) (auxCap G c (P (L - 1)) A γ sw tw) b
      (1 + (1 + 2 * β' + 2 * γ) * (16 * L ^ 2 * α * β + 1) / γ) := by
  apply aux_quality G c hc h A hγ0 hγ1 hβ' sw tw hsw htw hstar b hb
  intro D hD
  by_cases hne : D.Nonempty
  · exact hcut D ((auxCutList_mem cuts henum A D).mpr ⟨hD, hne⟩)
  · have he : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst D
    simp [cutDemand, Digraph.boundary, Digraph.Crosses]

-- Sketch: The routing witness bounds every cut. Singleton coverage follows from
-- injective level-zero labels, and the list lemmas give overlap L+1 and nonemptiness.
theorem aux_sparseGuarantee (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (h : Hyp G c P L α β)
    (cuts : List (Finset (Fin n))) (henum : ∀ C, C ∈ cuts ↔ C ∈ cutFamily P L)
    (hoverlap : Overlap cuts L)
    (A : Finset (Fin n)) {γ β' : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ' : 1 ≤ β')
    (sw tw : Fin n → ℝ) (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    (hstar : ∀ C ∈ cutFamily P L,
      cutDemand sw (C ∩ A) + cutDemand tw (C ∩ A) + γ * G.boundary c (C ∩ A) ≤
        β' * G.boundary c C) :
    SparseGuarantee (auxGraph G) (auxCap G c (P (L - 1)) A γ sw tw) (auxCutList cuts A)
      (1 + (1 + 2 * β' + 2 * γ) * (16 * L ^ 2 * α * β + 1) / γ) (L + 1) where
  quality b hb hcut S := cutDemand_le_of_routable _ _
    (aux_list_routable G c hc h cuts henum A hγ0 hγ1 hβ' sw tw hsw htw hstar b hb hcut) S
  cover := auxCutList_cover cuts (fun v => (henum _).mpr (h.singleton_mem_family v)) A
  overlap := auxCutList_overlap hoverlap A
  nonempty := auxCutList_nonempty cuts A

end BlockFlow.Approx
