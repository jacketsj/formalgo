import BlockFlow.Approx.HierMain
import BlockFlow.Gen.CutOverlap

/-!
# L10: the sparse cut guarantee from a hierarchy

LRW §4, Theorem 4.1. Per vertex there is at most one common-refinement
cluster at each level. The provider may enumerate the distinct clusters
in any order. A cluster that recurs at several levels is charged only once.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.CutCoords Finset

variable {n m L : ℕ} {P : ℕ → Fin n → ℕ} {𝒞 : List (Finset (Fin n))}

-- Sketch: Membership in a common refinement means agreement at all
-- remaining levels, so both representatives define the same set.
theorem refCluster_eq_of_mem {i : ℕ} {v u : Fin n} (hv : v ∈ refCluster P L i u) :
    refCluster P L i u = refCluster P L i v := by
  have he := (mem_filter.mp hv).2
  ext w
  simp only [refCluster, mem_filter, mem_univ, true_and]
  exact ⟨fun h j hj hl => (h j hj hl).trans (he j hj hl).symm,
    fun h j hj hl => (h j hj hl).trans (he j hj hl)⟩

-- Sketch: For fixed v enumerate the possible clusters by their level.
theorem cutFamily_overlap (hnd : 𝒞.Nodup) (hs : ∀ C ∈ 𝒞, C ∈ cutFamily P L) :
    Overlap 𝒞 L := by
  apply overlap_of_cover hnd (fun v => (range L).image fun i => refCluster P L i v)
  · intro v
    exact card_image_le.trans (le_of_eq (card_range L))
  · intro v C hC hv
    obtain ⟨⟨i, u⟩, hi, rfl⟩ := mem_image.mp (hs C hC)
    exact mem_image.mpr ⟨i, (mem_product.mp hi).1, (refCluster_eq_of_mem hv).symm⟩

-- Sketch: Invoke the LRW quality theorem on the same family. Level zero
-- supplies all singletons, and each cluster contains its representative.
theorem hierarchy_sparseGuarantee {G : Digraph n m} {c : Fin m → ℝ} {α β : ℝ}
    (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (htop : ∀ u v, P (L - 1) u = P (L - 1) v)
    (hnd : 𝒞.Nodup) (henum : ∀ C, C ∈ 𝒞 ↔ C ∈ cutFamily P L) :
    SparseGuarantee G c 𝒞 (16 * L ^ 2 * α * β) L where
  quality := toGuarantee G c hc fun b hb hcut =>
    quality G c hc h htop b hb (fun C hC => hcut C ((henum C).mpr hC))
  overlap := cutFamily_overlap hnd fun C => (henum C).mp
  cover := by
    intro v
    apply (henum _).mpr
    refine mem_image.mpr ⟨(0, v), mem_product.mpr
      ⟨mem_range.mpr h.pos_L, mem_univ _⟩, ?_⟩
    ext u
    change u ∈ refCluster P L 0 v ↔ _
    simp only [refCluster, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hu => h.singletons (hu 0 le_rfl h.pos_L), by rintro rfl; simp⟩
  nonempty := by
    intro C hC
    obtain ⟨⟨i, u⟩, _, rfl⟩ := mem_image.mp ((henum C).mp hC)
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, fun _ _ _ => rfl⟩⟩

end BlockFlow.Approx
