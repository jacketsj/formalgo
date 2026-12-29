import BlockFlow.Approx.Level.BoundsLevels
import BlockFlow.Approx.HierOverlap
import BlockFlow.Gen.CutOverlapAppend

/-!
# Enumerating the finished hierarchy's sparse cut family

LRW §4, Theorem 4.1. Represent the cut family by one list of the distinct
refinement cells per level. Repeated cells from different levels need not
be deduplicated: every vertex occurs once at any level and hence at most L
times in the concatenated list. This contract supports grouping by labels
at each level, regardless of list order or the grouping implementation.
If the top has no crossing edges, `pseudo_quality` has zero residual, so
this is an actual sparse congestion guarantee even on disconnected graphs.
-/

namespace BlockFlow.Approx.Level

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- One list of distinct refinement cells per level, in any order. -/
structure CutLayers (P : ℕ → Fin n → ℕ) (L : ℕ) where
  cells : Fin L → List (Finset (Fin n))
  nodup : ∀ i, (cells i).Nodup
  correct : ∀ i C, C ∈ cells i ↔ ∃ v : Fin n, C = refCluster P L i v

namespace CutLayers

variable {P : ℕ → Fin n → ℕ} {L : ℕ} (layers : CutLayers P L)

/-- Concatenate the layers without deduplicating between them. -/
def cuts : List (Finset (Fin n)) := (List.ofFn layers.cells).flatten

-- Sketch: The nested list has one entry per level. Membership in the
-- concatenation is membership in one level list, equivalently some level's
-- refinement cell with a vertex representative.
theorem mem_cuts (C : Finset (Fin n)) : C ∈ layers.cuts ↔ C ∈ cutFamily P L := by
  unfold cuts
  constructor
  · intro h
    obtain ⟨xs, hxs, hC⟩ := List.mem_flatten.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxs
    obtain ⟨v, hv⟩ := (layers.correct i C).mp hC
    exact Finset.mem_image.mpr ⟨(i.val, v), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr i.isLt, Finset.mem_univ _⟩, hv.symm⟩
  · intro h
    obtain ⟨⟨i, v⟩, hi, rfl⟩ := Finset.mem_image.mp h
    let k : Fin L := ⟨i, Finset.mem_range.mp (Finset.mem_product.mp hi).1⟩
    exact List.mem_flatten.mpr ⟨layers.cells k, List.mem_ofFn.mpr ⟨k, rfl⟩,
      (layers.correct k _).mpr ⟨v, rfl⟩⟩

-- Sketch: Within one level a vertex belongs only to the cell of its own refinement
-- class. The per-level list is duplicate-free, so its overlap is at most one.
theorem level_overlap (i : Fin L) : Overlap (layers.cells i) 1 := by
  apply overlap_of_cover (layers.nodup i) (fun v => {refCluster P L i v})
  · intro v; simp
  · intro v C hC hv
    obtain ⟨u, rfl⟩ := (layers.correct i C).mp hC
    exact Finset.mem_singleton.mpr (refCluster_eq_of_mem hv)

-- Sketch: Append all L lists, each of overlap one. Repeated cells between different
-- levels are counted by `overlap_flatten` and still cost at most L occurrences.
theorem overlap : Overlap layers.cuts L := by
  unfold cuts
  have h := overlap_flatten (layers := List.ofFn layers.cells) (fun xs hxs => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hxs
    exact layers.level_overlap i)
  simpa using h

-- Sketch: Every cell contains its own representative vertex.
theorem nonempty (C : Finset (Fin n)) (hC : C ∈ layers.cuts) : C.Nonempty := by
  obtain ⟨⟨i, v⟩, _, rfl⟩ := Finset.mem_image.mp ((layers.mem_cuts C).mp hC)
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => rfl⟩⟩

-- Sketch: Level zero refines the singleton partition, so each singleton is a family cut.
theorem cover (hL : 0 < L) (hP : Function.Injective (P 0)) (v : Fin n) : {v} ∈ layers.cuts := by
  let i : Fin L := ⟨0, hL⟩
  have heq : refCluster P L 0 v = {v} := by
    ext u
    simp only [refCluster, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hu => hP (hu 0 le_rfl hL), by rintro rfl; simp⟩
  apply List.mem_flatten.mpr
  refine ⟨layers.cells i, List.mem_ofFn.mpr ⟨i, rfl⟩, (layers.correct i _).mpr ?_⟩
  exact ⟨v, heq.symm⟩

-- Sketch: Every cut occurrence charges at least one vertex, and each vertex is
-- charged at most L times. Total size and number of occurrences are both ≤nL.
theorem size : layers.cuts.length ≤ L * n ∧
    (∑ k : Fin layers.cuts.length, (layers.cuts.get k).card) ≤ L * n :=
  ⟨layers.overlap.length_le layers.nonempty, layers.overlap.total⟩

-- Sketch: The same overlap charge applies when each vertex costs w(v), e.g. its
-- incident-edge count, so scans of all cut memberships need only L copies of
-- the vertex-weighted scan budget.
theorem weighted_size (w : Fin n → ℕ) :
    (∑ k : Fin layers.cuts.length, ∑ v ∈ layers.cuts.get k, w v) ≤ L * ∑ v, w v :=
  layers.overlap.weighted w

-- Sketch: Apply the zero-top-degree quality theorem to the same family, using the
-- enumeration equivalence. Coverage, overlap and nonempty follow independently.
theorem sparseGuarantee {α β : ℝ} (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (htop : ∀ e, ¬ CrossP G (P (L - 1)) e) :
    SparseGuarantee G c layers.cuts (16 * L ^ 2 * α * β) L where
  quality := toGuarantee G c hc (fun b hb hcut => quality_top_no_cross hc h htop b hb
    (fun C hC => hcut C ((layers.mem_cuts C).mpr hC)))
  cover := layers.cover h.pos_L h.singletons
  overlap := layers.overlap
  nonempty := layers.nonempty

end CutLayers

/-- Canonical mathematical enumeration, useful as a reference for the grouping
contract. An implementation can enumerate cells by dense labels in any order. -/
noncomputable def canonicalCutLayers (P : ℕ → Fin n → ℕ) (L : ℕ) : CutLayers P L where
  cells i := ((Finset.univ : Finset (Fin n)).image (refCluster P L i)).toList
  nodup i := Finset.nodup_toList _
  correct i C := by simp [eq_comm]

-- Sketch: The same proof gives a sparse guarantee for any global distinct enumeration
-- of the family; this is the disconnected-graph extension of `hierarchy_sparseGuarantee`.
theorem hierarchy_sparseGuarantee_no_cross {P : ℕ → Fin n → ℕ} {L : ℕ}
    {α β : ℝ} {𝒞 : List (Finset (Fin n))} (hc : ∀ e, 0 < c e)
    (h : Hyp G c P L α β) (htop : ∀ e, ¬ CrossP G (P (L - 1)) e)
    (hnd : 𝒞.Nodup) (henum : ∀ C, C ∈ 𝒞 ↔ C ∈ cutFamily P L) :
    SparseGuarantee G c 𝒞 (16 * L ^ 2 * α * β) L where
  quality := toGuarantee G c hc (fun b hb hcut => quality_top_no_cross hc h htop b hb
    (fun C hC => hcut C ((henum C).mpr hC)))
  overlap := cutFamily_overlap hnd (fun C => (henum C).mp)
  cover := by
    intro v
    let layers := canonicalCutLayers P L
    exact (henum _).mpr ((layers.mem_cuts _).mp (layers.cover h.pos_L h.singletons v))
  nonempty := by
    intro C hC
    let layers := canonicalCutLayers P L
    exact layers.nonempty C ((layers.mem_cuts C).mpr ((henum C).mp hC))

end BlockFlow.Approx.Level
