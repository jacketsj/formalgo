import BlockFlow.Core.Graph

/-!
# Graph packing under zero-capacity omission

A graph may retain zero-capacity records or omit them. Nonzero-capacity
edges must have both endpoints in a supported vertex set, and all must
appear in the compact edge embedding. The vertex map is bijective on
supported vertices but may identify unsupported ones. This suffices for
cut-demand and cut-capacity transport even when the full graph has
isolated zero-capacity vertices.
-/

namespace BlockFlow.Gen

open Finset

variable {n m k l : ℕ}

/-- Packing contract allowing zero edges and unsupported vertices to be
omitted or coalesced. -/
structure SupportPack (G : Digraph n m) (c : Fin m → ℝ)
    (H : Digraph k l) (d : Fin l → ℝ) where
  A : Finset (Fin n)
  localA : Finset (Fin k)
  pack : Fin n → Fin k
  inside : ∀ v, v ∈ A ↔ pack v ∈ localA
  injective_inside : Set.InjOn pack ↑A
  covers : ∀ w ∈ localA, ∃ v ∈ A, pack v = w
  edge : Fin l ↪ Fin m
  tail_eq : ∀ i, H.tail i = pack (G.tail (edge i))
  head_eq : ∀ i, H.head i = pack (G.head (edge i))
  cap_eq : ∀ i, d i = c (edge i)
  edge_zero : ∀ e, (¬ ∃ i, edge i = e) → c e = 0
  support : ∀ e, c e ≠ 0 → G.tail e ∈ A ∧ G.head e ∈ A

namespace SupportPack

variable {G : Digraph n m} {H : Digraph k l} {c : Fin m → ℝ} {d : Fin l → ℝ}
variable (p : SupportPack G c H d)

/-- Full original preimage of a local cut. -/
def preimage (S : Finset (Fin k)) : Finset (Fin n) :=
  univ.filter fun v => p.pack v ∈ S

/-- Local image of the original cut's supported vertices. -/
def localSet (S : Finset (Fin n)) : Finset (Fin k) := (S ∩ p.A).image p.pack

-- Sketch: The support image lies in the local supported vertex set.
theorem localSet_subset (S : Finset (Fin n)) : p.localSet S ⊆ p.localA := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  exact (p.inside v).mp (mem_inter.mp hv).2

-- Sketch: On supported original vertices, the cut-image preimage is
-- exactly membership of the original cut by injectivity.
theorem localSet_mem (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ p.A) :
    p.pack v ∈ p.localSet S ↔ v ∈ S := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := mem_image.mp h
    obtain ⟨huS, huA⟩ := mem_inter.mp hu
    exact p.injective_inside huA hv he ▸ huS
  · intro h
    exact mem_image.mpr ⟨v, mem_inter.mpr ⟨h, hv⟩, rfl⟩

-- Sketch: For supported endpoints, equal local indices force equal originals.
theorem pack_eq_iff {v w : Fin n} (hv : v ∈ p.A) : p.pack w = p.pack v ↔ w = v := by
  constructor
  · intro he
    have hw : w ∈ p.A := (p.inside w).mpr (he.symm ▸ (p.inside v).mp hv)
    exact p.injective_inside hw hv he
  · rintro rfl
    rfl

-- Sketch: Local nonzero capacities correspond to original nonzero capacities,
-- whose endpoints belong to the original support.
theorem local_support (i : Fin l) (hi : d i ≠ 0) : H.tail i ∈ p.localA ∧ H.head i ∈ p.localA := by
  have h := p.support (p.edge i) (fun he => hi ((p.cap_eq i).trans he))
  rw [p.tail_eq, p.head_eq, ← p.inside, ← p.inside]
  exact h

/-- Retained original edge set. -/
def retained : Finset (Fin m) := univ.map p.edge

-- Sketch: Membership in the retained image is exactly a retained index.
theorem mem_retained (e : Fin m) : e ∈ p.retained ↔ ∃ i, p.edge i = e := by
  simp [retained]

-- Sketch: Injectively reindex a sum over retained edges.
theorem sum_edges {R : Type*} [AddCommMonoid R] (f : Fin m → R) :
    ∑ i, f (p.edge i) = ∑ e ∈ p.retained, f e := by
  rw [retained, sum_map]

/-- Lift a local vertex vector, zero outside the original supported set. -/
def expand (b : Fin k → ℝ) (v : Fin n) : ℝ :=
  if v ∈ p.A then b (p.pack v) else 0

-- Sketch: Reindex the supported preimage of a local cut onto the cut
-- intersected with local support. The omitted local entries contribute
-- zero by the demand support condition.
theorem sum_preimage (b : Fin k → ℝ) (hb : ∀ w, w ∉ p.localA → b w = 0)
    (S : Finset (Fin k)) : ∑ v ∈ p.preimage S, p.expand b v = ∑ w ∈ S, b w := by
  let T := p.preimage S ∩ p.A
  have hT : T.image p.pack = S ∩ p.localA := by
    ext w
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨hs, ha⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(mem_filter.mp hs).2, (p.inside v).mp ha⟩
    · intro hw
      obtain ⟨hs, ha⟩ := mem_inter.mp hw
      obtain ⟨v, hv, rfl⟩ := p.covers w ha
      exact mem_image.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs⟩, hv⟩, rfl⟩
  calc
    _ = ∑ v ∈ T, p.expand b v := by
      symm
      apply sum_subset inter_subset_left
      intro v hv hn
      have ha : v ∉ p.A := fun h => hn (mem_inter.mpr ⟨hv, h⟩)
      simp [expand, ha]
    _ = ∑ v ∈ T, b (p.pack v) := by
      apply sum_congr rfl
      intro v hv
      simp [expand, (mem_inter.mp hv).2]
    _ = ∑ w ∈ T.image p.pack, b w := by
      symm
      apply sum_image
      intro x hx y hy he
      exact p.injective_inside (mem_inter.mp hx).2 (mem_inter.mp hy).2 he
    _ = _ := by
      rw [hT]
      apply sum_subset inter_subset_left
      intro w hw hn
      exact hb w (fun h => hn (mem_inter.mpr ⟨hw, h⟩))

-- Sketch: For supported original vertices the preimage of a cut's local
-- image has exactly its original membership. All other lifted demands
-- vanish, so the cut sums agree.
theorem sum_localSet (b : Fin k → ℝ) (hb : ∀ w, w ∉ p.localA → b w = 0)
    (S : Finset (Fin n)) : ∑ v ∈ S, p.expand b v = ∑ w ∈ p.localSet S, b w := by
  rw [← p.sum_preimage b hb]
  calc
    _ = ∑ v, if v ∈ S then p.expand b v else 0 := by
      rw [← sum_filter]
      simp
    _ = ∑ v, if p.pack v ∈ p.localSet S then p.expand b v else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ p.A
      · simp [p.localSet_mem S hv]
      · simp [expand, hv]
    _ = _ := by rw [← sum_filter]; rfl

end SupportPack
end BlockFlow.Gen
