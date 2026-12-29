import BlockFlow.Approx.PackedGraph.AuxPack
import BlockFlow.Approx.PackedGraph.SupportQuality
import BlockFlow.Approx.PackedCuts.Spec

/-!
# Auxiliary cut family and fair reply transfer

The compact family's nonempty base rows are exactly the supported
images of the original restricted cuts. Singleton images are either
retained singleton rows or empty. Hence original auxiliary quality
transfers to the compact graph without a separation search or dynamic
approximator. Fair replies lift back with the same cut restriction.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx BlockFlow.Gen.CutCoords Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l) (c : Fin m → ℝ)

-- Sketch: Each original restricted cut contains only supported original
-- vertices. Its auxiliary vertex image is the packed family lift.
theorem auxPack_localSet (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (C : Finset (Fin n)) :
    (p.auxPack c P γ sw tw).localSet (auxLiftCut A C) = PackedCuts.lift A p.pack C := by
  have hsub : auxLiftCut A C ⊆ auxParent A := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    exact (auxParent_cast A v).mpr (mem_inter.mp hv).2
  change ((auxLiftCut A C ∩ auxParent A).image p.auxVertex) = _
  rw [inter_eq_left.mpr hsub]
  ext w
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hu
    change p.auxVertex (Fin.castAdd 3 v) ∈ ((C ∩ A).image p.pack).map (Fin.castAddEmb 3)
    rw [p.auxVertex_cast]
    exact mem_map.mpr ⟨p.pack v, mem_image.mpr ⟨v, hv, rfl⟩, rfl⟩
  · intro h
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨Fin.castAdd 3 v, mem_map.mpr ⟨v, hv, rfl⟩, p.auxVertex_cast v⟩

-- Sketch: A restricted base row maps to the corresponding packed row.
-- A singleton maps to a singleton on support, and otherwise to the
-- empty set. This supplies the row hypothesis for generic quality transfer.
theorem auxRows_transfer (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (cuts : List (Finset (Fin n))) (L : ℕ) (out : List (Finset (Fin (k + 3))))
    (h : PackedCuts.Valid cuts A p.pack p.localA L out) :
    ∀ D ∈ auxCutList cuts A,
      (p.auxPack c P γ sw tw).localSet D ∈ out ∨ (p.auxPack c P γ sw tw).localSet D = ∅ := by
  intro D hD
  rcases List.mem_append.mp hD with hb | hs
  · obtain ⟨_, C, hC, rfl⟩ := (auxBaseCutList_mem cuts A D).mp hb
    rw [p.auxPack_localSet c P γ sw tw C]
    by_cases hne : (PackedCuts.lift A p.pack C).Nonempty
    · exact Or.inl ((h.mem _).mpr ⟨hne, Or.inl ⟨C, hC, rfl⟩⟩)
    · exact Or.inr (not_nonempty_iff_eq_empty.mp hne)
  · obtain ⟨v, rfl⟩ := auxSingletons_singleton A D (mem_toList.mp hs)
    change (({v} ∩ auxParent A).image p.auxVertex) ∈ out ∨
      (({v} ∩ auxParent A).image p.auxVertex) = ∅
    by_cases hv : v ∈ auxParent A
    · simp [hv, h.cover]
    · simp [hv]

-- Sketch: Transfer the original sparse quality bound under zero-edge
-- packing. The prepared compact rows provide the coverage, overlap and
-- nonemptiness required for the new sparse guarantee.
theorem packedAux_sparseGuarantee (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (cuts : List (Finset (Fin n))) (L : ℕ) (q : ℝ)
    (out : List (Finset (Fin (k + 3))))
    (h : PackedCuts.Valid cuts A p.pack p.localA L out)
    (hquality : SparseGuarantee (auxGraph G) (auxCap G c P A γ sw tw) (auxCutList cuts A) q (L + 1)) :
    SparseGuarantee (auxGraph p.graph) (p.packedAuxCap c P γ sw tw) out q (L + 1) :=
  (p.auxPack c P γ sw tw).sparseGuarantee hquality out (L + 1)
    (p.auxRows_transfer c P γ sw tw cuts L out h) h.cover h.overlap h.nonempty

-- Sketch: Both original terminals are supported and map to the
-- corresponding compact terminal. Apply the generic fair-pair lift.
theorem lift_auxFair (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    {α : ℝ} {S : Finset (Fin (k + 3))} {f : Fin (l + (k + (k + k))) → ℝ}
    (h : FairPair (auxGraph p.graph) (p.packedAuxCap c P γ sw tw)
      (Fin.natAdd k 1) (Fin.natAdd k 2) α S f) :
    FairPair (auxGraph G) (auxCap G c P A γ sw tw)
      (Fin.natAdd n 1) (Fin.natAdd n 2) α
      ((p.auxPack c P γ sw tw).preimage S) ((p.auxPack c P γ sw tw).liftFlow f) := by
  apply (p.auxPack c P γ sw tw).lift_fair (s := Fin.natAdd n 1) (t := Fin.natAdd n 2)
    (auxParent_term A 1) (auxParent_term A 2)
  change FairPair _ _ (p.auxVertex (Fin.natAdd n 1)) (p.auxVertex (Fin.natAdd n 2)) α S f
  rw [p.auxVertex_term, p.auxVertex_term]
  exact h

-- Sketch: The original trimB restricts the lifted cut to A. Its membership
-- bit on each parent vertex is the corresponding packed trimB bit.
theorem lift_auxTrim (P : Fin n → ℕ) (γ : ℝ) (sw tw : Fin n → ℝ)
    (S : Finset (Fin (k + 3))) :
    trimB A ((p.auxPack c P γ sw tw).preimage S) = p.liftSet (trimB p.localA S) := by
  ext v
  simp only [trimB, SupportPack.preimage, liftSet, mem_filter, mem_univ, true_and]
  change v ∈ A ∧ p.auxVertex (Fin.castAdd 3 v) ∈ S ↔
    v ∈ A ∧ p.pack v ∈ p.localA ∧ Fin.castAdd 3 (p.pack v) ∈ S
  rw [p.auxVertex_cast, ← p.inside]
  tauto

end BlockFlow.Gen.IncidentPack
