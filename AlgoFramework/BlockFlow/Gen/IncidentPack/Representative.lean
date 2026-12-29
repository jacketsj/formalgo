import BlockFlow.Gen.IncidentPack

/-!
# Representatives for all compact vertices

The parent is represented bijectively and the compact graph has at
most one additional vertex. If there is an exterior local index,
an exterior original vertex exists and maps to that unique index.
Thus the full vertex map has a right inverse, which may select one
exterior representative for the zero auxiliary arms.
-/

namespace BlockFlow.Gen.IncidentPack

open Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l)

-- Sketch: The parent bijection and local-size bound leave at most one
-- exterior compact position.
theorem outside_card_le_one : ((univ : Finset (Fin k)) \ p.localA).card ≤ 1 := by
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, p.parent_card]
  have h := p.vertex_local
  omega

-- Sketch: Inside coverage is a field of the packing contract. For an
-- exterior local vertex, an exterior original vertex must exist: if A
-- were univ, the global size bound would force localA to be univ too.
-- Any exterior original maps to the unique exterior local vertex.
theorem surjective : Function.Surjective p.pack := by
  intro w
  by_cases hw : w ∈ p.localA
  · obtain ⟨v, _, he⟩ := p.covers w hw
    exact ⟨v, he⟩
  · by_cases hex : ∃ v : Fin n, v ∉ A
    · obtain ⟨v, hv⟩ := hex
      have hn : p.pack v ∉ p.localA := fun h => hv ((p.inside v).mpr h)
      exact ⟨v, card_le_one.mp p.outside_card_le_one _ (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
        _ (mem_sdiff.mpr ⟨mem_univ _, hw⟩)⟩
    · have hA : A = univ := by
        ext v
        simp only [mem_univ, iff_true]
        by_contra hv
        exact hex ⟨v, hv⟩
      have hc : p.localA.card = n := p.parent_card.trans (by rw [hA]; simp)
      have hle := card_le_univ p.localA
      rw [Fintype.card_fin] at hle
      have hcard : p.localA.card = Fintype.card (Fin k) := by
        rw [Fintype.card_fin]
        have := p.vertex_le
        omega
      exact (hw ((eq_univ_of_card _ hcard).symm ▸ mem_univ w)).elim

/-- Mathematical right inverse for each compact vertex, including any dummy.
The actual packing stores local original labels and need not evaluate this
choice. -/
noncomputable def representative : Fin k → Fin n := fun w => (p.surjective w).choose

-- Sketch: The selected representative maps to its requested local index.
theorem pack_representative (w : Fin k) : p.pack (p.representative w) = w :=
  (p.surjective w).choose_spec

-- Sketch: A right inverse is injective.
theorem representative_injective : Function.Injective p.representative :=
  Function.LeftInverse.injective p.pack_representative

-- Sketch: This inverse selects the unique original parent member with
-- the given local index.
theorem representative_pack (v : Fin n) (hv : v ∈ A) :
    p.representative (p.pack v) = v :=
  (p.pack_eq_iff hv).mp (p.pack_representative _)

-- Sketch: Original and local membership bits agree at the representative.
theorem representative_inside (w : Fin k) : p.representative w ∈ A ↔ w ∈ p.localA := by
  rw [p.inside, p.pack_representative]

end BlockFlow.Gen.IncidentPack
