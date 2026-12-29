import BlockFlow.MaxFlow.Problem

/-!
# L7: remove isolated nonterminal vertices

Only the two terminals and vertices occurring in an edge record
are needed in the solver. The reference numbering uses sorted
labels. The transfer proof works with any bijective numbering
of those vertices and preserves all edge positions.
-/

namespace BlockFlow.MaxFlow.Input

open Finset

variable (P : Input)

/-- Endpoints of the graph and both terminals. -/
def activeVertices : Finset (Fin P.n) :=
  insert P.s (insert P.t (univ.image P.G.tail ∪ univ.image P.G.head))

-- Sketch: There are at most two labels per edge and two terminals.
theorem activeVertices_size : P.activeVertices.card ≤ 2 * P.m + 2 := by
  have hl : (univ.image P.G.tail).card ≤ P.m := by
    simpa using card_image_le (f := P.G.tail)
      (s := (univ : Finset (Fin P.m)))
  have hr : (univ.image P.G.head).card ≤ P.m := by
    simpa using card_image_le (f := P.G.head)
      (s := (univ : Finset (Fin P.m)))
  unfold activeVertices
  calc
    _ ≤ _ := card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) 1) 1
    _ ≤ _ := by omega

theorem source_active : P.s ∈ P.activeVertices := mem_insert_self ..
theorem sink_active : P.t ∈ P.activeVertices := mem_insert_of_mem (mem_insert_self ..)

theorem tail_active (e : Fin P.m) : P.G.tail e ∈ P.activeVertices :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ e))))

theorem head_active (e : Fin P.m) : P.G.head e ∈ P.activeVertices :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ e))))

/-- A numbering is needed only on the terminal and endpoint set. -/
abbrev Numbering := P.activeVertices ≃ Fin P.activeVertices.card

/-- Canonical choice for the mathematical law. -/
noncomputable def numbering : P.Numbering := (P.activeVertices.orderIsoOfFin rfl).toEquiv.symm

variable (e : P.Numbering)

/-- Retain all edge records and replace their endpoints by dense indices. -/
def packed : Input where
  n := P.activeVertices.card
  m := P.m
  G := ⟨fun i => e ⟨P.G.tail i, P.tail_active i⟩, fun i => e ⟨P.G.head i, P.head_active i⟩⟩
  cap := P.cap
  s := e ⟨P.s, P.source_active⟩
  t := e ⟨P.t, P.sink_active⟩
  s_ne_t h := P.s_ne_t (congrArg Subtype.val (e.injective h))

-- Sketch: Injectivity of the numbering preserves both endpoint tests.
theorem packed_inflow (f : Fin P.m → ℤ) (v : P.activeVertices) :
    (P.packed e).G.inflow f (e v) = P.G.inflow f v := by
  apply sum_congr rfl
  intro i _
  simp only [packed, Equiv.apply_eq_iff_eq, Subtype.ext_iff]

-- Sketch: No incidence terms contribute at an omitted vertex.
theorem inactive_inflow (f : Fin P.m → ℤ) {v : Fin P.n} (hv : v ∉ P.activeVertices) :
    P.G.inflow f v = 0 := by
  apply sum_eq_zero
  intro i _
  have hh : P.G.head i ≠ v := fun h => hv (h ▸ P.head_active i)
  have ht : P.G.tail i ≠ v := fun h => hv (h ▸ P.tail_active i)
  simp [hh, ht]

-- Sketch: Pull back each active conservation equation through the
-- numbering. Inactive vertices have zero inflow automatically.
theorem packed_feasible (f : Fin P.m → ℕ) : (P.packed e).IsFlow f ↔ P.IsFlow f := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨hf, ?_⟩
    intro v hs ht
    by_cases hv : v ∈ P.activeVertices
    · let w : P.activeVertices := ⟨v, hv⟩
      rw [← P.packed_inflow e _ w]
      exact hc _ (fun h => hs (congrArg Subtype.val (e.injective h)))
        (fun h => ht (congrArg Subtype.val (e.injective h)))
    · exact P.inactive_inflow _ hv
  · rintro ⟨hf, hc⟩
    refine ⟨hf, ?_⟩
    intro j hs ht
    obtain ⟨v, rfl⟩ := e.surjective j
    rw [packed_inflow]
    exact hc _ (fun h => hs (congrArg e (Subtype.ext h)))
      (fun h => ht (congrArg e (Subtype.ext h)))

-- Sketch: The sink belongs to the retained set.
theorem packed_value (f : Fin P.m → ℕ) : (P.packed e).value f = P.value f :=
  P.packed_inflow e _ ⟨P.t, P.sink_active⟩

-- Sketch: Every feasible competitor has the same value after packing.
theorem packed_max {f : Fin P.m → ℕ} (h : (P.packed e).IsMaxFlow f) : P.IsMaxFlow f := by
  refine ⟨(P.packed_feasible e _).mp h.1, ?_⟩
  intro g hg
  rw [← P.packed_value e, ← P.packed_value e f]
  exact h.2 _ ((P.packed_feasible e _).mpr hg)

end BlockFlow.MaxFlow.Input
