import BlockFlow.Approx.AuxDefs
import BlockFlow.Gen.CutOverlapAppend

/-!
# Sparse cut-family enumeration on the auxiliary graph

LRW Lemma 5.5. Intersect the lower-level cut lists with A and lift to the
original vertices of the auxiliary graph, omitting empty cuts. Append
singletons for the three terminals and for original vertices outside A.
The list may retain duplicate cuts from different levels. Its membership
matches the nonempty cuts in `auxFamily`, and its overlap is at most L+1.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.CutCoords Finset

variable {n : ℕ}

/-- Lift a cut restricted to A into the original vertices of the auxiliary graph. -/
def auxLiftCut (A C : Finset (Fin n)) : Finset (Fin (n + 3)) :=
  (C ∩ A).map (Fin.castAddEmb 3)

/-- The restricted original cuts; empty restrictions are omitted. -/
def auxBaseCutList (cuts : List (Finset (Fin n))) (A : Finset (Fin n)) :
    List (Finset (Fin (n + 3))) :=
  (cuts.map (auxLiftCut A)).filter (fun D => decide D.Nonempty)

/-- Singleton cuts needed independently of the lower-level list. -/
def auxSingletons (A : Finset (Fin n)) : Finset (Finset (Fin (n + 3))) :=
  {{Fin.natAdd n 0}, {Fin.natAdd n 1}, {Fin.natAdd n 2}} ∪
    ((univ.filter fun v => v ∉ A).image fun v => ({Fin.castAdd 3 v} : Finset (Fin (n + 3))))

/-- The auxiliary cut list, including its coverage singletons. -/
noncomputable def auxCutList (cuts : List (Finset (Fin n))) (A : Finset (Fin n)) :
    List (Finset (Fin (n + 3))) :=
  auxBaseCutList cuts A ++ (auxSingletons A).toList

-- Sketch: Membership in the embedding of C∩A is exactly membership in that intersection.
theorem auxLiftCut_mem (A C : Finset (Fin n)) (v : Fin n) :
    Fin.castAdd 3 v ∈ auxLiftCut A C ↔ v ∈ C ∧ v ∈ A := by
  simp [auxLiftCut]

-- Sketch: Combine map and filter membership in the restricted list.
theorem auxBaseCutList_mem (cuts : List (Finset (Fin n))) (A : Finset (Fin n))
    (D : Finset (Fin (n + 3))) : D ∈ auxBaseCutList cuts A ↔
      D.Nonempty ∧ ∃ C ∈ cuts, auxLiftCut A C = D := by
  unfold auxBaseCutList
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
  tauto

-- Sketch: Each extra cut is literally a singleton, whether terminal or outside A.
theorem auxSingletons_singleton (A : Finset (Fin n)) (D : Finset (Fin (n + 3)))
    (hD : D ∈ auxSingletons A) : ∃ u : Fin (n + 3), D = {u} := by
  rcases Finset.mem_union.mp hD with hT | hV
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨_, rfl⟩

-- Sketch: Expand the common definition of the three singleton families and regroup
-- the unions using associativity.
theorem auxFamily_split (P : ℕ → Fin n → ℕ) (L : ℕ) (A : Finset (Fin n)) :
    auxFamily P L A = (cutFamily P L).image (auxLiftCut A) ∪ auxSingletons A := by
  unfold auxLiftCut
  simp [auxFamily, auxSingletons]

-- Sketch: Restricted list membership is image membership with nonempty intersection,
-- using the given enumeration equivalence. The singleton list is already nonempty.
theorem auxCutList_mem {P : ℕ → Fin n → ℕ} {L : ℕ} (cuts : List (Finset (Fin n)))
    (henum : ∀ C, C ∈ cuts ↔ C ∈ cutFamily P L) (A : Finset (Fin n))
    (D : Finset (Fin (n + 3))) : D ∈ auxCutList cuts A ↔ D ∈ auxFamily P L A ∧ D.Nonempty := by
  unfold auxCutList
  rw [List.mem_append, Finset.mem_toList, auxBaseCutList_mem, auxFamily_split]
  constructor
  · rintro (⟨hne, C, hC, rfl⟩ | hD)
    · exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C, (henum C).mp hC, rfl⟩), hne⟩
    · obtain ⟨u, rfl⟩ := auxSingletons_singleton A D hD
      exact ⟨Finset.mem_union_right _ hD, Finset.singleton_nonempty _⟩
  · rintro ⟨hD, hne⟩
    rcases Finset.mem_union.mp hD with hB | hS
    · obtain ⟨C, hC, heq⟩ := Finset.mem_image.mp hB
      exact Or.inl ⟨hne, C, (henum C).mpr hC, heq⟩
    · exact Or.inr hS

-- Sketch: Counting occurrences of an original vertex in the restricted list
-- is exactly counting its occurrences in the old list if it belongs to A,
-- and zero otherwise. A terminal belongs to none of the lifted cuts. Removing
-- empty restrictions changes no such count. Use the countP representation.
theorem auxBaseCutList_overlap {cuts : List (Finset (Fin n))} {L : ℕ}
    (h : Overlap cuts L) (A : Finset (Fin n)) : Overlap (auxBaseCutList cuts A) L := by
  classical
  intro u
  rw [positions_eq_countP (auxBaseCutList cuts A) (fun D => u ∈ D)]
  unfold auxBaseCutList
  rw [List.countP_filter, List.countP_map]
  by_cases hu : ∃ v : Fin n, Fin.castAdd 3 v = u
  · obtain ⟨v, rfl⟩ := hu
    have hfun : ((fun D : Finset (Fin (n + 3)) =>
        decide (Fin.castAdd 3 v ∈ D) && decide D.Nonempty) ∘ auxLiftCut A) =
          fun C => decide (v ∈ C ∧ v ∈ A) := by
      funext C
      have he := auxLiftCut_mem A C v
      by_cases hv : v ∈ C ∧ v ∈ A
      · have hn : (auxLiftCut A C).Nonempty := ⟨_, he.mpr hv⟩
        simp [he, hv, hn]
      · simp [he, hv]
    rw [hfun]
    by_cases hv : v ∈ A
    · simp only [hv, and_true]
      have hv' := h v
      rw [positions_eq_countP cuts (fun C => v ∈ C)] at hv'
      exact hv'
    · simp [hv]
  · have hfun : ((fun D : Finset (Fin (n + 3)) => decide (u ∈ D) && decide D.Nonempty) ∘
        auxLiftCut A) = fun _ => false := by
      funext C
      have hnot : u ∉ auxLiftCut A C := by
        intro hmem
        obtain ⟨v, _, he⟩ := Finset.mem_map.mp hmem
        exact hu ⟨v, he⟩
      simp [hnot]
    rw [hfun]
    simp

-- Sketch: Among distinct singleton cuts a vertex occurs in at most its own singleton.
theorem auxSingletons_overlap (A : Finset (Fin n)) : Overlap (auxSingletons A).toList 1 := by
  apply overlap_of_cover (Finset.nodup_toList _) (fun u => {{u}})
  · intro u; simp
  · intro u D hD hu
    obtain ⟨v, rfl⟩ := auxSingletons_singleton A D (Finset.mem_toList.mp hD)
    have hEq : u = v := Finset.mem_singleton.mp hu
    subst v
    simp

-- Sketch: Append the restricted list and the singleton list, adding their overlap bounds.
theorem auxCutList_overlap {cuts : List (Finset (Fin n))} {L : ℕ}
    (h : Overlap cuts L) (A : Finset (Fin n)) : Overlap (auxCutList cuts A) (L + 1) :=
  (auxBaseCutList_overlap h A).append (auxSingletons_overlap A)

-- Sketch: A singleton inside A lifts from its old singleton cut; outside A it belongs
-- to the extra list. Each of the three terminal singleton cuts is explicitly appended.
theorem auxCutList_cover (cuts : List (Finset (Fin n))) (hcover : ∀ v, {v} ∈ cuts)
    (A : Finset (Fin n)) (u : Fin (n + 3)) : {u} ∈ auxCutList cuts A := by
  refine Fin.addCases (motive := fun u => {u} ∈ auxCutList cuts A) ?_ ?_ u
  · intro v
    unfold auxCutList
    by_cases hv : v ∈ A
    · apply List.mem_append.mpr
      exact Or.inl ((auxBaseCutList_mem cuts A _).mpr
        ⟨Finset.singleton_nonempty _, {v}, hcover v, by simp [auxLiftCut, hv]⟩)
    · apply List.mem_append.mpr
      apply Or.inr
      rw [Finset.mem_toList]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  · intro k
    unfold auxCutList
    apply List.mem_append.mpr
    apply Or.inr
    rw [Finset.mem_toList]
    apply Finset.mem_union_left
    fin_cases k <;> simp

-- Sketch: The first list has filtered out empty sets; the second consists of singletons.
theorem auxCutList_nonempty (cuts : List (Finset (Fin n))) (A : Finset (Fin n))
    (D : Finset (Fin (n + 3))) (hD : D ∈ auxCutList cuts A) : D.Nonempty := by
  rcases List.mem_append.mp hD with hB | hS
  · exact ((auxBaseCutList_mem cuts A D).mp hB).1
  · obtain ⟨u, rfl⟩ := auxSingletons_singleton A D (Finset.mem_toList.mp hS)
    exact Finset.singleton_nonempty _

end BlockFlow.Approx
