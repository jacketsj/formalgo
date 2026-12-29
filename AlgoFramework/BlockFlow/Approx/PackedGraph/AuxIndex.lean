import BlockFlow.Gen.IncidentPack.Representative
import BlockFlow.Approx.PackedGraph.Capacity

/-!
# Auxiliary vertex and edge index correspondence

The packed auxiliary graph retains the incident original edge block
and has three terminal arms per local vertex. An exterior dummy, if
present, uses one representative original exterior vertex for its
three zero-capacity arms. The terminal indices are preserved and
the vertex map is bijective on the parent and the three terminals.
-/

namespace BlockFlow.Gen.IncidentPack

open BlockFlow.Approx Finset

variable {n m k l : ℕ} {G : Digraph n m} {A : Finset (Fin n)}
variable (p : IncidentPack G A k l)

/-- The supported auxiliary vertices are the original parent and all terminals. -/
def auxParent {N : ℕ} (U : Finset (Fin N)) : Finset (Fin (N + 3)) :=
  U.map (Fin.castAddEmb 3) ∪ (univ : Finset (Fin 3)).map (Fin.natAddEmb N)

-- Sketch: A cast original index is distinct from every terminal index.
theorem auxParent_cast {N : ℕ} (U : Finset (Fin N)) (v : Fin N) :
    Fin.castAdd 3 v ∈ auxParent U ↔ v ∈ U := by
  unfold auxParent
  simp only [mem_union, mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply, mem_univ, true_and,
    Fin.castAdd_inj]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨i, hi⟩)
    · exact hw
    · exact (x4e_castAdd_ne_natAdd v i hi.symm).elim
  · intro hv
    exact Or.inl ⟨v, hv, rfl⟩

-- Sketch: All three terminal indices are explicitly in the second image.
theorem auxParent_term {N : ℕ} (U : Finset (Fin N)) (i : Fin 3) :
    Fin.natAdd N i ∈ auxParent U :=
  mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩)

/-- Map original auxiliary positions to local positions. -/
def auxVertex : Fin (n + 3) → Fin (k + 3) :=
  Fin.addCases (fun v => Fin.castAdd 3 (p.pack v)) (Fin.natAdd k)

-- Sketch: The original-vertex branch uses the parent packing.
theorem auxVertex_cast (v : Fin n) : p.auxVertex (Fin.castAdd 3 v) = Fin.castAdd 3 (p.pack v) := by
  simp [auxVertex]

-- Sketch: The terminal branch preserves the terminal index.
theorem auxVertex_term (i : Fin 3) : p.auxVertex (Fin.natAdd n i) = Fin.natAdd k i := by
  simp [auxVertex]

-- Sketch: Split the sum-indexed auxiliary universe into its two blocks.
theorem auxVertex_cases {N : ℕ} (w : Fin (N + 3)) :
    (∃ v : Fin N, w = Fin.castAdd 3 v) ∨ (∃ i : Fin 3, w = Fin.natAdd N i) :=
  Fin.addCases (fun v => Or.inl ⟨v, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) w

-- Sketch: The parent membership equivalence applies to original indices;
-- all terminals are supported on both sides.
theorem auxVertex_inside (v : Fin (n + 3)) :
    v ∈ auxParent A ↔ p.auxVertex v ∈ auxParent p.localA := by
  rcases auxVertex_cases v with ⟨u, rfl⟩ | ⟨i, rfl⟩
  · rw [p.auxVertex_cast, auxParent_cast, auxParent_cast]
    exact p.inside u
  · rw [p.auxVertex_term]
    exact ⟨fun _ => auxParent_term _ _, fun _ => auxParent_term _ _⟩

-- Sketch: On original supported vertices use the parent injection.
-- Mixed original-terminal indices cannot be equal, and equal terminals
-- have equal terminal indices.
theorem auxVertex_injective_inside : Set.InjOn p.auxVertex ↑(auxParent A) := by
  intro a ha b hb he
  rcases auxVertex_cases a with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases auxVertex_cases b with ⟨v, rfl⟩ | ⟨j, rfl⟩
  · rw [p.auxVertex_cast, p.auxVertex_cast, Fin.castAdd_inj] at he
    exact congrArg (Fin.castAdd 3)
      (p.injective_inside ((auxParent_cast A u).mp ha) ((auxParent_cast A v).mp hb) he)
  · rw [p.auxVertex_cast, p.auxVertex_term] at he
    exact (x4e_castAdd_ne_natAdd _ _ he).elim
  · rw [p.auxVertex_term, p.auxVertex_cast] at he
    exact (x4e_castAdd_ne_natAdd _ _ he.symm).elim
  · rw [p.auxVertex_term, p.auxVertex_term, Fin.natAdd_inj] at he
    exact congrArg (Fin.natAdd n) he

-- Sketch: Every local supported original vertex has its original parent
-- preimage; each terminal has its matching original terminal.
theorem auxVertex_covers (w : Fin (k + 3)) (hw : w ∈ auxParent p.localA) :
    ∃ v ∈ auxParent A, p.auxVertex v = w := by
  rcases auxVertex_cases w with ⟨u, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨v, hv, he⟩ := p.covers u ((auxParent_cast _ _).mp hw)
    refine ⟨Fin.castAdd 3 v, (auxParent_cast A v).mpr hv, ?_⟩
    rw [p.auxVertex_cast, he]
  · exact ⟨Fin.natAdd n i, auxParent_term _ _, p.auxVertex_term i⟩

/-- Embed a sum of indexed blocks by embeddings of its two blocks. -/
def addEmbedding {a b r s : ℕ} (e : Fin a ↪ Fin b) (f : Fin r ↪ Fin s) :
    Fin (a + r) ↪ Fin (b + s) :=
  finSumFinEquiv.symm.toEmbedding.trans ((e.sumMap f).trans finSumFinEquiv.toEmbedding)

-- Sketch: Sum equivalence sends the left block into the corresponding left block.
theorem addEmbedding_left {a b r s : ℕ} (e : Fin a ↪ Fin b) (f : Fin r ↪ Fin s) (i : Fin a) :
    addEmbedding e f (Fin.castAdd r i) = Fin.castAdd s (e i) := by
  simp [addEmbedding, finSumFinEquiv_apply_left]

-- Sketch: Similarly the right block maps by its own embedding.
theorem addEmbedding_right {a b r s : ℕ} (e : Fin a ↪ Fin b) (f : Fin r ↪ Fin s) (i : Fin r) :
    addEmbedding e f (Fin.natAdd a i) = Fin.natAdd b (f i) := by
  simp [addEmbedding, finSumFinEquiv_apply_right]

/-- One original representative for each compact vertex, as an embedding. -/
noncomputable def repEmb : Fin k ↪ Fin n := ⟨p.representative, p.representative_injective⟩

/-- Retain original incident edges and one set of terminal arms per
compact vertex. The exterior representative's arms have zero capacity. -/
noncomputable def auxEdge : Fin (l + (k + (k + k))) ↪ Fin (m + (n + (n + n))) :=
  addEmbedding p.edge (addEmbedding p.repEmb (addEmbedding p.repEmb p.repEmb))

-- Sketch: The original edge block uses the retained original index.
theorem auxEdge_o (i : Fin l) : p.auxEdge (x4e_oEdge k l i) = x4e_oEdge n m (p.edge i) := by
  simp [auxEdge, x4e_oEdge, addEmbedding_left]

-- Sketch: Each terminal block uses the compact vertex's representative.
theorem auxEdge_x (v : Fin k) : p.auxEdge (x4e_xEdge k l v) = x4e_xEdge n m (p.representative v) := by
  simp [auxEdge, x4e_xEdge, addEmbedding_left, addEmbedding_right, repEmb]

-- Sketch: The source arm belongs to the third index block.
theorem auxEdge_s (v : Fin k) : p.auxEdge (x4e_sEdge k l v) = x4e_sEdge n m (p.representative v) := by
  simp [auxEdge, x4e_sEdge, addEmbedding_left, addEmbedding_right, repEmb]

-- Sketch: The sink arm belongs to the fourth index block.
theorem auxEdge_t (v : Fin k) : p.auxEdge (x4e_tEdge k l v) = x4e_tEdge n m (p.representative v) := by
  simp only [auxEdge, x4e_tEdge, addEmbedding_right, repEmb, Function.Embedding.coeFn_mk]

-- Sketch: Successively split the four edge index blocks.
theorem auxEdge_cases {N M : ℕ} (e : Fin (M + (N + (N + N)))) :
    (∃ i : Fin M, e = x4e_oEdge N M i) ∨ (∃ v : Fin N, e = x4e_xEdge N M v) ∨
      (∃ v : Fin N, e = x4e_sEdge N M v) ∨ (∃ v : Fin N, e = x4e_tEdge N M v) :=
  Fin.addCases (fun i => Or.inl ⟨i, rfl⟩)
    (Fin.addCases (fun v => Or.inr (Or.inl ⟨v, rfl⟩))
      (Fin.addCases (fun v => Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))
        (fun v => Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))))) e

end BlockFlow.Gen.IncidentPack
