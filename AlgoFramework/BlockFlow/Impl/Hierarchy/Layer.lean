import BlockFlow.Impl.Hierarchy.Rank

/-!
# One dense common-refinement layer

The explicit grouped rows are retained in the cut family. A dense
vertex-rank vector, computed from its inverse membership table, is
the key coordinate used only while constructing the next lower
layer. Equality of the pair key gives exactly the common refinement.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine BlockFlow.Approx BlockFlow.Approx.Level

/-- Explicit rows and the dense rank vector for one refinement layer. -/
structure LayerData (n : ℕ) where
  partition : PartitionData n
  ranks : Vector (Fin n) n

variable {n : ℕ}

/-- Construct one actual grouped partition and its dense ranks.
The structural meter counts the finite row-head table, sparse
transpose, and final vertex-rank vector construction. -/
def layerPlan (key : Fin n → ℕ) : Charged (LayerData n) :=
  (groupedPartitionPlan key).thenDo fun x =>
    Charged.pay (16 * n + 4 * x.rows.length + 8) ⟨x, x.ranks⟩

namespace LayerData

variable (d : LayerData n)

/-- Semantic finite cells, retained only for mathematical statements. -/
def cells := d.partition.rows.map List.toFinset

/-- One represented suffix-refinement layer at a given index. -/
def Rep (P : ℕ → Fin n → ℕ) (L i : ℕ) : Prop :=
  RepresentsRefinement P L i (Method.readVector d.ranks) ∧
    d.cells.Nodup ∧ ∀ C, C ∈ d.cells ↔ ∃ v : Fin n, C = refCluster P L i v

end LayerData

-- Sketch: The rank table is precisely the transpose-based row
-- index of the grouped partition.
theorem layerPlan_rank (key : Fin n → ℕ) (u v : Fin n) :
    Method.readVector (layerPlan key).value.ranks u =
      Method.readVector (layerPlan key).value.ranks v ↔ key u = key v :=
  groupedPartition_ranks key u v

-- Sketch: The retained row enumeration is exactly the grouped
-- key-class family. Equality of dense labels gives the same classes.
theorem layerPlan_grouped (key : Fin n → ℕ) :
    Grouped (Method.readVector (layerPlan key).value.ranks) (layerPlan key).value.cells := by
  have hg := rowPlan_grouped key
  change Grouped key (layerPlan key).value.cells at hg
  refine ⟨hg.1, ?_⟩
  intro C
  rw [hg.2 C]
  have he (v : Fin n) : keyClass (Method.readVector (layerPlan key).value.ranks) v = keyClass key v := by
    ext u
    simp only [keyClass, Finset.mem_filter, Finset.mem_univ, true_and]
    exact layerPlan_rank key u v
  simp only [he]

-- Sketch: A finite-key grouping that represents the suffix equality
-- relation enumerates its exact refinement cells.
theorem layerPlan_rep (key : Fin n → ℕ) (P : ℕ → Fin n → ℕ) (L i : ℕ)
    (h : RepresentsRefinement P L i (Method.readVector (layerPlan key).value.ranks)) :
    (layerPlan key).value.Rep P L i := by
  have hg := layerPlan_grouped key
  refine ⟨h, hg.1, ?_⟩
  intro C
  rw [hg.2 C]
  simp only [represented_class h]

/-- Pair-key encoding of one level label and one dense suffix label.
The pair is a public integer, not an allocated two-dimensional table. -/
def pairKey (P : Fin n → ℕ) (next : Vector (Fin n) n) (v : Fin n) : ℕ :=
  Nat.pair (P v) (Method.readVector next v).val

-- Sketch: Nat.pair is injective in both coordinates, and a finite
-- dense label is determined by its natural value.
theorem pairKey_eq (P : Fin n → ℕ) (next : Vector (Fin n) n) (u v : Fin n) :
    pairKey P next u = pairKey P next v ↔
      P u = P v ∧ Method.readVector next u = Method.readVector next v := by
  rw [pairKey, pairKey, Nat.pair_eq_pair, Fin.val_inj]

-- Sketch: The new pair key incorporates one further level, preserving
-- agreement on all later indices via the old suffix rank table.
theorem layerPlan_step {P : ℕ → Fin n → ℕ} {L i : ℕ} (hi : i < L)
    (next : Vector (Fin n) n)
    (hnext : RepresentsRefinement P L (i + 1) (Method.readVector next)) :
    (layerPlan (pairKey (P i) next)).value.Rep P L i := by
  apply layerPlan_rep
  apply represents_step hi hnext
  intro u v
  rw [layerPlan_rank, pairKey_eq]

/-- The empty suffix uses a single mathematical equality class.
For n=0, the vector's constructor is never invoked at a vertex. -/
def emptyRanks (n : ℕ) : Vector (Fin n) n :=
  Vector.ofFn (fun v => ⟨0, v.isLt.pos⟩)

-- Sketch: The rank vectors are constant, and there are no indices
-- at or above L and below L.
theorem emptyRanks_rep (P : ℕ → Fin n → ℕ) (L : ℕ) :
    RepresentsRefinement P L L (Method.readVector (emptyRanks n)) := by
  intro u v
  constructor
  · intro _ j hj hjL
    omega
  · intro _
    simp [emptyRanks, Method.readVector]

end BlockFlow.Impl.Hierarchy
