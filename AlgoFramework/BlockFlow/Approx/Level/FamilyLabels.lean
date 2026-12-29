import BlockFlow.Approx.Level.Family

/-!
# Label representation for grouping common-refinement cells

LRW §4's cut family need not materialize every vertex's full refinement
cell. Maintain a dense label per vertex at each level. Starting with the
last partition, group vertices by pairs of the next refinement label and
the newly included partition label. The equivalence relation for the
common refinement follows from equality of these pairs. Every grouping
step has labels in Fin n, and enumerating the resulting classes once
per level supplies `CutLayers`. These are the mathematical representation
contracts for an implementation by sorting or keyed grouping.
-/

namespace BlockFlow.Approx.Level

open BlockFlow Finset

variable {n : ℕ}

/-- Class of vertices with the same key as v. -/
def keyClass {K : Type*} [DecidableEq K] (key : Fin n → K) (v : Fin n) : Finset (Fin n) :=
  univ.filter (fun u => key u = key v)

-- Sketch: The representative itself has the required key.
theorem keyClass_mem_self {K : Type*} [DecidableEq K] (key : Fin n → K) (v : Fin n) :
    v ∈ keyClass key v := by simp [keyClass]

-- Sketch: If representatives have equal keys, so do their predicates defining the
-- class. Conversely equal classes contain both representatives, giving key equality.
theorem keyClass_eq {K : Type*} [DecidableEq K] (key : Fin n → K) (u v : Fin n) :
    keyClass key u = keyClass key v ↔ key u = key v := by
  constructor
  · intro h
    have hu := keyClass_mem_self key u
    rw [h] at hu
    exact (Finset.mem_filter.mp hu).2
  · intro h
    ext w
    simp [keyClass, h]

/-- A dense relabeling witness, using the least index in each key class.
The representation law below is all that a provider must satisfy. -/
noncomputable def denseLabel {K : Type*} [DecidableEq K] (key : Fin n → K) (v : Fin n) : Fin n :=
  (keyClass key v).min' ⟨v, keyClass_mem_self key v⟩

-- Sketch: The least representatives lie in their own classes. If representatives
-- coincide the keys coincide; if the keys coincide the classes and their least
-- representatives coincide. Thus the finite dense labels preserve key equality.
theorem denseLabel_eq {K : Type*} [DecidableEq K] (key : Fin n → K) (u v : Fin n) :
    denseLabel key u = denseLabel key v ↔ key u = key v := by
  constructor
  · intro h
    have hu : denseLabel key u ∈ keyClass key u := Finset.min'_mem _ _
    have hv : denseLabel key v ∈ keyClass key v := Finset.min'_mem _ _
    rw [h] at hu
    exact (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
  · intro h
    have heq := (keyClass_eq key u v).mpr h
    unfold denseLabel
    congr 1

/-- A label maps each vertex to its common-refinement cell at level i.
Equality of labels represents exactly agreement on all levels from i to L−1. -/
def RepresentsRefinement (P : ℕ → Fin n → ℕ) (L i : ℕ) (lab : Fin n → Fin n) : Prop :=
  ∀ u v, lab u = lab v ↔ ∀ j, i ≤ j → j < L → P j u = P j v

-- Sketch: At the top level the agreement condition has exactly one index, L−1.
-- Any relabeling that preserves equality of the top partition labels represents it.
theorem represents_top {P : ℕ → Fin n → ℕ} {L : ℕ} (hL : 0 < L)
    (lab : Fin n → Fin n) (h : ∀ u v, lab u = lab v ↔ P (L - 1) u = P (L - 1) v) :
    RepresentsRefinement P L (L - 1) lab := by
  intro u v
  rw [h u v]
  constructor
  · intro he j hj hlt
    have heq : j = L - 1 := by omega
    simpa [heq] using he
  · intro he
    exact he _ le_rfl (by omega)

-- Sketch: Equality of the new pair labels means equality at the new index i and
-- agreement at every later index, by the representation of the next refinement.
theorem represents_step {P : ℕ → Fin n → ℕ} {L i : ℕ} (hi : i < L)
    {next : Fin n → Fin n} (hnext : RepresentsRefinement P L (i + 1) next)
    (lab : Fin n → Fin n) (h : ∀ u v, lab u = lab v ↔ P i u = P i v ∧ next u = next v) :
    RepresentsRefinement P L i lab := by
  intro u v
  rw [h u v, hnext u v]
  constructor
  · intro he j hj hlt
    by_cases hj' : j = i
    · simpa [hj'] using he.1
    · exact he.2 j (by omega) hlt
  · intro he
    exact ⟨he i le_rfl hi, fun j hj hlt => he j (by omega) hlt⟩

-- Sketch: The dense relabeling witness preserves equality of the top partition keys.
theorem represents_top_dense (P : ℕ → Fin n → ℕ) {L : ℕ} (hL : 0 < L) :
    RepresentsRefinement P L (L - 1) (denseLabel (P (L - 1))) :=
  represents_top hL _ (denseLabel_eq _)

-- Sketch: Pair keys are equal exactly when both coordinates agree. A dense relabeling
-- of these keys therefore satisfies the incremental representation law.
theorem represents_step_dense {P : ℕ → Fin n → ℕ} {L i : ℕ} (hi : i < L)
    {next : Fin n → Fin n} (hnext : RepresentsRefinement P L (i + 1) next) :
    RepresentsRefinement P L i (denseLabel (fun v => (P i v, next v))) := by
  apply represents_step hi hnext
  intro u v
  rw [denseLabel_eq, Prod.mk.injEq]

-- Sketch: The finite dense-label class is a refinement cell by the represented
-- equivalence relation. No enumeration of all pairs of vertices is required.
theorem represented_class {P : ℕ → Fin n → ℕ} {L i : ℕ} {lab : Fin n → Fin n}
    (h : RepresentsRefinement P L i lab) (v : Fin n) :
    keyClass lab v = refCluster P L i v := by
  ext u
  simp only [keyClass, refCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h u v

-- Sketch: Equality of all relevant partition labels is a finite-key equality
-- relation, so a dense relabeling exists. The incremental lemmas above give
-- the same representation from one grouping operation per level.
theorem exists_refinement_labels (P : ℕ → Fin n → ℕ) (L : ℕ) :
    ∃ lab : Fin L → Fin n → Fin n, ∀ i : Fin L, RepresentsRefinement P L i (lab i) := by
  classical
  let key (i : Fin L) (v : Fin n) (j : Fin L) := if i ≤ j then P j v else 0
  refine ⟨fun i => denseLabel (key i), ?_⟩
  intro i u v
  rw [denseLabel_eq]
  constructor
  · intro he j hj hlt
    have heq := congrFun he ⟨j, hlt⟩
    simpa only [key, if_pos (show i ≤ (⟨j, hlt⟩ : Fin L) from hj)] using heq
  · intro he
    funext j
    by_cases hj : i ≤ j
    · simp only [key, if_pos hj]
      exact he j hj j.isLt
    · simp [key, hj]

/-- Grouping output for a finite key function: each nonempty class occurs once. -/
def Grouped {K : Type*} [DecidableEq K] (key : Fin n → K)
    (cells : List (Finset (Fin n))) : Prop :=
  cells.Nodup ∧ ∀ C, C ∈ cells ↔ ∃ v, C = keyClass key v

-- Sketch: Grouping the dense labels of each represented refinement produces precisely
-- the required level cells, so the flattened enumeration has `CutLayers`'s sparse
-- guarantee and size bounds. All label and grouping choices are abstract.
def CutLayers.ofGrouped (P : ℕ → Fin n → ℕ) (L : ℕ) (lab : Fin L → Fin n → Fin n)
    (hRep : ∀ i : Fin L, RepresentsRefinement P L i (lab i))
    (cells : Fin L → List (Finset (Fin n))) (hgroup : ∀ i, Grouped (lab i) (cells i)) :
    CutLayers P L where
  cells := cells
  nodup i := (hgroup i).1
  correct i C := by
    rw [(hgroup i).2 C]
    simp only [represented_class (hRep i)]

end BlockFlow.Approx.Level
