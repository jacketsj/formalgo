import BlockFlow.Impl.Point.Events

/-!
# Indexing the prices for one IPM move

D20. Keep the order of occurrences at original vertices, including
duplicates. Midpoint contributions use the ordered, deduplicated
event lists. One stable scatter per output table replaces a full
scan per coordinate.
-/

namespace BlockFlow.Impl.Point

open Engine

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Original vertices in input order. -/
def members (k : Fin L) : List (Fin n) :=
  (x.cuts k).filterMap fun u =>
    if h : u.val < n then some ⟨u.val, h⟩ else none

/-- Split the slack half-edges by the direction of crossing. -/
def directed (positive : Bool) (es : List (Fin (m + m)))
    (mark : Fin (n + m) → Bool) : List (Fin m) :=
  es.filterMap fun e =>
    if h : e.val < m then none
    else
      let j : Fin m := ⟨e.val - m, by omega⟩
      if positive then
        if mark (Fin.natAdd n j) then some j else none
      else
        if mark (Fin.natAdd n j) then none else some j

/-- Tables consumed by the coordinate loops. -/
structure Plan (n m L : ℕ) where
  boundary : Vector (List (Fin (m + m))) L
  balance : Vector (List (Fin L)) n
  plus : Vector (List (Fin L)) m
  minus : Vector (List (Fin L)) m

/-- One side of the capacity-price scatter. -/
def side (a : Vector (List (Fin (m + m))) L) (positive : Bool) :
    Vector (List (Fin L)) m :=
  let cuts := RowMarks.tabulate x.cuts
    (fun k => directed positive (Buckets.row a k)) []
  Buckets.build (Buckets.entries (Buckets.row cuts))

/-- Share the event table across weight sums and both price directions. -/
def prepare : Plan n m L :=
  let a := events x
  ⟨a, Buckets.build (Buckets.entries (members x)), side x a true, side x a false⟩

/-- Reference order of the signed edge keys. -/
def sideKeys (positive : Bool) : List (Fin m × Fin L) :=
  Buckets.entries fun k =>
    directed positive (reference x k) (fun u => decide (u ∈ x.cuts k))

-- Sketch: Replace the scratch vector by its pointwise lookup theorem
-- and the sorted rows by their characterization.
theorem side_eq (positive : Bool) :
    side x (events x) positive = Buckets.build (sideKeys x positive) := by
  simp only [side, sideKeys]
  congr 2
  funext k
  rw [Buckets.row, RowMarks.get_tabulate, row_events]

-- Sketch: One output occurrence at most per inspected event.
theorem size_side_le (a : Vector (List (Fin (m + m))) L) (positive : Bool) :
    Buckets.size (side x a positive) ≤ Buckets.size a := by
  simp only [side, Buckets.size_build, Buckets.length_entries]
  apply Finset.sum_le_sum
  intro k _
  rw [Buckets.row, RowMarks.get_tabulate, directed]
  exact List.length_filterMap_le ..

-- Sketch: Each listed vertex contributes at least two units of volume.
theorem cut_lengths_le : (∑ k, (x.cuts k).length) ≤ volume x := by
  apply Finset.sum_le_sum
  intro k _
  induction x.cuts k with
  | nil => simp
  | cons u l ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

-- Sketch: Stable scatter preserves length. Each original-vertex occurrence
-- derives from one input vertex.
theorem size_balance_le : Buckets.size (prepare x).balance ≤ volume x := by
  simp only [prepare, Buckets.size_build, Buckets.length_entries]
  exact le_trans (Finset.sum_le_sum fun i _ =>
    show (members x i).length ≤ (x.cuts i).length from List.length_filterMap_le ..)
    (cut_lengths_le x)

-- Sketch: Only a slack half can emit a key, and that key goes to
-- exactly one side.
theorem length_directed_le (es : List (Fin (m + m))) (mark : Fin (n + m) → Bool) :
    (directed true es mark).length + (directed false es mark).length ≤ es.length := by
  induction es with
  | nil => simp [directed]
  | cons e es ih =>
    unfold directed at *
    simp only [List.filterMap_cons, List.length_cons, Bool.false_eq_true,
      ↓reduceIte] at ih ⊢
    by_cases h : e.val < m
    · simp only [dif_pos h]; omega
    · by_cases hm : mark (Fin.natAdd n (⟨e.val - m, by omega⟩ : Fin m)) = true <;>
        simp only [dif_neg h, hm, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

-- Sketch: Add both sides per cut before summing the bound.
theorem size_sides_le :
    Buckets.size (prepare x).plus + Buckets.size (prepare x).minus ≤
      Buckets.size (prepare x).boundary := by
  simp only [prepare, side, Buckets.size_build, Buckets.length_entries,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp only [Buckets.row, RowMarks.get_tabulate]
  exact length_directed_le ..

-- Sketch: Two copies of the event bound and the balance bound suffice.
theorem size_prepare_le :
    let p := prepare x
    Buckets.size p.boundary + Buckets.size p.balance +
      Buckets.size p.plus + Buckets.size p.minus ≤ 5 * volume x := by
  have he : Buckets.size (prepare x).boundary ≤ 2 * volume x := size_events_le x
  have hb := size_balance_le x
  have hs := size_sides_le x
  dsimp only
  omega

end BlockFlow.Impl.Point
