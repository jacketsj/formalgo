import BlockFlow.MaxFlow.Front.Plan
import Engine.Library.Compression.Size
import Engine.WordMetric

/-!
# Bounding the schedule loops on arbitrary serialized graphs

Even untrusted endpoint words are compressed from just two labels
per edge and the terminals. The new capacity is either one or a
word in the input. This bounds both logarithm arguments in terms
of the input metric without assuming a valid graph.
-/

namespace BlockFlow.MaxFlow.Front

open Engine Engine.Library Check

open Formalgo Formalgo.Lib.IR

/-- Represented capacities in scan order. -/
def capacities (g : Graph) :=
  (List.range (Pack.count g)).map fun i => (Pack.edge g i).2.2

-- Sketch: The two updates are associative on disjoint scan segments.
theorem scan_eq (g : Graph) (is : List Nat) (t : Totals) :
    is.foldl (update g) t =
      (t.1 + (is.map fun i => (Pack.edge g i).2.2).sum,
        (is.map fun i => (Pack.edge g i).2.2).foldl max t.2) := by
  induction is generalizing t with
  | nil => simp
  | cons i is ih => simp [ih, update, Nat.add_assoc]

-- Sketch: Recover every original capacity from its encoded triple.
theorem capacity_le (g : Graph) (i : Nat) : (Pack.edge g i).2.2 ≤ inputMetric g := by
  have ht := (WordMetric.prod_iff _ g.1 g.2).mp (WordMetric.fits_metric g)
  have hx := (WordMetric.prod_iff _ g.2.1 g.2.2).mp ht.2
  have hy := (WordMetric.prod_iff _ g.2.2.1 g.2.2.2).mp hx.2
  have h := (WordMetric.list_iff _ _).mp hy.2
  simp only [Pack.edge, List.getD]
  cases he : g.2.2.2[i]? with
  | none => exact Nat.zero_le _
  | some e =>
    have hc := h.2 e (List.mem_of_getElem? he)
    exact (WordMetric.nat_iff _ _).mp
      ((WordMetric.prod_iff _ e.2.1 e.2.2).mp ((WordMetric.prod_iff _ e.1 e.2).mp hc).2).2

-- Sketch: The compact edge list is written once in the original
-- order. A missing read yields zero.
theorem packed_capacity_le (g : Graph) (i : Nat) :
    (Pack.edge (Pack.pack g).1 i).2.2 ≤ inputMetric g + 1 := by
  simp only [Pack.edge, Pack.pack, List.getD, List.getElem?_map]
  cases (List.range (Pack.count g))[i]? with
  | none => exact Nat.zero_le _
  | some j =>
    change max 1 (Pack.edge g j).2.2 ≤ _
    exact max_le (by omega) (Nat.le_succ_of_le (capacity_le g j))

-- Sketch: The running maximum and the sum are bounded on every
-- prefix. Retain an arbitrary starting maximum in the induction.
theorem scan_bound (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) (z : Nat) (hz : z ≤ b) :
    xs.sum ≤ xs.length * b ∧ xs.foldl max z ≤ b := by
  induction xs generalizing z with
  | nil => simp [hz]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy])) (max z x) (max_le hz hx)
    rw [List.length_cons, Nat.succ_mul, List.sum_cons, List.foldl_cons]
    exact ⟨by omega, ht.2⟩

-- Sketch: Packing emits one edge per original position.
theorem count_eq (g : Graph) : Pack.count (Pack.pack g).1 = Pack.count g := by
  simp [Pack.count, Pack.pack]

-- Sketch: Apply the list estimate to the transformed edge words.
theorem totals_le (g : Graph) :
    (totals (Pack.pack g).1).1 ≤ Pack.count g * (inputMetric g + 1) ∧
    (totals (Pack.pack g).1).2 ≤ inputMetric g + 1 := by
  have hb : ∀ x ∈ capacities (Pack.pack g).1, x ≤ inputMetric g + 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact packed_capacity_le _ _
  have h := scan_bound _ _ hb 0 (Nat.zero_le _)
  simp only [capacities, List.length_map, List.length_range, count_eq] at h
  simpa only [totals, scan_eq, Nat.zero_add, count_eq] using h

/-- The logarithms depend only on the number of stored edges and
the largest input word or encoding length. -/
def upper (g : Graph) :=
  let m := Pack.count g
  Pack.work g + (2 * m + 2 * (m * (inputMetric g + 1)).log2 +
    2 * (16 * (3 * m + 4) ^ 3 * (inputMetric g + 3)).log2 + 14)

-- Sketch: The compression cursor cannot exceed its traversal count.
-- Substitute that count and the two scan bounds into the measured cost.
theorem work_le (g : Graph) : work g ≤ upper g := by
  have hc : (Pack.pack g).1.1 ≤ 2 * Pack.count g + 2 :=
    (Compression.compress_size Pack.len Pack.bound Pack.key g).1
  have hx := totals_le g
  have hs : scale (Pack.pack g).1 (totals (Pack.pack g).1).2 - 1 ≤
      16 * (3 * Pack.count g + 4) ^ 3 * (inputMetric g + 3) := by
    apply le_trans (Nat.sub_le _ _)
    rw [scale, count_eq, ← pow_two, ← pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) (by omega)
  simp only [work, extra, upper, count_eq]
  have hm : Monotone Nat.log2 := by
    intro x y h
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right h
  have ha := hm hx.1
  have hb := hm hs
  omega

end BlockFlow.MaxFlow.Front
