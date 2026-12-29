import BlockFlow.Impl.PackedFamily
import Engine.Library.GroupRuns.Work

/-!
# Charged traversal for packed auxiliary families

A level shares one inverse index. Each parent is charged only for
its active vertices, the local label range, its own memberships and
the radix passes on those records. Costs here are traversal charges,
separate from the subsequent scalar queries and machine lowering.
-/

namespace BlockFlow.Impl.PackedFamily

open BlockFlow.Approx.PackedCuts Engine Engine.Library

variable {n k u L : ℕ}

/-- Allocate the inverse index once and scatter all input incidences. -/
def indexPlan (rs : Vector (List (Fin n)) u) :=
  Charged.pay (n + u + 2 * Buckets.size rs + 1) (index rs)

/-- Count the active traversal and two visits per emitted membership
for mapping and flattening. -/
def recordsPlan (x : Input n k u) :=
  Charged.pay (2 * x.active.length + 2 * x.entries.length + 1) x.entries

/-- Mark the active indices and sweep the local range. The last
charge covers singleton lists and the final packing traversal. -/
def rowsPlan (x : Input n k u) : Charged (List (List (Fin (k + 3)))) :=
  (recordsPlan x).thenDo fun es =>
    (GroupRuns.groupPlan es).thenDo fun groups =>
      (Charged.pay (2 * x.active.length + 4 * k + 10) x.singles).thenDo fun ss =>
        Charged.pay (4 * groups.length + ss.length + 1) (groups.map Prod.snd ++ ss)

-- Sketch: Erase the grouped record traversal.
theorem rowsPlan_value (x : Input n k u) : (rowsPlan x).value = x.rows := by
  simp [rowsPlan, recordsPlan, GroupRuns.groupPlan_value, Input.rows, Input.base]

/-- Structural work bound in the local vertex count. -/
def budget (u L a : ℕ) :=
  (u.log2 + 1) * (5 * (L * a) + 18) + 14 * (L * a) + 8 * a + 50

-- Sketch: The digit schedule depends on the global ID width.
-- The traversals themselves see only the local rows and records.
theorem rowsPlan_cost {cs : List (Finset (Fin n))} {A : Finset (Fin n)}
    {localA : Finset (Fin k)} {x : Input n k cs.length} (h : Ready cs A localA L x) :
    (rowsPlan x).cost ≤ budget cs.length L A.card := by
  have ha : x.active.length = A.card := by
    rw [← h.set, List.toFinset_card_of_nodup h.list]
  have hk := h.small
  have he := h.entries_length
  have hs := h.extra_length
  have hg := h.valid.length
  simp only [Input.out, Input.rows, Input.base, Input.singles, List.length_map,
    List.length_append] at hg
  have hp := GroupRuns.groupPlan_cost x.entries
  have hm := Nat.mul_le_mul_left (cs.length.log2 + 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 he) 18)
  simp only [budget, rowsPlan, recordsPlan, Charged.thenDo_cost, Charged.pay_cost,
    Charged.pay_value, GroupRuns.groupPlan_value, Input.singles, List.length_map]
  omega

end BlockFlow.Impl.PackedFamily
