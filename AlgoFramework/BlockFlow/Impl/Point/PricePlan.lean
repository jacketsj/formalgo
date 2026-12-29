import BlockFlow.Impl.Point.Prices
import BlockFlow.Impl.Point.EventPlan
import Engine.Library.StableScatterPlan
import Engine.Library.ArrayPlan

/-!
# Charged preparation of the sparse price-update rows

Reuse the ordered event plan. Filter original vertices once and
scatter to the balance rows. For capacity prices use one scratch
membership pass on each side, visiting only the actual event records.
-/

namespace BlockFlow.Impl.Point

open Engine Engine.Library

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Retain the original vertices in the supplied cut list. -/
def membersPlan (k : Fin L) : Charged (List (Fin n)) :=
  filterMapPlan (fun u => Charged.pay 3
    (if h : u.val < n then some ⟨u.val, h⟩ else none)) (x.cuts k)

-- Sketch: Each charged callback implements the original membership filter.
theorem membersPlan_value (k : Fin L) : (membersPlan x k).value = members x k := by
  simp only [membersPlan, filterMapPlan_value, Charged.pay_value, members]

-- Sketch: Charge the fixed-size callback and the filter loop.
theorem membersPlan_cost (k : Fin L) :
    (membersPlan x k).cost ≤ 6 * (x.cuts k).length :=
  filterMapPlan_cost_le _ _ 3 (fun _ => le_rfl)

/-- Materialize and stably scatter the retained original vertex keys. -/
def balancePlan : Charged (Vector (List (Fin L)) n) :=
  (tabulatePlan (membersPlan x)).thenDo fun a =>
    Buckets.buildRowsPlan (Buckets.row a)

-- Sketch: Each tabulated row is the exact original member list.
theorem balancePlan_value :
    (balancePlan x).value = Buckets.build (Buckets.entries (members x)) := by
  simp only [balancePlan, Charged.thenDo_value, tabulatePlan_value,
    membersPlan_value, Buckets.buildRowsPlan_value]
  have h : Buckets.row (Vector.ofFn (members x)) = members x := by
    funext i
    simp [Buckets.row]
  rw [h]

/-- The balance scatter visits each supplied member at most once
in each pass. -/
-- Sketch: Bound the emitted rows by the original cut lengths.
theorem balancePlan_cost : (balancePlan x).cost ≤ n + 7 * L + 2 + 10 * volume x := by
  have ht := tabulatePlan_cost (membersPlan x)
  have hmem : ∑ k, (membersPlan x k).cost ≤ 6 * volume x := by
    calc
      _ ≤ ∑ k, 6 * (x.cuts k).length :=
        Finset.sum_le_sum fun k _ => membersPlan_cost x k
      _ ≤ 6 * volume x := by rw [← Finset.mul_sum]
                             exact Nat.mul_le_mul_left _ (cut_lengths_le x)
  have hscatter := Buckets.buildRowsPlan_cost (members x)
  have hsize : ∑ k, (members x k).length ≤ volume x := by
    exact le_trans (Finset.sum_le_sum fun k _ => List.length_filterMap_le ..)
      (cut_lengths_le x)
  simp only [balancePlan, Charged.thenDo_cost, tabulatePlan_value, membersPlan_value]
  have h : Buckets.row (Vector.ofFn (members x)) = members x := by
    funext i
    simp [Buckets.row]
  rw [h]
  omega

/-- Keep the slack half-edge keys of one direction, using only
the actual event and midpoint mark. -/
def directedPlan (positive : Bool) (es : List (Fin (m + m)))
    (mark : Fin (n + m) → Bool) : Charged (List (Fin m)) :=
  filterMapPlan (fun e => Charged.pay 5
    (if h : e.val < m then none
    else
      let j : Fin m := ⟨e.val - m, by omega⟩
      if positive then
        if mark (Fin.natAdd n j) then some j else none
      else
        if mark (Fin.natAdd n j) then none else some j)) es

-- Sketch: Every filter branch is the original directed event test.
theorem directedPlan_value (positive : Bool) (es : List (Fin (m + m)))
    (mark : Fin (n + m) → Bool) :
    (directedPlan positive es mark).value = directed positive es mark := by
  simp only [directedPlan, filterMapPlan_value, Charged.pay_value, directed]

-- Sketch: The callback makes a bounded number of indexed tests.
theorem directedPlan_cost (positive : Bool) (es : List (Fin (m + m)))
    (mark : Fin (n + m) → Bool) :
    (directedPlan positive es mark).cost ≤ 8 * es.length :=
  filterMapPlan_cost_le _ _ 5 (fun _ => le_rfl)

/-- Materialize the signed event table and scatter it to edge rows. -/
def sidePlan (a : Vector (List (Fin (m + m))) L) (positive : Bool) :
    Charged (Vector (List (Fin L)) m) :=
  (RowMarks.tabulatePlan x.cuts (fun k => directedPlan positive (Buckets.row a k)) []).thenDo
    fun t => Buckets.buildRowsPlan (Buckets.row t)

-- Sketch: Substitute the membership and filter plans and the stable scatter.
theorem sidePlan_value (a : Vector (List (Fin (m + m))) L) (positive : Bool) :
    (sidePlan x a positive).value = side x a positive := by
  simp only [sidePlan, Charged.thenDo_value, RowMarks.tabulatePlan_value,
    directedPlan_value, Buckets.buildRowsPlan_value, side]

/-- Each side scans the supplied cut lists and the actual event table,
with a single scratch vector allocation. -/
-- Sketch: The emitted signed rows cannot be longer than the event rows.
theorem sidePlan_cost (a : Vector (List (Fin (m + m))) L) (positive : Bool) :
    (sidePlan x a positive).cost ≤ n + 2 * m + 8 * L + 4 * volume x + 12 * Buckets.size a := by
  let t := RowMarks.tabulatePlan x.cuts (fun k => directedPlan positive (Buckets.row a k)) []
  have ht := RowMarks.tabulatePlan_cost x.cuts
    (fun k => directedPlan positive (Buckets.row a k)) []
    (fun k => 8 * (Buckets.row a k).length) (fun k => directedPlan_cost positive (Buckets.row a k))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have hlen := cut_lengths_le x
  change t.cost ≤ n + m + 2 * L + (4 * (∑ k, (x.cuts k).length) +
    8 * Buckets.size a + L * 3) at ht
  have hscatter := Buckets.buildRowsPlan_cost (Buckets.row t.value)
  have hsize : ∑ k, (Buckets.row t.value k).length ≤ Buckets.size a := by
    apply Finset.sum_le_sum
    intro k _
    simp only [t, RowMarks.tabulatePlan_value, directedPlan_value, Buckets.row,
      RowMarks.get_tabulate, directed]
    exact List.length_filterMap_le ..
  change t.cost + (Buckets.buildRowsPlan (Buckets.row t.value)).cost ≤ _
  omega

/-- Construct the complete actual update schedule with charged scans. -/
def preparePlan : Charged (Plan n m L) :=
  (eventsPlan x).thenDo fun a =>
    (balancePlan x).thenDo fun b =>
      (sidePlan x a true).thenDo fun c =>
        (sidePlan x a false).thenDo fun d =>
          Charged.pay 2 ⟨a, b, c, d⟩

-- Sketch: The four represented row tables recover the shared schedule.
theorem preparePlan_value : (preparePlan x).value = prepare x := by
  simp only [preparePlan, Charged.thenDo_value, Charged.pay_value, eventsPlan_value,
    balancePlan_value, sidePlan_value, prepare]

/-- The complete update preparation has linear work in the base
index ranges and the supplied cut-incidence volume. -/
-- Sketch: Both sides use the same bounded event table.
theorem preparePlan_cost :
    (preparePlan x).cost ≤ 150 * (n + m + L + volume x + 1) := by
  have ha := eventsPlan_cost x
  have hb := balancePlan_cost x
  have hc := sidePlan_cost x (events x) true
  have hd := sidePlan_cost x (events x) false
  have hs := size_events_le x
  simp only [preparePlan, Charged.thenDo_cost, Charged.pay_cost, eventsPlan_value]
  omega

end BlockFlow.Impl.Point
