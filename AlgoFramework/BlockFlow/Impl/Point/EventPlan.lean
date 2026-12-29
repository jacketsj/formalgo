import BlockFlow.Impl.Point.Events
import Engine.Library.ListPlan
import Engine.Library.RowMarksPlan
import Engine.Library.SparseScatterPlan

/-!
# Charged split-graph event construction

The event preparation visits the actual incidence lists of each
listed original vertex, and two half-edges per midpoint. A marked
row scan is followed by two sparse transpositions. The work bound
uses the supplied lists, including repeated or malformed entries.
-/

namespace BlockFlow.Impl.Point

open Engine Engine.Library

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- At an original endpoint, test the two incidences and emit at
most two half-edge keys. -/
def incidentKey (v : Fin n) (e : Fin m) : Charged (List (Fin (m + m))) :=
  Charged.pay 6 ((if x.tail e = v then [Fin.castAdd m e] else []) ++
    (if x.head e = v then [Fin.natAdd m e] else []))

-- Sketch: Both tests emit at most one key.
theorem incidentKey_length (v : Fin n) (e : Fin m) :
    (incidentKey x v e).value.length ≤ 2 := by
  unfold incidentKey
  rw [Charged.pay_value, List.length_append]
  split <;> split <;> simp

/-- Enumerate half-edge keys with a charged scan of the actual
incidence list, or emit the two midpoint keys directly. -/
def incidentPlan (u : Fin (n + m)) : Charged (List (Fin (m + m))) :=
  if h : u.val < n then
    (flatMapPlan (incidentKey x ⟨u.val, h⟩) (x.inc ⟨u.val, h⟩)).thenDo
      (Charged.pay 3)
  else
    let e : Fin m := ⟨u.val - n, by omega⟩
    Charged.pay 5 [Fin.castAdd m e, Fin.natAdd m e]

/-- Erase the half-edge enumeration's local charges. -/
-- Sketch: The original-vertex case is the same flatMap.
theorem incidentPlan_value (u : Fin (n + m)) :
    (incidentPlan x u).value = incident x u := by
  unfold incidentPlan incident
  split
  · simp [flatMapPlan_value, incidentKey]
  · rfl

/-- The actual loop cost is linear in the visited incidences. -/
-- Sketch: Each input incidence has two tests and at most two
-- output cells, then the vertex charges its dispatch.
theorem incidentPlan_cost (u : Fin (n + m)) :
    (incidentPlan x u).cost ≤ 16 * ((vinc x u).length + 2) := by
  refine Fin.addCases ?_ ?_ u
  · intro v
    simp only [incidentPlan, Fin.val_castAdd, dif_pos v.isLt, Fin.eta,
      Charged.thenDo_cost, Charged.pay_cost, vinc, Fin.addCases_left]
    have hh := flatMapPlan_cost_le (incidentKey x v) (x.inc v) (fun _ => 12)
      (fun e => by have h := incidentKey_length x v e
                   change 6 + 2 * (incidentKey x v e).value.length + 2 ≤ 12
                   omega)
    simp at hh
    omega
  · intro e
    have h : ¬n + e.val < n := by omega
    simp [incidentPlan, h, vinc]

/-- Complete one marked event row: enumerate the actual candidate
half-edges, then test the two endpoint bits at each supplied key. -/
def scanPlan (k : Fin L) (mark : Fin (n + m) → Bool) :
    Charged (List (Fin (m + m))) :=
  (flatMapPlan (incidentPlan x) (x.cuts k)).thenDo
    (filterPlan (fun e => Charged.pay 5 (crosses x mark e)))

-- Sketch: Substitute both charged list traversal values.
theorem scanPlan_value (k : Fin L) (mark : Fin (n + m) → Bool) :
    (scanPlan x k mark).value = scan x k mark := by
  simp only [scanPlan, Charged.thenDo_value, flatMapPlan_value, incidentPlan_value,
    filterPlan_value, Charged.pay_value, scan]

/-- The marked scan pays for the expanded candidate list as well
as the original incidence walk. -/
-- Sketch: The candidate list has length at most twice the row
-- volume, independently of membership bits.
theorem scanPlan_cost (k : Fin L) (mark : Fin (n + m) → Bool) :
    (scanPlan x k mark).cost ≤
      38 * ((x.cuts k).map fun u => (vinc x u).length + 2).sum := by
  let r := ((x.cuts k).map fun u => (vinc x u).length + 2).sum
  let a := flatMapPlan (incidentPlan x) (x.cuts k)
  have ha := flatMapPlan_cost_le (incidentPlan x) (x.cuts k)
    (fun u => 22 * ((vinc x u).length + 2)) (fun u => by
      have h₁ := incidentPlan_cost x u
      have h₂ := length_incident_le x u
      rw [← incidentPlan_value] at h₂
      omega)
  have hl : a.value.length ≤ 2 * r := by
    simp only [a, flatMapPlan_value, incidentPlan_value, r]
    exact length_candidates_le x _
  have hf := filterPlan_cost_le (fun e => Charged.pay 5 (crosses x mark e)) a.value 5
    (fun _ => le_rfl)
  rw [List.sum_map_mul_left] at ha
  change a.cost ≤ 22 * r at ha
  change a.cost + (filterPlan (fun e => Charged.pay 5 (crosses x mark e)) a.value).cost ≤ 38 * r
  omega

/-- Mark all supplied rows using a single shared scratch array. -/
def rawPlan : Charged (Vector (List (Fin (m + m))) L) :=
  RowMarks.tabulatePlan x.cuts (scanPlan x) []

-- Sketch: Substitute the checked scan values in the shared scratch fold.
theorem rawPlan_value : (rawPlan x).value = raw x := by
  simp only [rawPlan, RowMarks.tabulatePlan_value, scanPlan_value, raw]

/-- Charge the actual row paint, candidate scan and local row writes. -/
-- Sketch: Each mark-list length is at most the corresponding
-- row-volume summand.
theorem rawPlan_cost : (rawPlan x).cost ≤ n + m + 5 * L + 42 * volume x := by
  let r := fun k : Fin L => ((x.cuts k).map fun u => (vinc x u).length + 2).sum
  have hb := RowMarks.tabulatePlan_cost x.cuts (scanPlan x) []
    (fun k => 38 * r k) (scanPlan_cost x)
  have hc : ∀ k : Fin L, (x.cuts k).length ≤ r k := by
    intro k
    dsimp [r]
    induction x.cuts k with
    | nil => simp
    | cons u us ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have hs : ∑ k : Fin L, (4 * (x.cuts k).length + 38 * r k + 3) ≤
      ∑ k : Fin L, (42 * r k + 3) := Finset.sum_le_sum fun k _ => by
    have := hc k
    omega
  have ht : (∑ k : Fin L, (42 * r k + 3)) = 42 * volume x + L * 3 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [ht] at hs
  change (rawPlan x).cost ≤ n + m + 2 * L + _ at hb
  omega

/-- Sort and deduplicate the actual event records by two metered
sparse transpositions of their row and half-edge indices. -/
def eventsPlan : Charged (Vector (List (Fin (m + m))) L) :=
  (rawPlan x).thenDo fun a =>
    (Buckets.transposePlan (Buckets.row a)).thenDo fun b =>
      Buckets.transposePlan (Buckets.row b)

-- Sketch: The two charged transposes agree with the same ordered rows.
theorem eventsPlan_value : (eventsPlan x).value = events x := by
  simp only [eventsPlan, Charged.thenDo_value, Buckets.transposePlan_value,
    rawPlan_value, events, Buckets.ordered]

/-- The total event preparation is linear in the two index ranges
and input incidence volume. -/
-- Sketch: Each transpose decreases the number of records, so
-- both scatter bounds use the original candidate volume.
theorem eventsPlan_cost : (eventsPlan x).cost ≤ n + 9 * m + 9 * L + 66 * volume x := by
  have ha := rawPlan_cost x
  have hl := size_raw_le x
  have ht := Buckets.size_transpose_le (Buckets.row (raw x))
  have h₁ := Buckets.transposePlan_cost (Buckets.row (raw x))
  have h₂ := Buckets.transposePlan_cost
    (Buckets.row (Buckets.transpose (Buckets.row (raw x))))
  simp only [eventsPlan, Charged.thenDo_cost, rawPlan_value,
    Buckets.transposePlan_value]
  change Buckets.size (Buckets.transpose (Buckets.row (raw x))) ≤ Buckets.size (raw x) at ht
  change _ ≤ m + m + 3 * L + 6 * Buckets.size (raw x) at h₁
  change _ ≤ L + 3 * (m + m) +
    6 * Buckets.size (Buckets.transpose (Buckets.row (raw x))) at h₂
  omega

end BlockFlow.Impl.Point
