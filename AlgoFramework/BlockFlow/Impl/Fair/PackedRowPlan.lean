import BlockFlow.Impl.Fair.ProviderData
import BlockFlow.Impl.Fair.PackedPairWork
import BlockFlow.Impl.Fair.RowPlan
import Engine.Library.FiberPlan

/-!
# Complete charged packed auxiliary preparation

Construct the stored endpoints, both incidence tables, and fixed
crossing-edge rows once per parent. The resulting pair of arrays
agrees with the concrete hierarchy providers' prepared data.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.IncidentPack BlockFlow.Gen.CutCoords
open BlockFlow.Impl.PackedGraph BlockFlow.Approx.Level Finset

variable {n m a k l : ℕ} {V : Type}

/-- Prepare both indexed incidence tables by charged singleton scatters. -/
def incidencePlan (G : Digraph n m) : Charged (Incidence G) :=
  let tail := Fibers.rowsPlan G.tail
  let head := Fibers.rowsPlan G.head
  ⟨⟨tail.value, head.value, Fibers.rowsPlan_value G.tail, Fibers.rowsPlan_value G.head⟩,
    tail.cost + head.cost + 1⟩

/-- The incidence data match the already verified semantic scatter. -/
-- Sketch: Substitute both charged scatter values.
theorem incidencePlan_value (G : Digraph n m) :
    (incidencePlan G).value = Incidence.make G := by
  simp only [incidencePlan, Fibers.rowsPlan_value, Incidence.make]

/-- The two singleton scatters each traverse m edges into n buckets. -/
-- Sketch: Add both actual scatter cost formulas.
theorem incidencePlan_cost (G : Digraph n m) :
    (incidencePlan G).cost = 2 * n + 14 * m + 1 := by
  simp only [incidencePlan, Fibers.rowsPlan_cost]
  omega

/-- Build the packed auxiliary endpoints and sparse row data together,
retaining their recorded local integer and storage work. -/
def packedProviderDataPlan (d : Data V n m a k l) :
    Charged (Euler.Input (k + 3) (l + (k + (k + k))) ×
      RowData (k + 3) (l + (k + (k + k))) d.rowCount) :=
  (packedAuxPlan d).thenDo fun x =>
    let G := storedGraph x
    (incidencePlan G).thenDo fun inc =>
      (rowDataPlan G inc d.rows).thenDo fun rows =>
        Charged.pay 1 (x, rows)

/-- The charged data plan represents the existing provider input. -/
-- Sketch: Substitute the charged incidence and row values.
theorem packedProviderDataPlan_value (d : Data V n m a k l) :
    (packedProviderDataPlan d).value = ((packedAuxPlan d).value, packedRowData d) := by
  simp only [packedProviderDataPlan, Charged.thenDo_value, Charged.pay_value,
    incidencePlan_value, rowDataPlan_value, packedRowData]

/-- An explicit local setup budget in terms of the actual incidence
and vertex visits, including all indexed allocations and record creation. -/
-- Sketch: Add endpoint preparation, incidence scatter and row passes.
theorem packedProviderDataPlan_cost (d : Data V n m a k l) :
    let N := k + 3
    let M := l + (k + (k + k))
    let G := storedGraph (packedAuxPlan d).value
    let data := packedRowData d
    (packedProviderDataPlan d).cost ≤ 3 * N + 23 * M + 5 * d.rowCount + 4 +
      7 * data.vertexSize + 4 * data.incidenceVisits (Incidence.make G) := by
  let G := storedGraph (packedAuxPlan d).value
  have hA := packedAuxPlan_cost d
  have hI := incidencePlan_cost G
  have hR := rowDataPlan_cost G (Incidence.make G) d.rows
  simp only [packedProviderDataPlan, Charged.thenDo_cost, Charged.pay_cost,
    incidencePlan_value]
  change (packedAuxPlan d).cost + ((incidencePlan G).cost +
    ((rowDataPlan G (Incidence.make G) d.rows).cost + 1)) ≤
    3 * (k + 3) + 23 * (l + (k + (k + k))) + 5 * d.rowCount + 4 +
      7 * (packedRowData d).vertexSize + 4 * (packedRowData d).incidenceVisits (Incidence.make G)
  change (rowDataPlan G (Incidence.make G) d.rows).cost ≤
    (k + 3) + 5 * d.rowCount + 1 + 7 * (packedRowData d).vertexSize +
      4 * (packedRowData d).incidenceVisits (Incidence.make G) at hR
  omega

/-- With the hierarchy overlap, the complete charged setup is
linear in the packed size times the common logarithmic factor. -/
-- Sketch: The packed representation bounds row count, vertex
-- incidences and scanned endpoint entries by its sparse overlap.
theorem packedProviderDataPlan_sparse_cost {G : Digraph n m} {A : Finset (Fin n)}
    {d : Data V n m a k l} {p : IncidentPack G A k l} {P : Fin n → ℕ}
    {c : Fin m → V} {cuts : List (Finset (Fin n))} {L : ℕ}
    (h : Rep p d P c cuts L) (B : ℕ) (hL : L ≤ levelCountBound B) :
    (packedProviderDataPlan d).cost ≤ 128 * logCount B *
      (k + 3 + (l + (k + (k + k))) + 1) := by
  let N := k + 3
  let M := l + (k + (k + k))
  let J := logCount B
  let X := storedGraph (packedAuxPlan d).value
  let rows := packedRowData d
  have hJ : 1 ≤ J := logCount_pos B
  have hR : L + 1 ≤ 5 * J := by unfold levelCountBound at hL; omega
  have hrep := packedRowData_rep h
  have hc := h.family.overlap.length_le h.family.nonempty
  rw [d.cuts_length] at hc
  change d.rowCount ≤ (L + 1) * N at hc
  have hc' := hc.trans (Nat.mul_le_mul_right N hR)
  have hv := (hrep.vertexSize_le h.family.overlap).trans (Nat.mul_le_mul_right N hR)
  have hi := (hrep.incidenceVisits_le h.family.overlap (Incidence.make X)).trans
    (Nat.mul_le_mul_right M (show 2 * (L + 1) ≤ 10 * J by omega))
  change rows.vertexSize ≤ 5 * J * N at hv
  change rows.incidenceVisits (Incidence.make X) ≤ 10 * J * M at hi
  have hb := packedProviderDataPlan_cost d
  change (packedProviderDataPlan d).cost ≤ 3 * N + 23 * M + 5 * d.rowCount + 4 +
    7 * rows.vertexSize + 4 * rows.incidenceVisits (Incidence.make X) at hb
  have hn : N ≤ J * N := by simpa using Nat.mul_le_mul_right N hJ
  have hm : M ≤ J * M := by simpa using Nat.mul_le_mul_right M hJ
  change (packedProviderDataPlan d).cost ≤ 128 * J * (N + M + 1)
  rw [show 128 * J * (N + M + 1) = 128 * (J * N) + 128 * (J * M) + 128 * J by ring]
  simp only [Nat.mul_assoc] at hc' hv hi
  omega

end BlockFlow.Impl.Fair
