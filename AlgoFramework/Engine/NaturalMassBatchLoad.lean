import Engine.EmitRows
import Engine.NaturalMassSliceLoad
import Engine.SegmentPackingBounds

/-!
# Batch loading integer mass trees from variable-length weight rows

Scan lengths once to find the rows. Each loader receives only its own
weight slice. Bound the height by the caller's depth limit and the
allocation by the row length, including on malformed metadata.
-/

namespace Engine.NaturalMassTree.BatchLoad

/-- Lengths and weights, local heights and capacities, height limit
and destination size. After packing the lengths become end offsets. -/
abbrev Input := (List Nat × List Nat) × List (Nat × Nat) × Nat × Nat

def start (x : Input) (i : Nat) :=
  if i = 0 then 0 else x.1.1.getD (i - 1) 0

def width (x : Input) (i : Nat) :=
  min (x.1.1.getD i 0 - start x i) (x.1.2.length - start x i)

def weight (x : Input) (i j : Nat) :=
  if j < width x i then x.1.2.getD (start x i + j) 0 else 0

theorem width_eq (x : Input) : width x = Segments.rowLength x.1 := by
  funext i
  simp only [width, start, Segments.rowLength, Segments.size, Segments.start,
    Segments.stop, List.getD_eq_getElem?_getD]

def dims (x : Input) (i : Nat) : Nat × Nat :=
  let d := x.2.1.getD i (0, 0)
  (min x.2.2.1 d.1, min (2 * width x i + 1) d.2)

def weights (x : Input) (i : Nat) :=
  (List.range (width x i)).map (weight x i)

def arg (x : Input) (i : Nat) : LoadInput :=
  ((dims x i).1, (dims x i).2, weights x i)

def row (x : Input) (i : Nat) := load (arg x i)

def view (x : Input) (i : Nat) : SliceLoad.Input :=
  ((dims x i).1, (dims x i).2, x.1.2, start x i, width x i)

def rowPlan : Algorithm (fun z : Input × Nat => row z.1 z.2) :=
  SliceLoad.plan.prepare (fun z : Input × Nat => view z.1 z.2)

def count (x : Input) := x.1.1.length
def cells (x : Input) := x.2.2.2
def pack (x : Input) : Input := (Segments.pack x.1, x.2)

def build (x : Input) := EmitRows.build count cells row (pack x)

def plan : Algorithm build :=
  ((Segments.packPlan Nat).first (List (Nat × Nat) × Nat × Nat)).thenDo
    (EmitRows.plan count cells row rowPlan)

-- Sketch: Charge for loading and copying a heap. A
-- one-leaf zero heap also fits the constant term.
theorem fee_le (x : Input) (i : Nat) :
    EmitRows.fee row rowPlan x i + 3 ≤ width x i * (2 * (x.2.2.1 + 1) + 33) + 30 := by
  have hl := SliceLoad.cost (view x i)
  change SliceLoad.plan.cost _ = 2 * (dims x i).2 + 5 +
    width x i * (2 * ((dims x i).1 + 1) + 10) at hl
  have h₁ : (dims x i).1 ≤ x.2.2.1 := Nat.min_le_left _ _
  have h₂ : (dims x i).2 ≤ 2 * width x i + 1 := Nat.min_le_left _ _
  have hm := Nat.mul_le_mul_left (width x i)
    (show 2 * ((dims x i).1 + 1) + 10 ≤ 2 * (x.2.2.1 + 1) + 10 by omega)
  have hr : (row x i).length = 2 * (dims x i).2 := load_length _
  change 1 + (1 + SliceLoad.plan.cost (view x i)) + ((row x i).length * 4 + 4) + 3 ≤ _
  simp only [Nat.mul_add] at hl hm ⊢
  omega

def work (x : Input) :=
  cells x + x.1.2.length * (2 * (x.2.2.1 + 1) + 33) + 31 * count x + 9

-- Sketch: The prefix scan prevents visits to overlapping weight
-- slices, even for an arbitrary table of lengths.
theorem cost_le (x : Input) : plan.cost x ≤ work x := by
  let y := pack x
  let K := 2 * (x.2.2.1 + 1) + 33
  have aux (is : List Nat) :
      (is.map (fun i => EmitRows.fee row rowPlan y i + 3)).sum ≤
        (is.map (width y)).sum * K + 30 * is.length := by
    induction is with
    | nil => simp
    | cons j is ih =>
      have h : EmitRows.fee row rowPlan y j + 3 ≤ width y j * K + 30 := fee_le _ _
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      omega
  have hv : ((List.range (count y)).map (width y)).sum ≤ x.1.2.length := by
    rw [width_eq]
    exact Segments.pack_visits_le x.1 _
  have ht := (aux (List.range (count y))).trans (Nat.add_le_add
    (Nat.mul_le_mul_right K hv) le_rfl)
  have he : count y = count x := Segments.prefixEnds_length _ _
  rw [List.length_range] at ht
  change (Segments.packPlan Nat).cost x.1 + (EmitRows.plan count cells row rowPlan).cost y ≤ _
  rw [Segments.packPlan_cost, EmitRows.plan_cost]
  change count x + 3 + (cells x + 2 + (_ + 3) + 1) ≤
    cells x + x.1.2.length * K + 31 * count x + 9
  omega

theorem solves : plan.kernel.Solves (fun x y => y = build x) work :=
  plan.correct.bound cost_le

end Engine.NaturalMassTree.BatchLoad
