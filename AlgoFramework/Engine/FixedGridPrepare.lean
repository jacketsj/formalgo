import Engine.FixedGridAssemble
import Engine.FixedGridPackForest

/-!
# Static arithmetic and sampling tables from a common sparse input

Assemble the heap descriptors first, then reuse the root cells as
the arithmetic column totals. Only one copy of each total is kept
alongside the immutable offset term. Block offsets are obtained by
an independent length scan.
-/

namespace Engine.FixedGrid.Storage.Prepare

open Engine.NaturalMassTree

/-- A column count is implicit in the length of the offset vector. -/
abbrev Columns := SamplerTables × List Parts
abbrev Rows := (List Nat × List Entry) × List Assemble.Meta
abbrev Input := (PackForest.Raw × List Parts) × Rows

/-- Select one descriptor before performing the indexed heap read. -/
def pick (x : Columns × Nat) : ColumnSpan × List Nat × Parts :=
  (columnSpan x.1.1 x.2, x.1.1.2.2, read x.1.2 x.2)

def cell (x : ColumnSpan × List Nat × Parts) : Column :=
  (x.2.2, Forest.readAt (x.2.1, x.1.2.2.1, 2 * x.1.2.2.2.2) 1)

def column (x : Columns) (i : Nat) : Column := cell (pick (x, i))

def data (x : Columns) : List Column × SamplerTables :=
  (Coordinates.tabulate x.2.length (column x), x.1)

/-- Thread the original forest through the entire fill. -/
def dataPlan : Algorithm data :=
  (Algorithm.appendEntries (fun x : Columns => x.2.length) column
    ((Algorithm.act pick).map cell)).map (fun x => (x.2, x.1.1))

-- Sketch: The nested calls all have constant cost. Each indexed
-- fill reads one offset, one descriptor and one root.
theorem data_cost (x : Columns) : dataPlan.cost x = 8 * x.2.length + 5 := by
  change x.2.length + 1 +
    (((List.range x.2.length).map (fun _ => (7 : Nat))).sum + 3) + 1 = _
  rw [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id]
  omega

def join (x : (List Column × SamplerTables) × Rows) : Assemble.Raw × SamplerTables :=
  ((x.2.1, x.2.2, x.1.1), x.1.2)

def build (x : Input) : Static × SamplerTables :=
  let y := data (PackForest.build x.1.1, x.1.2)
  (Assemble.build (x.2.1, x.2.2, y.1), y.2)

def plan : Algorithm build :=
  (((PackForest.plan.first (List Parts)).thenDo dataPlan).first Rows).thenDo
    ((Assemble.plan.first SamplerTables).prepare join)

def work (x : Input) :=
  8 * x.1.1.1.1.length + x.1.1.2.1.1.length + 8 * x.1.2.length + 8 * x.2.1.1.length + 27

-- Sketch: Add the three passes and the cost of the one rearrangement.
theorem plan_cost (x : Input) : plan.cost x = work x := by
  let y := (PackForest.build x.1.1, x.1.2)
  change PackForest.plan.cost x.1.1 + dataPlan.cost y +
    (1 + Assemble.plan.cost (x.2.1, x.2.2, (data y).1)) = _
  rw [PackForest.plan_cost, data_cost, Assemble.plan_cost]
  simp only [y, work]
  omega

-- Sketch: Apply exact plan correctness to raw sparse arrays.
theorem solves : plan.kernel.Solves (fun x y => build x = y) work :=
  (plan.solves fun _ => rfl).bound fun x => (plan_cost x).le

end Engine.FixedGrid.Storage.Prepare
