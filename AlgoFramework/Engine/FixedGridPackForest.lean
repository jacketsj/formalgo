import Engine.FixedGridSampler
import Engine.SegmentPackingBounds

/-!
# Packing compact column heaps into shared sampler storage

The two length tables describe the key and heap segments of each
column. Both arrays are scanned once. The immutable column metadata
records the height and padded size used by the heap loader.
-/

namespace Engine.FixedGrid.Storage.PackForest

/-- Each column has key and heap lengths, plus height and padded count. -/
abbrev Raw := (List Nat × List Nat) × (List Nat × List Nat) × List (Nat × Nat)

abbrev Frame := List Nat × List Nat × List (Nat × Nat)

def start (xs : List Nat) (i : Nat) := if i = 0 then 0 else read xs (i - 1)

def span (x : Frame) (i : Nat) : ColumnSpan :=
  let lo := start x.1 i
  (lo, read x.1 i - lo, start x.2.1 i, read x.2.2 i)

/-- The two payloads survive the header fill unchanged. -/
def separate (x : Raw) : Frame × List Nat × List Nat :=
  ((x.1.1, x.2.1.1, x.2.2), x.1.2, x.2.1.2)

def pack (x : Raw) : Raw := (Segments.pack x.1, Segments.pack x.2.1, x.2.2)

def build (x : Raw) : SamplerTables :=
  let y := separate (pack x)
  (Coordinates.tabulate y.1.1.length (span y.1), y.2)

def packPlan : Algorithm pack :=
  ((Segments.packPlan Nat).first ((List Nat × List Nat) × List (Nat × Nat))).thenDo
    (((Segments.packPlan Nat).first (List (Nat × Nat))).second (List Nat × List Nat))

def plan : Algorithm build :=
  packPlan.thenDo (((Algorithm.tabulate (fun y : Frame => y.1.length) span
    (Algorithm.act (fun t : Frame × Nat => span t.1 t.2))).first
    (List Nat × List Nat)).prepare separate)

-- Sketch: Count both scans, then fill one descriptor per key row.
theorem plan_cost (x : Raw) :
    plan.cost x = 8 * x.1.1.length + x.2.1.1.length + 12 := by
  change ((Segments.packPlan Nat).cost x.1 + (Segments.packPlan Nat).cost x.2.1) +
    (1 + (((List.range (Segments.prefixEnds 0 x.1.1).length).map
      (fun _ => (1 + 5 : Nat))).sum + (Segments.prefixEnds 0 x.1.1).length + 5)) = _
  rw [Segments.packPlan_cost, Segments.packPlan_cost, Segments.prefixEnds_length,
    List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul, Nat.cast_id]
  omega

-- Sketch: Construction is total on arbitrary length tables.
theorem solves : plan.kernel.Solves (fun x y => build x = y)
    (fun x => 8 * x.1.1.length + x.2.1.1.length + 12) :=
  (plan.solves fun _ => rfl).bound fun x => (plan_cost x).le

end Engine.FixedGrid.Storage.PackForest
