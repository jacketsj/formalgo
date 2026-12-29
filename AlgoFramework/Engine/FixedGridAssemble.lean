import Engine.FixedGridStorage
import Engine.SegmentPackingBounds

/-!
# Assemble the sparse block table from row lengths

Only the cumulative offset scan and the fixed-size header fill are
needed. The flat coefficient payload and column records pass through
unchanged. Empty rows consume one header and no coefficient cells.
-/

namespace Engine.FixedGrid.Storage.Assemble

/-- Coordinate and the two immutable scalar fields of a block. -/
abbrev Meta := Nat × Parts × Parts

/-- Row lengths, flat coefficients, block metadata, column records. -/
abbrev Raw := (List Nat × List Entry) × List Meta × List Column

/-- Paired prefix ends and block metadata for the header pass. -/
abbrev Frame := List Nat × List Meta

def header (x : Frame) (i : Nat) : Block :=
  let a := read x.2 i
  let lo := if i = 0 then 0 else read x.1 (i - 1)
  (a.1, lo, read x.1 i - lo, a.2)

/-- Expose only the prefix ends and metadata to the fill. -/
def separate (x : Raw) : Frame × List Entry × List Column :=
  ((x.1.1, x.2.1), x.1.2, x.2.2)

def build (x : Raw) : Static :=
  let y := separate (Segments.pack x.1, x.2)
  (Coordinates.tabulate y.1.1.length (header y.1), y.2)

/-- One scan and one pass over the block headers. -/
def plan : Algorithm build :=
  ((Segments.packPlan Entry).first (List Meta × List Column)).thenDo
    (((Algorithm.tabulate (fun y : Frame => y.1.length) header
      (Algorithm.act (fun t : Frame × Nat => header t.1 t.2))).first (List Entry × List Column)).prepare separate)

-- Sketch: The prefix scan produces exactly one end per input row.
-- The indexed pass has a constant charge for each emitted record.
theorem plan_cost (x : Raw) : plan.cost x = 8 * x.1.1.length + 9 := by
  change (Segments.packPlan Entry).cost x.1 +
    (1 + (((List.range (Segments.prefixEnds 0 x.1.1).length).map
      (fun _ => (1 + 5 : Nat))).sum + (Segments.prefixEnds 0 x.1.1).length + 5)) = _
  rw [Segments.packPlan_cost, Segments.prefixEnds_length, List.map_const', List.sum_replicate, List.length_range,
    nsmul_eq_mul, Nat.cast_id]
  omega

-- Sketch: The plan records the stated layout on every raw input.
theorem solves : plan.kernel.Solves (fun x y => build x = y) (fun x => 8 * x.1.1.length + 9) :=
  (plan.solves fun _ => rfl).bound fun x => (plan_cost x).le

end Engine.FixedGrid.Storage.Assemble
