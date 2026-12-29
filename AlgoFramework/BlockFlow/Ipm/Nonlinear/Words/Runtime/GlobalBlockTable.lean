import BlockFlow.Ipm.Nonlinear.Words.Runtime.LocalBlock
import BlockFlow.Ipm.Nonlinear.Words.Runtime.IncidentWords
import Engine.SegmentView

/-! # Flat global storage of the selected-block tables
Member rows, column headers and incident payloads each have one
prefix end per block. The local incident row ends are concatenated
in exactly the header order, sharing the column-header offsets.
This stores one local prefix end per column and permits a selected
block to be extracted without reconstructing nested lists. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable
open Engine Engine.FixedGrid Engine.FixedGrid.Storage

abbrev MemberSegment := List Nat × List Members.Member
abbrev HeaderSegment := List Nat × List (Nat × Nat)
abbrev EndSegment := List Nat × List Nat
abbrev RowSegment := List Nat × List Incident.Row
abbrev Table := MemberSegment × HeaderSegment × List Nat × RowSegment
abbrev Input := Table × Nat
abbrev Local := List Members.Member × IncidentWords.Table

/-- Reference packing of an already selected-indexed collection of
source block rows. The physical selector consumes the flat fields. -/
def pack (rows : List LocalBlock.Data) : Table :=
  let ts := rows.map (fun d => IncidentWords.tableOf d.2)
  (Segments.encode (rows.map Prod.fst),Segments.encode (ts.map Prod.fst),
    (ts.map (fun t => t.2.1)).flatten,Segments.encode (ts.map (fun t => t.2.2)))

def members (x : Table) : MemberSegment := x.1

def headers (x : Table) : HeaderSegment := x.2.1

def ends (x : Table) : EndSegment := (x.2.1.1,x.2.2.1)

def payload (x : Table) : RowSegment := x.2.2.2

/-- Every slice is clamped to the available data by Segments.slice. -/
def output (x : Input) : Local :=
  (Segments.slice (members x.1) x.2,Segments.slice (headers x.1) x.2,
    Segments.slice (ends x.1) x.2,Segments.slice (payload x.1) x.2)

-- Each local prefix end corresponds to one and only one column
-- header. The two arrays therefore have identical block boundaries.
private theorem shared_ends (rows : List LocalBlock.Data) (b : Nat) :
    Segments.endsFrom b (rows.map fun d => (IncidentWords.tableOf d.2).1) =
      Segments.endsFrom b (rows.map fun d => (IncidentWords.tableOf d.2).2.1) := by
  induction rows generalizing b with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,Segments.endsFrom]
    have h : (IncidentWords.tableOf d.2).1.length=(IncidentWords.tableOf d.2).2.1.length := by
      simp [IncidentWords.tableOf]
    rw [h,ih]

theorem ends_pack (rows : List LocalBlock.Data) : ends (pack rows) =
    Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).2.1) := by
  apply Prod.ext
  · simpa [ends,pack,Segments.encode,List.map_map,Function.comp_def] using shared_ends rows 0
  · simp [ends,pack,Segments.encode,List.map_map,Function.comp_def]

-- The four primitive slices reproduce the exact original block and
-- the same local packed representation used by the incidence kernel.
theorem output_of (rows : List LocalBlock.Data) {i : Nat} (hi : i<rows.length) :
    output (pack rows,i) = (rows[i].1,IncidentWords.tableOf rows[i].2) := by
  unfold output
  rw [ends_pack]
  simp only [members,headers,payload,pack,List.map_map,Function.comp_def]
  have hm : i<(rows.map Prod.fst).length := by simpa using hi
  have hh : i<(rows.map fun d => (IncidentWords.tableOf d.2).1).length := by simpa using hi
  have he : i<(rows.map fun d => (IncidentWords.tableOf d.2).2.1).length := by simpa using hi
  have hp : i<(rows.map fun d => (IncidentWords.tableOf d.2).2.2).length := by simpa using hi
  change (Segments.slice (Segments.encode (rows.map Prod.fst)) i,
    Segments.slice (Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).1)) i,
    Segments.slice (Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).2.1)) i,
    Segments.slice (Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).2.2)) i)=_
  rw [Segments.slice_encode hm,Segments.slice_encode hh,Segments.slice_encode he,Segments.slice_encode hp]
  simp

theorem output_invalid (rows : List LocalBlock.Data) {i : Nat} (hi : rows.length ≤ i) :
    output (pack rows,i) = ([],[],[],[]) := by
  unfold output
  rw [ends_pack]
  simp only [members,headers,payload,pack,List.map_map,Function.comp_def]
  change (Segments.slice (Segments.encode (rows.map Prod.fst)) i,
    Segments.slice (Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).1)) i,
    Segments.slice (Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).2.1)) i,
    Segments.slice (Segments.encode (rows.map fun d => (IncidentWords.tableOf d.2).2.2)) i)=_
  rw [Segments.slice_invalid _ (by simpa using hi),Segments.slice_invalid _ (by simpa using hi),
    Segments.slice_invalid _ (by simpa using hi),Segments.slice_invalid _ (by simpa using hi)]

end BlockFlow.Ipm.Nonlinear.Words.Runtime.GlobalBlockTable
