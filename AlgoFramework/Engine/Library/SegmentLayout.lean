import Engine.Library.PrependSegmentExact

/-! # Convert between cumulative ends and start-length segments

Both directions retain the payload in place. Only the row header
array is allocated and filled. Row counts include empty rows.
-/

namespace Engine.Library.SegmentLayout
open Engine MachineKit.Control PrependSegment

abbrev CSR := List Nat × List Nat

def last (t : Table) (i : Nat) : Nat :=
  let h := Coordinates.read t.2.2 i
  h.1 + h.2

def csr (t : Table) : CSR := ((List.range t.2.1).map (last t),t.1)

def csrPlan : Algorithm csr :=
  (Algorithm.fillRows (fun t : Table => t.2.1) last).map (fun z => (z.2,z.1.1))

def entry (x : CSR) (i : Nat) : Nat × Nat :=
  let start := if i = 0 then 0 else Coordinates.read x.1 (i-1)
  (start,Coordinates.read x.1 i-start)

def unpack (x : CSR) : Table :=
  (x.2,x.1.length,(List.range x.1.length).map (entry x))

def unpackPlan : Algorithm unpack :=
  (Algorithm.fillRows (fun x : CSR => x.1.length) entry).map
    (fun z => (z.1.2,z.1.1.length,z.2))

theorem csr_price (t : Table) : csrPlan.cost t = 3*t.2.1+5 := by
  change t.2.1+1+(2*t.2.1+3)+1 = _
  omega

theorem unpack_price (x : CSR) : unpackPlan.cost x = 3*x.1.length+5 := by
  change x.1.length+1+(2*x.1.length+3)+1 = _
  omega

end Engine.Library.SegmentLayout
