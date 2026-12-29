import Engine.Library.IndexedSortCSR

/-! The sparse sorting charge and output size in terms of the actual
record count, public row dimensions and compound-key bit width. -/
namespace Engine.Library.IndexedSortCSR
open Engine Engine.Library

theorem payload_length_le (x : Input) : (output x).2.length ≤ len x := by
  have h := FlatRuns.output_length_le (rankInput x)
  simpa [output, FlatRuns.CSR.output, Segments.pack, FlatRuns.CSR.counted,
    FlatRuns.CSR.payload, csrInput, rekeys, ranked, rankInput, keys, FlatRuns.len] using h

theorem work_eq (x : Input) :
    work x = ((bound x).log2+1)*(5*len x+18)+25*len x+2*x.1+61 := by
  unfold work FlatRuns.work Compression.work Radix.work Radix.bits FlatRuns.len
    rankInput keys
  simp only [List.length_map,List.length_range]
  omega

end Engine.Library.IndexedSortCSR
