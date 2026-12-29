import Engine.SegmentCount
import Engine.MappedObservation
import MachineKit.SumGrowth
import MachineKit.InputViews
import MachineKit.Growth

/-! Variable-sized collections can be read through an indexed view. The
outer shape is represented by one row endpoint per element, and only the
requested entries of the payload need to be read. -/
attribute [source_canonical] Engine.Segments.canonical_total
attribute [source_observation] Engine.Segments.fold_decode
attribute [source_domain] Engine.Segments.domain
attribute [source_observation] Engine.Observation.row_map Engine.Observation.flat_length
  Engine.Observation.mapped_value Engine.Observation.mapped_default Engine.Observation.collect
  List.length_map
attribute [source_observation] Engine.Segments.decode_length Engine.Segments.decode_row_items
  Engine.Segments.decode_getD_row_items Engine.IndexView.length_items
  Engine.Segments.rowView_getElem?_getD Engine.Segments.rowView_getD
  Engine.Segments.rowView_length
attribute [source_observation] Engine.Segments.flatten_decode_length
attribute [source_size] List.length_set Engine.Segments.fold_rowLengths
  Engine.Segments.fold_indexed_lengths
attribute [source_size] Engine.Segments.slice_lengths Engine.Segments.decode_rowLength
attribute [source_size] Engine.Segments.rowLength_encode Engine.Segments.encode_count
  Engine.Segments.endsFrom_length Engine.Segments.decode_encode
  Engine.Segments.encode_length Engine.Segments.rowView_length Engine.IndexView.length_items
attribute [source_size] Engine.RangeWork.add Engine.RangeWork.scale
  Engine.RangeWork.scaleRight Engine.RangeWork.constant Engine.Segments.total_rowLengths_length
  Engine.Segments.sum_indexed_lengths
attribute [charge_atom] Engine.Segments.rowLength

namespace MachineKit.Control.Growth
open Engine

instance rowLength {X A : Type} [Formalgo.Code X Nat] (z : X → List Nat × List A)
    (i : X → Nat) [Growth fun x => (z x).2.length] :
    Growth (fun x => Segments.rowLength (z x) (i x)) :=
  of_le (g := fun x => (z x).2.length) (fun _ => Segments.rowLength_le_payload _ _)

end MachineKit.Control.Growth
