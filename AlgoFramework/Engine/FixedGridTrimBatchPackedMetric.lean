import Engine.FixedGridTrimBatchPacked
import Engine.FixedGridTrimBatchCost
import Engine.WordMetric

/-! Replacing lengths with their cumulative ends can only increase the
maximum encoded word, and the encoded length is unchanged. Thus a word
metric bound on the segmented view already bounds the packing input. -/

namespace Engine.FixedGridTrim.Batch

open Formalgo Formalgo.Lib.IR MachineKit.Control

theorem packedInput_metric_le (x : Input) : inputMetric x ≤ inputMetric (packInput x) := by
  let cap := inputMetric (packInput x)
  apply WordMetric.metric_le
  · have h := WordMetric.fits_metric (packInput x)
    change WordMetric.Fits cap (packInput x) at h
    simp only [packInput, Segments.pack, WordMetric.prod_iff] at h
    rcases h with ⟨hS,hnb,hloads,hrows,hEnds,hPayload⟩
    have he := (WordMetric.list_iff cap _).mp hEnds
    apply WordMetric.prod hS
    apply WordMetric.prod hnb
    apply WordMetric.prod hloads
    apply WordMetric.prod hrows
    apply WordMetric.prod _ hPayload
    apply WordMetric.list (by simpa using he.1)
    intro n hn
    apply WordMetric.nat
    exact Segments.lengths_le_of_ends_le 0 cap _
      (fun e hmem => (WordMetric.nat_iff _ _).mp (he.2 e hmem)) n hn
  · have h := length_le_inputMetric (packInput x)
    change (words (packInput x)).length ≤ cap at h
    rw [words_length] at h
    change (words x).length ≤ cap
    rw [words_length]
    simpa [packInput, Segments.pack] using h

end Engine.FixedGridTrim.Batch
