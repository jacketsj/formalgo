import BlockFlow.Impl.Fair.BoxWords
import BlockFlow.Impl.Finite.RationalService
import Engine.WordMetricRows
import Engine.RationalOrientedBoxWord

/-!
# Word size and total running time of interval optimization
-/

namespace BlockFlow.Impl.Fair.BoxWords
open Engine Engine.RationalWords Engine.RationalWords.OrientedBox BlockFlow.Spec
open Formalgo Formalgo.Lib.IR MachineKit.Control BlockFlow.Gen
open BlockFlow.Impl.Finite.RationalService

variable {n m w : ℕ} (G : Digraph n m) (u : BoxData ℚ m) (p : Fin n → ℚ)

-- Sketch: Two indices and two rational triples per interval,
-- three words per potential and two array length headers.
theorem code_length :
    (Code.encode (Value := Nat) (input G u p)).length = m * 8 + 1 + (n * 3 + 1) := by
  change (Code.encode (Value := Nat) (input G u p).1 ++
    Code.encode (Value := Nat) (input G u p).2).length = _
  rw [List.length_append, WordMetric.listLength _ (k := 8) (fun _ => rfl),
    WordMetric.listLength _ (k := 3) (fun _ => rfl)]
  simp only [input, List.length_ofFn]

-- Sketch: Sum the exact record lengths separately from the
-- magnitude check. Four extra bits suffice for the full code.
theorem metric (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hf : ∀ i, RatWidth w (u.fwd i)) (hb : ∀ i, RatWidth w (u.back i))
    (hp : ∀ i, RatWidth w (p i)) :
    inputMetric (input G u p) ≤ 2^(w+4) := by
  have h : 2^w ≤ 2^(w+4) := Nat.pow_le_pow_right (by decide) (by omega)
  apply WordMetric.metric_le
  · unfold input
    apply WordMetric.prod
    · apply WordMetric.ofFn (hm.trans h)
      intro i
      exact WordMetric.prod (WordMetric.nat ((G.tail i).isLt.le.trans (hn.trans h)))
        (WordMetric.prod (WordMetric.nat ((G.head i).isLt.le.trans (hn.trans h)))
          (WordMetric.prod (WordMetric.ratio (width_fits (hf i)) h)
            (WordMetric.ratio (width_fits (hb i)) h)))
    · exact WordMetric.ofFn (hn.trans h) fun i => WordMetric.ratio (width_fits (hp i)) h
  · rw [code_length, pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := w)
    omega

-- Sketch: Include the entire coded input in the compiler's allowance.
theorem total_eq : total work (input G u p) = 13*m + 3*n + 5 := by
  change work (input G u p) + (Code.encode (Value := Nat) (input G u p)).length + 1 = _
  rw [work_eq, code_length]
  omega

end BlockFlow.Impl.Fair.BoxWords
