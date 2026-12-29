import Engine.RationalSegmentCost
import Engine.RationalSegmentExact

/-! Entry metric for a single shared table of rational value words. -/

namespace Engine.RationalWords.SegmentSums

open Formalgo.Lib.IR

variable {n m w : Nat} {r : Fin n → List (Fin m)} {f : Fin m → ℚ}

-- Sketch: The flattened payload contains only finite indices.
theorem key_bound {i : Nat} (hi : i ∈ (data r).2) : i < m := by
  change i ∈ (keys r).flatten at hi
  obtain ⟨xs,hxs,hi⟩ := List.mem_flatten.mp hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hxs
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  exact k.isLt

-- Sketch: All record fields fit the selected cap. Four extra
-- bits cover the combined length of the three encoded arrays.
theorem metric (h : Safe r f (2 ^ w)) (hn : n ≤ 2 ^ w) (hm : m ≤ 2 ^ w)
    (hv : count r ≤ 2 ^ w) :
    inputMetric (pack r f (2 ^ w)) ≤ 2 ^ (w + 4) := by
  have ha : 2 ^ w ≤ 2 ^ (w + 4) := Nat.pow_le_pow_right (by decide) (by omega)
  have hl := (payload r).le.trans hv
  apply WordMetric.metric_le
  · unfold pack
    refine WordMetric.prod (WordMetric.nat ha)
      (WordMetric.prod (WordMetric.prod ?_ ?_)
        (WordMetric.prod (WordMetric.nat (hn.trans ha)) ?_))
    · apply WordMetric.ofFn (hm.trans ha)
      intro i
      apply WordMetric.ratio _ ha
      have hc : Guard.cap (2^w) = 2^w := max_eq_right (Nat.pow_pos (by decide))
      exact ⟨(h.cell i).1.trans hc.le,(h.cell i).2.trans hc.le⟩
    · exact WordMetric.list (hl.trans ha) fun _ hi =>
        WordMetric.nat ((key_bound hi).le.trans (hm.trans ha))
    · apply WordMetric.ofFn (hn.trans ha)
      intro j
      have hb := (range_le r j).trans (hl.trans ha)
      exact WordMetric.prod (WordMetric.nat ((Nat.le_add_right _ _).trans hb))
        (WordMetric.nat ((Nat.le_add_left _ _).trans hb))
  · rw [code_length, pow_add]
    have := Nat.pow_pos (by decide : 0 < 2) (n := w)
    omega

end Engine.RationalWords.SegmentSums
