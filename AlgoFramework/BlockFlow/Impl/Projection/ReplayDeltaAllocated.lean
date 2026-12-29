import BlockFlow.Impl.Projection.ReplayDeltaBatch
import Engine.RationalRowBatchBuild

/-! # Delta allocation and exact row widths

The physical row builder allocates the result table before
computing each row. Its initial placeholder values are immaterial,
because each output slot is overwritten exactly once.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n : Nat}

-- Sketch: The source edge order is the row header order.
-- Every allocated output slot receives its exact checked delta.
theorem allocated_exact (w : Nat) (p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hp : ∀ v, RatWidth w (p v))
    (he : ∀ e ∈ es, RatWidth w e.amount ∧ RatWidth w (p e.head-p e.tail) ∧
      RatWidth w (delta p e)) :
    (RowBatch.build ReplayDelta.size ReplayDelta.term ReplayDelta.view ReplayDelta.post
      (env (2^(w+1)) p es)).2 = es.map (fun e => (1,encode (delta p e))) := by
  unfold RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated,env])]
  apply List.ext_getElem
  · simp [RowBatch.allocated,env]
  · intro i hi hj
    have h : i < es.length := by simpa using hj
    obtain ⟨ha,hsub,hdelta⟩ := he es[i] (List.getElem_mem h)
    simp only [List.getElem_map,List.getElem_range]
    exact row_exact p es i h (hp es[i].head) (hp es[i].tail) hsub ha hdelta

end BlockFlow.Impl.Projection.ReplayWords
