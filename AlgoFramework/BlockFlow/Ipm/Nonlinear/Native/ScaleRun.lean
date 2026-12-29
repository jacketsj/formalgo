import BlockFlow.Ipm.Nonlinear.Native.ScaleInput

/-! # Execute the native data-scale computation

A cleared one-cell accumulator receives all edge scales. The final
assignment computes the maximum of that sum, objective, numerical
parameters and network dimensions. It is exactly the expression
used by the existing startup arithmetic.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Scale

open Engine NativeReal IndexedExpr IndexLoop BlockFlow.Spec

variable {I : BlockInstance} {r base : ℕ} {t : Memory}
    {f : Fin I.m → ℝ} {L ε δ : ℝ}

private theorem fold_sum (es : List (Fin I.m)) (a : Fin (output base).length → ℝ) :
    (es.foldl (Scatter.update (output base) (fun _ => 0)
      (fun a i => a 0 + I.edgeScale f i)) a) 0 = a 0+(es.map (I.edgeScale f)).sum := by
  induction es generalizing a with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    simp [Scatter.update,add_assoc]

-- Sketch: Clear once, accumulate all edge terms in the shared cell,
-- then use the frame invariant to evaluate the final expression from
-- the original read-only inputs and the accumulated result.
theorem Input.runs (h : Input I r base t f L ε δ) :
    ∃ u, (code r).Runs sem t u (fee r I.m) ∧
      u.read base = max 2 (I.R f L ε δ) ∧
      PreservesOutside t u ((plan r).writeSet (output base)) := by
  obtain ⟨v,hv,hr,hf,_⟩ := Scatter.initialized_runs (plan r) (output base) t
    (base := r+7) (len := r+8) (fun _ => 0) (fun a i => a 0 + I.edgeScale f i)
    h.after (by change 4 ≤ 32; decide) h.outBase (by simpa using h.count)
    (by simp [plan]) (by simp [plan]) h.cursor h.correct
  let a := (List.finRange I.m).foldl
    (Scatter.update (output base) (fun _ => 0) (fun a i => a 0 + I.edgeScale f i)) (fun _ => 0)
  have ha : Scatter.State (plan r) (output base) t a v := ⟨hr,hf⟩
  have hs : a 0 = ∑ i, I.edgeScale f i := by
    unfold a
    rw [fold_sum]
    simp only [zero_add,← List.ofFn_eq_map,List.sum_ofFn]
  obtain ⟨u,hu,he,hkeep⟩ := IndexedExpr.assign_runs (h.readPointer ha) (h.combine ha hs)
    (r+14) 32 (fun _ h => h) (plan r).fitsP (combine_fits r)
  refine ⟨u,?_,he,?_⟩
  · have ht : 3*(output base).length+5+(((plan r).cost+2)*I.m+1) =
        ((plan r).cost+2)*I.m+9 := by change 3*1+5+(_+1) = _; omega
    rw [ht] at hv
    rw [show fee r I.m = (((plan r).cost+2)*I.m+9)+
      ((pointer r).work+(Scale.combine r).work+1) by simp only [fee,Nat.add_assoc]]
    exact hv.thenDo hu
  · refine (hf.trans hkeep).mono ?_
    intro j hj
    rcases hj with hj|(hj|rfl)
    · exact hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (by simp [Segment.contains]))

/-- The actual RAM result agrees with the reference startup's
`Setup.scaleM` evaluation. -/
theorem Input.runs_scale_eval (h : Input I r base t f L ε δ) :
    ∃ u, (code r).Runs sem t u (390*I.m+604) ∧
      u.read base = evalExact (Setup.scaleM I.n I.lower I.upper I.coeff f L ε δ (I.objective f)) ∧
      PreservesOutside t u ((plan r).writeSet (output base)) := by
  obtain ⟨u,hu,he,hf⟩ := h.runs
  rw [fee_eq] at hu
  exact ⟨u,hu,he.trans (Setup.scale_eval I f L ε δ).symm,hf⟩

end BlockFlow.Ipm.Nonlinear.Native.Scale
