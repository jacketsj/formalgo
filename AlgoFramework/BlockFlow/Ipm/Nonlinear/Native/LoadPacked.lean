import BlockFlow.Ipm.Nonlinear.Native.LoadLayout

/-! # Run the native group-load routine on flat inputs -/
namespace BlockFlow.Ipm.Nonlinear.Native

open Engine NativeReal IndexedExpr IndexLoop

namespace Loads

open Spec Concrete

variable (I : BlockInstance) (f : Fin I.m → ℝ)

theorem input : Input 0 (output I) (memory (words I f)) I.group I.lower I.coeff f := by
  constructor
  · simp [output]
  · constructor <;> rw [input_reg I f _ (by decide)]
    · change (0:ℝ) = ((0:ℕ):ℝ); simp
    · rfl
    · rfl
  · refine input_column I f 3 (by decide) (by decide) (fun i => ((I.group i).val : ℝ))
      (header I)
      (List.ofFn I.lower ++ List.ofFn I.coeff ++ List.ofFn f) ?_ ?_ ?_ ?_
    · simp only [words,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (17:ℝ) = ((17:ℕ):ℝ); norm_num
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · refine input_column I f 4 (by decide) (by decide) I.lower
      (header I ++ List.ofFn (fun i => ((I.group i).val : ℝ)))
      (List.ofFn I.coeff ++ List.ofFn f) ?_ ?_ ?_ ?_
    · simp only [words,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (((17+I.m):ℕ):ℝ) = _
      congr 1
      <;> omega
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · refine input_column I f 5 (by decide) (by decide) I.coeff
      (header I ++ List.ofFn (fun i => ((I.group i).val : ℝ)) ++ List.ofFn I.lower)
      (List.ofFn f) ?_ ?_ ?_ ?_
    · simp only [words,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (((17+2*I.m):ℕ):ℝ) = _
      congr 1
      <;> omega
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · refine input_column I f 6 (by decide) (by decide) f
      (header I ++ List.ofFn (fun i => ((I.group i).val : ℝ)) ++ List.ofFn I.lower ++ List.ofFn I.coeff)
      ([]) ?_ ?_ ?_ ?_
    · simp only [words,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (((17+3*I.m):ℕ):ℝ) = _
      congr 1
      <;> omega
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · rw [input_reg I f _ (by decide)]
    rfl
  · rw [input_reg I f _ (by decide)]
    rfl

theorem source :
    (List.finRange I.m).foldl (loadStep I.group I.lower I.coeff f) (fun _ => 0) =
      evalExact (loadM I.group I.lower I.coeff f) := by
  unfold loadM
  simp only [evalExact_bind,evalExact_ask,Spec.evalOp,Rat.cast_zero,evalExact_pure]
  rw [eval_fold_sim (loadStepM I.group I.lower I.coeff f) _ _ _
    (loadStepM_eval I.group I.lower I.coeff f),List.map_id']
  congr 1
  funext j
  simp only [Method.readVector,Vector.getElem_replicate]

theorem native_load :
    ∃ u, (code 0).Runs sem (memory (words I f)) u (3*I.J+31*I.m+6) ∧
      (output I).Rep (I.load f) u ∧
      PreservesOutside (memory (words I f)) u ((plan 0).writeSet (output I)) := by
  obtain ⟨u,hu,hr,hf,_⟩ := (input I f).runs
  rw [← loadM_eval I f, ← source]
  exact ⟨u,hu,hr,hf⟩

end Loads
end BlockFlow.Ipm.Nonlinear.Native
