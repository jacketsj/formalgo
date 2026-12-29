import BlockFlow.Ipm.Nonlinear.Native.ObjectiveLayout

/-! # Joint native computation of loads, objective and gradient -/
namespace BlockFlow.Ipm.Nonlinear.Native.Objective

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit Circuit.Reverse Circuit.Reverse.Native
open Spec Gen.Curvature

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)

theorem input : Loads.Input 0 ⟨baseAddress I,I.J⟩ (Loads.memory (source I c f))
    I.group I.lower I.coeff f := by
  constructor
  · simp [baseAddress]; omega
  · constructor <;> rw [input_reg I c f _ (by decide)]
    · change (0:ℝ) = ((0:ℕ):ℝ); simp
    · rfl
    · rfl
  · refine input_column I c f 3 (by decide) (by decide) (fun i => ((I.group i).val : ℝ))
      (header I c)
      (List.ofFn I.lower ++ List.ofFn I.coeff ++ List.ofFn f ++ blank I c ++ streamData I c) ?_ ?_ ?_ ?_
    · simp only [source,columns,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (28:ℝ) = ((28:ℕ):ℝ); norm_num
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · refine input_column I c f 4 (by decide) (by decide) I.lower
      (header I c ++ List.ofFn (fun i => ((I.group i).val : ℝ)))
      (List.ofFn I.coeff ++ List.ofFn f ++ blank I c ++ streamData I c) ?_ ?_ ?_ ?_
    · simp only [source,columns,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (((28+I.m):ℕ):ℝ) = _
      congr 1
      <;> omega
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · refine input_column I c f 5 (by decide) (by decide) I.coeff
      (header I c ++ List.ofFn (fun i => ((I.group i).val : ℝ)) ++ List.ofFn I.lower)
      (List.ofFn f ++ blank I c ++ streamData I c) ?_ ?_ ?_ ?_
    · simp only [source,columns,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (((28+2*I.m):ℕ):ℝ) = _
      congr 1
      <;> omega
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · refine input_column I c f 6 (by decide) (by decide) f
      (header I c ++ List.ofFn (fun i => ((I.group i).val : ℝ)) ++ List.ofFn I.lower ++ List.ofFn I.coeff)
      (blank I c ++ streamData I c) ?_ ?_ ?_ ?_
    · simp only [source,columns,List.append_assoc,List.append_nil]
    · simp only [List.length_append,List.length_ofFn,header_length]
      change (((28+3*I.m):ℕ):ℝ) = _
      congr 1
      <;> omega
    all_goals simp only [List.length_append,List.length_ofFn,header_length]; omega
  · rw [input_reg I c f _ (by decide)]
    rfl
  · rw [input_reg I c f _ (by decide)]
    rfl

theorem installed : Installed I c f 0 (baseAddress I) (streamAddress I c)
    (Loads.memory (source I c f)) := by
  refine ⟨input I c f,by simp [baseAddress],le_rfl,?_,?_,?_,packed I c f⟩
  all_goals rw [input_reg I c f _ (by decide)]; rfl

theorem native_objective (hc : c.SafeAtZero) (hx : I.load f ∈ posOrthant) :
    (source I c f).length ≤ 4*I.m + 30*c.size + 6*I.J + 31 ∧
    ∃ u w, w ≤ 31*I.m + 30*I.J + 189*c.size + 7 ∧
      (code 0).Runs sem (Loads.memory (source I c f)) u w ∧
      u.read (valueCell I c (baseAddress I)) = c.cost (I.load f) ∧
      (∀ j, u.read (gradientCell I c (baseAddress I) j) = costGrad c.cost (I.load f) j) ∧
      PreservesOutside (Loads.memory (source I c f)) u (writes I c 0 (baseAddress I)) :=
  ⟨source_bound I c f,(installed I c f).runs hc hx⟩

end BlockFlow.Ipm.Nonlinear.Native.Objective
