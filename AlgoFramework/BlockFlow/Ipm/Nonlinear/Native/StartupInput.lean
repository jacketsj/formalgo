import BlockFlow.Ipm.Nonlinear.Native.StartupLayoutRead

/-! # Install the native objective interpreter from startup data

The four load arrays are certified through the same saved-column
contract used by the pricing layout. The curve's program is already
packed, and the objective register bank remains initially blank.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr IndexLoop NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad : ℕ)

theorem savedEdge (k : Fin 5) (j : ℕ)
    (hj : (Loads.memory (source I c f L ε δ r pad)).read (r+j) = edgeAddress I r pad k.val) :
    Pricing.Saved r (bankAddress I r pad) (Loads.memory (source I c f L ε δ r pad))
      (r+j) (edgeData I f k) := by
  refine ⟨edgeAddress I r pad k.val,hj,?_,?_,read_edge I c f L ε δ r pad k⟩
  · unfold edgeAddress; omega
  · have h : (k.val+1)*I.m ≤ 5*I.m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at h
    change r+80+pad+k.val*I.m+I.m ≤ r+80+pad+5*I.m
    omega

theorem loadInput : Loads.Input r ⟨bankAddress I r pad,I.J⟩
    (Loads.memory (source I c f L ε δ r pad)) I.group I.lower I.coeff f := by
  constructor
  · change r+17 ≤ r+80+pad+5*I.m; omega
  · constructor
    · change (Loads.memory (source I c f L ε δ r pad)).read (r+0) = _
      rw [input_reg I c f L ε δ r pad 0 (by omega)]; norm_num [header]
    · rw [input_reg I c f L ε δ r pad 1 (by omega)]; rfl
    · rw [input_reg I c f L ε δ r pad 2 (by omega)]; rfl
  · exact (savedEdge I c f L ε δ r pad 0 3 (by rw [input_reg I c f L ε δ r pad 3 (by omega)]; rfl)).loadColumn
      (by decide) (by decide)
  · exact (savedEdge I c f L ε δ r pad 1 4 (by rw [input_reg I c f L ε δ r pad 4 (by omega)]; rfl)).loadColumn
      (by decide) (by decide)
  · exact (savedEdge I c f L ε δ r pad 3 5 (by rw [input_reg I c f L ε δ r pad 5 (by omega)]; rfl)).loadColumn
      (by decide) (by decide)
  · exact (savedEdge I c f L ε δ r pad 4 6 (by rw [input_reg I c f L ε δ r pad 6 (by omega)]; rfl)).loadColumn
      (by decide) (by decide)
  · rw [input_reg I c f L ε δ r pad 7 (by omega)]; rfl
  · rw [input_reg I c f L ε δ r pad 8 (by omega)]; rfl

theorem installedObjective : Objective.Installed I c f r (bankAddress I r pad)
    (streamAddress I c r pad) (Loads.memory (source I c f L ε δ r pad)) := by
  refine ⟨loadInput I c f L ε δ r pad,?_,le_rfl,?_,?_,?_,packed I c f L ε δ r pad⟩
  · change r+28 ≤ r+80+pad+5*I.m; omega
  · rw [input_reg I c f L ε δ r pad 17 (by omega)]; rfl
  · rw [input_reg I c f L ε δ r pad 18 (by omega)]; rfl
  · rw [input_reg I c f L ε δ r pad 19 (by omega)]; rfl

end BlockFlow.Ipm.Nonlinear.Native.Startup
