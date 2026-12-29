import BlockFlow.Ipm.Nonlinear.Native.PricingLayoutRead

/-! # Install both native passes from the shared flat serialization

Each edge data pointer is certified by the same general column
witness. The objective service's load reader uses four of those
columns in place; the pricing scan receives all seven and the
separate vertex-price column. All proofs apply at an arbitrary
leading address offset, including zero.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal IndexedExpr IndexLoop NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

variable {m J r base : ℕ} {t : Memory} {j : ℕ} {v : Fin m → ℝ}

/-- A column saved above the complete pricing header also fits the
load scan's protected edge arrays below the objective bank. -/
theorem Saved.loadColumn (h : Saved r base t (r+j) v) (hj : 3 ≤ j) (hk : j ≤ 6) :
    Column (Loads.plan r) (⟨base,J⟩ : Segment) t (r+j) v := by
  obtain ⟨a,ha,hl,hu,hread⟩ := h
  refine ⟨?_,a,ha,fun i => ⟨?_,hread i⟩⟩
  · simp only [Scatter.Plan.writeSet,Loads.plan,scratch,Segment.contains]
    omega
  · have := i.isLt
    simp only [Scatter.Plan.writeSet,Loads.plan,scratch,Segment.contains]
    omega

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)
    (y : Fin I.n → ℝ) (ε δ : ℝ) (r : ℕ)

-- Sketch: The edge-column interval lies before the price array
-- and bank. Its physical entries are exactly the serialized values.
theorem savedEdge (k : Fin 7) (j : ℕ)
    (hj : (Loads.memory (source I c f y ε δ r)).read (r+j) = edgeAddress I r k.val) :
    Saved r (baseAddress I r) (Loads.memory (source I c f y ε δ r)) (r+j) (edgeData I f k) := by
  refine ⟨edgeAddress I r k.val,hj,?_,?_,read_edge I c f y ε δ r k⟩
  · unfold edgeAddress
    omega
  · have h : (k.val+1)*I.m ≤ 7*I.m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at h
    change r+65+k.val*I.m+I.m ≤ r+65+7*I.m+I.n
    omega

theorem savedPrices :
    Saved r (baseAddress I r) (Loads.memory (source I c f y ε δ r)) (r+39) y := by
  refine ⟨priceAddress I r,?_,?_,le_rfl,read_price I c f y ε δ r⟩
  · rw [input_reg I c f y ε δ r 39 (by decide)]
    rfl
  · unfold priceAddress edgeAddress
    omega

/-- The initial load scan reads the exact same arrays as the
subsequent certificate checker, with no additional payload. -/
theorem loadInput : Loads.Input r ⟨baseAddress I r,I.J⟩
    (Loads.memory (source I c f y ε δ r)) I.group I.lower I.coeff f := by
  constructor
  · change r+17 ≤ r+65+7*I.m+I.n; omega
  · constructor
    · change (Loads.memory (source I c f y ε δ r)).read (r+0) = _
      rw [input_reg I c f y ε δ r 0 (by decide)]
      norm_num [header]
    · rw [input_reg I c f y ε δ r 1 (by decide)]
      rfl
    · rw [input_reg I c f y ε δ r 2 (by decide)]
      rfl
  · exact (savedEdge I c f y ε δ r 0 3 (by rw [input_reg I c f y ε δ r 3 (by decide)]; rfl)).loadColumn
      (by decide) (by decide)
  · exact (savedEdge I c f y ε δ r 1 4 (by rw [input_reg I c f y ε δ r 4 (by decide)]; rfl)).loadColumn
      (by decide) (by decide)
  · exact (savedEdge I c f y ε δ r 3 5 (by rw [input_reg I c f y ε δ r 5 (by decide)]; rfl)).loadColumn
      (by decide) (by decide)
  · exact (savedEdge I c f y ε δ r 4 6 (by rw [input_reg I c f y ε δ r 6 (by decide)]; rfl)).loadColumn
      (by decide) (by decide)
  · rw [input_reg I c f y ε δ r 7 (by decide)]
    rfl
  · rw [input_reg I c f y ε δ r 8 (by decide)]
    rfl

/-- The objective program is installed over its shared bank. -/
theorem installedObjective : Objective.Installed I c f r (baseAddress I r) (streamAddress I c r)
    (Loads.memory (source I c f y ε δ r)) := by
  refine ⟨loadInput I c f y ε δ r,?_,le_rfl,?_,?_,?_,packed I c f y ε δ r⟩
  · unfold baseAddress priceAddress edgeAddress; omega
  · rw [input_reg I c f y ε δ r 17 (by decide)]; rfl
  · rw [input_reg I c f y ε δ r 18 (by decide)]; rfl
  · rw [input_reg I c f y ε δ r 19 (by decide)]; rfl

/-- Concrete serialization satisfies the general pricing input
contract for any offset r. -/
theorem inputAt : Input I c f y ε δ r (baseAddress I r) (streamAddress I c r)
    (Loads.memory (source I c f y ε δ r)) := by
  constructor
  · exact installedObjective I c f y ε δ r
  · unfold baseAddress priceAddress edgeAddress; omega
  · constructor
    · rw [input_reg I c f y ε δ r 28 (by decide)]
      norm_num [header]
    · rw [input_reg I c f y ε δ r 29 (by decide)]; rfl
    · rw [input_reg I c f y ε δ r 30 (by decide)]; rfl
  · exact savedEdge I c f y ε δ r 0 31 (by rw [input_reg I c f y ε δ r 31 (by decide)]; rfl)
  · exact savedEdge I c f y ε δ r 1 32 (by rw [input_reg I c f y ε δ r 32 (by decide)]; rfl)
  · exact savedEdge I c f y ε δ r 2 33 (by rw [input_reg I c f y ε δ r 33 (by decide)]; rfl)
  · exact savedEdge I c f y ε δ r 3 34 (by rw [input_reg I c f y ε δ r 34 (by decide)]; rfl)
  · exact savedEdge I c f y ε δ r 4 35 (by rw [input_reg I c f y ε δ r 35 (by decide)]; rfl)
  · exact savedEdge I c f y ε δ r 5 36 (by rw [input_reg I c f y ε δ r 36 (by decide)]; rfl)
  · exact savedEdge I c f y ε δ r 6 37 (by rw [input_reg I c f y ε δ r 37 (by decide)]; rfl)
  · rw [input_reg I c f y ε δ r 38 (by decide)]; rfl
  · exact savedPrices I c f y ε δ r
  · rw [input_reg I c f y ε δ r 40 (by decide)]; rfl
  · rw [input_reg I c f y ε δ r 41 (by decide)]; rfl
  · rw [input_reg I c f y ε δ r 61 (by decide)]; rfl
  · rw [input_reg I c f y ε δ r 62 (by decide)]; rfl
  · rw [input_reg I c f y ε δ r 63 (by decide)]; rfl

/-- Address-zero interface used by the public native program. -/
theorem input : Input I c f y ε δ 0 (baseAddress I) (streamAddress I c)
    (Loads.memory (source I c f y ε δ)) :=
  inputAt I c f y ε δ 0

end BlockFlow.Ipm.Nonlinear.Native.Pricing
