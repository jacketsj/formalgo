import BlockFlow.Ipm.Nonlinear.Native.StartupInput

/-! # Use the objective bank as the input of the native scale pass

After objective evaluation, only its own controls and bank can
have changed. The second scan's controls and the shared original
edge columns are still available, and its objective pointer now
addresses the computed value in the existing bank.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr IndexLoop
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad : ℕ)
variable {u : Memory}

abbrev memory := Loads.memory (source I c f L ε δ r pad)

theorem kept_reg (h : Pricing.kept r (bankAddress I r pad) (memory I c f L ε δ r pad) u)
    (j : ℕ) (hj : 28 ≤ j) (hk : j < 80+pad) :
    u.read (r+j) = (header I c L ε δ r pad).getD j 0 := by
  refine (h _ (by omega) ?_).trans (input_reg I c f L ε δ r pad j hk)
  change r+j < r+80+pad+5*I.m
  omega

-- Sketch: Use the known edge interval to show disjointness from
-- the scale scan's controls and output, then use the objective
-- frame theorem to recover each original scalar at its address.
theorem scaleColumn (h : Pricing.kept r (bankAddress I r pad) (memory I c f L ε δ r pad) u)
    (k : Fin 5) (j : ℕ) (hj : 31 ≤ j) (hk : j ≤ 34)
    (hp : (header I c L ε δ r pad).getD j 0 = edgeAddress I r pad k.val) :
    Column (Scale.plan (r+28)) (Scale.output (r+74)) u (r+j) (edgeData I f k) := by
  refine ⟨?_,edgeAddress I r pad k.val,(kept_reg I c f L ε δ r pad h j (by omega) (by omega)).trans hp,
    fun i => ⟨?_,?_⟩⟩
  · simp only [Scatter.Plan.writeSet,Scale.plan,scratch,Segment.contains]
    omega
  · simp only [Scatter.Plan.writeSet,Scale.plan,scratch,Segment.contains,edgeAddress]
    omega
  · have hm : (k.val+1)*I.m ≤ 5*I.m := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at hm
    refine (h _ ?_ ?_).trans (read_edge I c f L ε δ r pad k i)
    · unfold edgeAddress; omega
    · change r+80+pad+k.val*I.m+i.val < r+80+pad+5*I.m
      have := i.isLt
      omega

/-- The complete scale input contract after the shared native
objective service succeeds. No objective scalar is serialized. -/
theorem scaleInput (hf : PreservesOutside (memory I c f L ε δ r pad) u
      (Objective.writes I c r (bankAddress I r pad)))
    (ho : u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f) :
    Scale.Input I (r+28) (r+74) u f L ε δ := by
  have h := Pricing.protect I c hf
  have hreg (j : ℕ) (hj : 28 ≤ j) (hk : j < 80+pad) :=
    kept_reg I c f L ε δ r pad h j hj hk
  constructor
  · omega
  · constructor
    · rw [hreg 28 (by omega) (by omega)]
      change (0:ℝ) = ((0:ℕ):ℝ)
      norm_num
    · rw [hreg 29 (by omega) (by omega)]; rfl
    · rw [hreg 30 (by omega) (by omega)]; rfl
  · exact scaleColumn I c f L ε δ r pad h 1 31 (by decide) (by decide) rfl
  · exact scaleColumn I c f L ε δ r pad h 2 32 (by decide) (by decide) rfl
  · exact scaleColumn I c f L ε δ r pad h 3 33 (by decide) (by decide) rfl
  · exact scaleColumn I c f L ε δ r pad h 4 34 (by decide) (by decide) rfl
  · rw [hreg 35 (by omega) (by omega)]; rfl
  · rw [hreg 36 (by omega) (by omega)]; rfl
  · rw [hreg 37 (by omega) (by omega)]; rfl
  · rw [hreg 38 (by omega) (by omega)]; rfl
  · rw [hreg 39 (by omega) (by omega)]; rfl
  · rw [hreg 40 (by omega) (by omega)]; rfl
  · refine ⟨Objective.valueCell I c (bankAddress I r pad),?_,?_,ho⟩
    · rw [hreg 41 (by omega) (by omega)]; rfl
    · have hh : r+80 ≤ Objective.valueCell I c (bankAddress I r pad) := by
        change r+80 ≤ r+80+pad+5*I.m+_
        omega
      simp only [Scatter.Plan.writeSet,Scale.plan,scratch,Segment.contains]
      omega

end BlockFlow.Ipm.Nonlinear.Native.Startup
