import BlockFlow.Ipm.Nonlinear.Native.StartupFull

/-! # Reuse the startup layout with arbitrary preceding cells

The original data and control record can begin after additional
runtime inputs. The objective installation relies only on cells
at or above the startup offset. The scale pass similarly uses the
preserved controls and data columns after objective evaluation.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr IndexLoop NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ) (r pad : ℕ)

/-- Agree on the installed startup suffix; earlier cells can carry
arbitrary enclosing controller data. -/
def Aligned (t : Memory) : Prop := ∀ j, r ≤ j → t.read j = (memory I c f L ε δ r pad).read j

variable {t u : Memory}

theorem aligned_reg (h : Aligned I c f L ε δ r pad t) (j : ℕ) (hj : j < 80+pad) :
    t.read (r+j) = (header I c L ε δ r pad).getD j 0 :=
  (h _ (by omega)).trans (input_reg I c f L ε δ r pad j hj)

theorem aligned_saved (h : Aligned I c f L ε δ r pad t) (k : Fin 5) (j : ℕ)
    (hp : (header I c L ε δ r pad).getD j 0 = edgeAddress I r pad k.val) (hj : j < 80+pad) :
    Pricing.Saved r (bankAddress I r pad) t (r+j) (edgeData I f k) := by
  obtain ⟨b,hb,hlo,hhi,hs⟩ := savedEdge I c f L ε δ r pad k j
    ((input_reg I c f L ε δ r pad j hj).trans hp)
  exact ⟨b,(h _ (by omega)).trans hb,hlo,hhi,fun i => (h _ (by omega)).trans (hs i)⟩

/-- Transfer the load and packed objective contracts to a memory
with additional runtime data preceding the installed region. -/
theorem installed_aligned (h : Aligned I c f L ε δ r pad t) :
    Objective.Installed I c f r (bankAddress I r pad) (streamAddress I c r pad) t := by
  have hreg (j : ℕ) (hj : j < 80+pad) := aligned_reg I c f L ε δ r pad h j hj
  have hsaved (k : Fin 5) (j : ℕ) (hp : (header I c L ε δ r pad).getD j 0 = edgeAddress I r pad k.val)
      (hj : j < 80+pad) := aligned_saved I c f L ε δ r pad h k j hp hj
  refine ⟨?_,?_,le_rfl,?_,?_,?_,?_⟩
  · constructor
    · change r+17 ≤ r+80+pad+5*I.m; omega
    · constructor
      · change t.read (r+0) = _; rw [hreg 0 (by omega)]
        change (0:ℝ) = ((0:ℕ):ℝ); norm_num
      · rw [hreg 1 (by omega)]; rfl
      · rw [hreg 2 (by omega)]; rfl
    · exact (hsaved 0 3 rfl (by omega)).loadColumn (by decide) (by decide)
    · exact (hsaved 1 4 rfl (by omega)).loadColumn (by decide) (by decide)
    · exact (hsaved 3 5 rfl (by omega)).loadColumn (by decide) (by decide)
    · exact (hsaved 4 6 rfl (by omega)).loadColumn (by decide) (by decide)
    · rw [hreg 7 (by omega)]; rfl
    · rw [hreg 8 (by omega)]; rfl
  · change r+28 ≤ r+80+pad+5*I.m; omega
  · rw [hreg 17 (by omega)]; rfl
  · rw [hreg 18 (by omega)]; rfl
  · rw [hreg 19 (by omega)]; rfl
  · exact (packed I c f L ε δ r pad).frame (fun j hj _ => h j (by
      have hb : r ≤ streamAddress I c r pad := by
        change r ≤ r+80+pad+5*I.m+bankSize I.J c.size; omega
      omega))

/-- Transfer the preserved numerical controls directly, without
requiring agreement of the enclosing memory below the startup base. -/
theorem scaleInput_aligned (h : Aligned I c f L ε δ r pad t)
    (hf : PreservesOutside t u (Objective.writes I c r (bankAddress I r pad)))
    (ho : u.read (Objective.valueCell I c (bankAddress I r pad)) = I.objective f) :
    Scale.Input I (r+28) (r+74) u f L ε δ := by
  have hkeep : Pricing.kept r (bankAddress I r pad) (memory I c f L ε δ r pad) u :=
    fun i hi hb => ((Pricing.protect I c hf) i hi hb).trans (h _ (by omega))
  have hreg (j : ℕ) (hj : 28 ≤ j) (hk : j < 80+pad) :=
    kept_reg I c f L ε δ r pad hkeep j hj hk
  constructor
  · omega
  · constructor
    · rw [hreg 28 (by omega) (by omega)]
      change (0:ℝ) = ((0:ℕ):ℝ); norm_num
    · rw [hreg 29 (by omega) (by omega)]; rfl
    · rw [hreg 30 (by omega) (by omega)]; rfl
  · exact scaleColumn I c f L ε δ r pad hkeep 1 31 (by decide) (by decide) rfl
  · exact scaleColumn I c f L ε δ r pad hkeep 2 32 (by decide) (by decide) rfl
  · exact scaleColumn I c f L ε δ r pad hkeep 3 33 (by decide) (by decide) rfl
  · exact scaleColumn I c f L ε δ r pad hkeep 4 34 (by decide) (by decide) rfl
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
