import BlockFlow.Ipm.Nonlinear.Native.HierarchyFloorPlan

/-! # Construct the rounder's symmetric dyadic bracket

Doubling a retained power and incrementing its natural counter
requires two actual scalar instructions per iteration. An equality
test terminates at b+2; the resulting power is the width of the
initial bracket. No grid denominator or exponent is embedded in code.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor

open Engine NativeReal LocalCode RegisterProgram

variable {b D j k : ℕ} {x : ℝ} {v : Bank}

private theorem init_state (h : Input b D x v) : Growing b D x 0 (RegisterProgram.run init v) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [init,Step.run,Step.target,Step.value,evalOp,h.budget,h.denom,h.point]

private theorem Growing.step (h : Growing b D x j v) :
    Growing b D x (j+1) (RegisterProgram.run grow v) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [grow,Step.run,Step.target,Step.value,evalOp,h.input.budget,h.input.denom,
      h.input.point,h.scaled,h.width,h.counter,h.one,h.two,h.limit,pow_succ] <;> ring

-- Sketch: Each unsuccessful equality test costs one instruction
-- and executes the two-instruction body. The represented counter
-- reaches its public runtime limit after precisely k iterations.
theorem Growing.runs (h : Growing b D x j v) (hk : j+k=b+2) :
    ∃ u, LocalCode.Runs growLoop v u (3*k+1) ∧ Growing b D x (b+2) u := by
  induction k generalizing j v with
  | zero =>
    have hj : j=b+2 := by omega
    subst j
    exact ⟨v,LocalCode.stop _ _ _ (h.counter.trans h.limit.symm),h⟩
  | succ k ih =>
    have he : v 7 ≠ v 10 := by
      rw [h.counter,h.limit]
      exact_mod_cast (show j ≠ b+2 by omega)
    obtain ⟨u,hu,hs⟩ := ih h.step (by omega)
    refine ⟨u,?_,hs⟩
    rw [show 3*(k+1)+1 = 2+(3*k+1)+1 by omega]
    exact LocalCode.more he (emit_runs grow v) hu

private theorem prepare_state (h : Growing b D x (b+2) v) :
    Bracket b D x (-(2:ℤ)^(b+1)) (b+2) (RegisterProgram.run prepare v) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp [prepare,Step.run,Step.target,Step.value,evalOp,h.input.budget,h.input.denom,
      h.input.point,h.scaled,h.width,h.one,h.two]
  rw [show b+2=(b+1)+1 by omega,pow_succ]
  ring

/-- The initialized integer bracket has width 2^(b+2) and lower
endpoint -2^(b+1), exactly as in the paper's rounded-grid service. -/
theorem setup_runs (h : Input b D x v) :
    ∃ u, LocalCode.Runs (LocalCode.seq (emit init) (LocalCode.seq growLoop (emit prepare))) v u
      (3*(b+2)+10) ∧ Bracket b D x (-(2:ℤ)^(b+1)) (b+2) u := by
  obtain ⟨w,hw,hs⟩ := (init_state h).runs (k := b+2) (by omega)
  refine ⟨RegisterProgram.run prepare w,?_,prepare_state hs⟩
  rw [show 3*(b+2)+10 = 6+((3*(b+2)+1)+3) by omega]
  exact (emit_runs init v).seq (hw.seq (emit_runs prepare w))

end BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor
