import BlockFlow.Ipm.Nonlinear.Native.HierarchyFloorHalve

/-! # Verified native replacement of the rounded projection oracle

This implementation uses a fixed control graph and a fourteen-cell
bank at an arbitrary address. Its runtime work is linear in the
represented public floor-search exponent. It computes the exact
same gridFloorReal value as the existing bounded scalar method.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor

open Engine NativeReal LocalCode RegisterProgram BlockFlow.Spec BlockFlow.Approx

variable {b D : ℕ} {x : ℝ} {v : Bank}

-- Sketch: The original scale bound lies strictly inside the wider
-- symmetric bracket. Execute the two native loops and divide by the
-- positive denominator, retaining the three input cells.
theorem runs (h : Input b D x v) (hD : 0 < D) (hx : |(D:ℝ)*x| ≤ (2:ℝ)^b) :
    ∃ u, LocalCode.Runs block v u (10*b+32) ∧ Input b D x u ∧
      u 3 = gridFloorReal D x := by
  obtain ⟨w,hw,hstate⟩ := setup_runs h
  have hlo : ((-(2:ℤ)^(b+1):ℤ):ℝ) ≤ (D:ℝ)*x := by
    have hp : 0 ≤ (2:ℝ)^b := by positivity
    push_cast
    rw [pow_succ]
    linarith [(abs_le.mp hx).1]
  have hhi : (D:ℝ)*x < ((-(2:ℤ)^(b+1):ℤ):ℝ)+(2:ℝ)^(b+2) := by
    have hp : 0 < (2:ℝ)^b := by positivity
    push_cast
    have hpow₁ : (2:ℝ)^(b+1)=2^b*2 := pow_succ _ _
    have hpow₂ : (2:ℝ)^(b+2)=2^b*4 := by rw [show b+2=(b+1)+1 by omega,pow_succ,hpow₁]; ring
    rw [hpow₁,hpow₂]
    linarith [(abs_le.mp hx).2]
  obtain ⟨u,hu,hs⟩ := hstate.runs hlo hhi
  refine ⟨finish.run u,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [show 10*b+32=(3*(b+2)+10)+((7*(b+2)+1)+1) by omega]
    have htail := hu.seq (execute finish u)
    -- Sequential composition is associated as in the executable graph.
    exact hw.seq htail
  · simp [finish,Step.run,Step.target,hs.input.budget]
  · simp [finish,Step.run,Step.target,hs.input.denom]
  · simp [finish,Step.run,Step.target,hs.input.point]
  · simp [finish,Step.run,Step.target,Step.value,NativeReal.evalOp,hs.lower,hs.input.denom,gridFloorReal,
      mul_comm (D:ℝ) x]

/-- Actual physical run at any register-bank address, with exact
instruction count, preservation of the three original inputs and
no writes outside the fourteen-cell bank. -/
theorem native_round (r : ℕ) (t : Memory) (hv : (segment r 14).Rep v t)
    (h : Input b D x v) (hD : 0 < D) (hx : |(D:ℝ)*x| ≤ (2:ℝ)^b) :
    ∃ u, (code r).Runs sem t u (10*b+32) ∧
      u.read (r+3) = evalExact (Execution.Hierarchy.roundM b D x) ∧
      u.read r = (b:ℝ) ∧ u.read (r+1) = (D:ℝ) ∧ u.read (r+2) = x ∧
      PreservesOutside t u (segment r 14).contains := by
  obtain ⟨y,hy,hi,hout⟩ := runs h hD hx
  obtain ⟨u,hu,hrep,hf⟩ := hy r t hv
  exact ⟨u,hu,(hrep (3:Fin 14)).trans (hout.trans (Execution.Hierarchy.roundM_eval b D x hD hx).symm),
    (hrep (0:Fin 14)).trans hi.budget,(hrep (1:Fin 14)).trans hi.denom,(hrep (2:Fin 14)).trans hi.point,hf⟩

/-- Direct cell interface for a caller that has already prepared the
three numeric inputs in its local register block. -/
theorem native_round_cells (r : ℕ) (t : Memory) (hb : t.read r = (b:ℝ))
    (hd : t.read (r+1) = (D:ℝ)) (hx₀ : t.read (r+2) = x)
    (hD : 0 < D) (hx : |(D:ℝ)*x| ≤ (2:ℝ)^b) :
    ∃ u, (code r).Runs sem t u (10*b+32) ∧
      u.read (r+3) = evalExact (Execution.Hierarchy.roundM b D x) ∧
      u.read r = (b:ℝ) ∧ u.read (r+1) = (D:ℝ) ∧ u.read (r+2) = x ∧
      PreservesOutside t u (segment r 14).contains := by
  let v : Bank := fun j => t.read (r+j.val)
  exact native_round r t (v := v) (fun _ => rfl) ⟨hb,hd,hx₀⟩ hD hx

theorem work_le_price (b : ℕ) : 10*b+32 ≤ 7*Execution.Hierarchy.roundFee b := by
  unfold Execution.Hierarchy.roundFee
  omega

end BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor
