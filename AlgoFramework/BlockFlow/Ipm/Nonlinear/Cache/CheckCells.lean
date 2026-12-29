import BlockFlow.Ipm.Nonlinear.Cache.Scheduled

/-!
# Residual checks from the sparse cache

At the end of a trial, price residuals use the maintained matrix
transpose product. Primal residuals use the actual sparse rows and
one block F evaluation supplied by the surrounding check. Each
primal cell also checks the open-domain inequality.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem

/-- Test a price residual using the cached transpose product. -/
def priceCheckM {V : Type} {N p q : ℕ}
    (d : Data V N p q) (st : State V N p q) (η : V) (j : Fin p) : Method (OpRet V) Bool := do
  let h ← Method.ask (R := OpRet V) (.H (st.v j))
  let t ← Method.ask (R := OpRet V) (.mul d.mu h)
  let g ← Method.ask (R := OpRet V) (.add (d.g j) (st.MTr j))
  let res ← Method.ask (R := OpRet V) (.add g t)
  let a ← Method.ask (R := OpRet V) (.abs res)
  Method.ask (R := OpRet V) (.le a η)

-- Sketch: Substitute the cached price and matrix term in the six
-- exact numerical requests.
theorem priceCheckM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (η : ℝ) (j : Fin S.p) :
    evalExact (priceCheckM d st η j) = true ↔ |S.priceResidual r v j| ≤ η := by
  simp only [priceCheckM,evalExact_bind,evalExact_ask,evalOp]
  change decide (|d.g j+st.MTr j+d.mu*BlockFlow.H (st.v j)| ≤ η) = true ↔ _
  rw [h.MTr_eq,h.v_eq,hd.g,hd.mu]
  simp [priceResidual]

-- Sketch: One H and five ordinary requests.
theorem priceCheckM_within {V : Type} {N p q : ℕ}
    (d : Data V N p q) (st : State V N p q) (η : V) (j : Fin p) (hCost : ℕ) :
    (priceCheckM d st η j).Within (opFee hCost) (5+hCost) := by
  unfold priceCheckM
  refine ask_then_within (n := 5) (by simp [opFee] <;> omega) ?_
  intro h
  refine ask_then_within (n := 4) (by simp [opFee]) ?_
  intro t
  refine ask_then_within (n := 3) (by simp [opFee]) ?_
  intro g
  refine ask_then_within (n := 2) (by simp [opFee]) ?_
  intro res
  refine ask_then_within (n := 1) (by simp [opFee]) ?_
  intro a
  exact Method.within_ask (R := OpRet V) (.le a η) (opFee hCost)

/-- Test a primal residual and strict domain membership at one
member, using the supplied value of its block's F output. -/
def primalCheckM {V : Type} {N p q : ℕ}
    (d : Data V N p q) (st : State V N p q) (η zero : V) (c : Fin N) (f : V) :
    Method (OpRet V) Bool := do
  let mv ← weightedSumM (d.rows c) st.v zero
  let h ← Method.ask (R := OpRet V) (.H (st.r c))
  let t ← Method.ask (R := OpRet V) (.mul d.mu h)
  let num ← Method.ask (R := OpRet V) (.sub f mv)
  let res ← Method.ask (R := OpRet V) (.add num t)
  let a ← Method.ask (R := OpRet V) (.abs res)
  let ok : Bool ← Method.ask (R := OpRet V) (.le a η)
  let bad : Bool ← Method.ask (R := OpRet V) (.le (st.r c) (d.lo c))
  pure (ok && !bad)

-- Sketch: Exact sparse row multiplication and the represented
-- oracle value identify the residual; the last comparison is strict.
theorem primalCheckM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (η : ℝ) (c : Fin S.N) :
    evalExact (primalCheckM d st η 0 c (S.F r c)) = true ↔
      |S.primalResidual r v c| ≤ η ∧ S.lo c < r c := by
  have hmv := weightedSumM_spec (hd.rows c) st.v
  simp only [primalCheckM,evalExact_bind,evalExact_ask,evalOp,evalExact_pure]
  change (decide (|S.F r c-evalExact (weightedSumM (d.rows c) st.v 0)+d.mu*BlockFlow.H (st.r c)| ≤ η) &&
    !(decide (st.r c ≤ d.lo c))) = true ↔ _
  rw [hmv,h.v_eq,h.r_eq,hd.mu,hd.lo]
  simp [primalResidual,Mv]

-- Sketch: Two scalar operations per sparse row entry, one H, and
-- the six fixed arithmetic and comparison requests.
theorem primalCheckM_within {V : Type} {N p q : ℕ}
    (d : Data V N p q) (st : State V N p q) (η zero : V) (c : Fin N) (f : V) (hCost : ℕ) :
    (primalCheckM d st η zero c f).Within (opFee hCost) (2*(d.rows c).length+6+hCost) := by
  unfold primalCheckM
  refine ((weightedSumM_within (d.rows c) st.v zero hCost).bind (m := 6+hCost) ?_).mono (by omega)
  intro mv
  refine ask_then_within (n := 6) (by simp [opFee] <;> omega) ?_
  intro h
  refine ask_then_within (n := 5) (by simp [opFee]) ?_
  intro t
  refine ask_then_within (n := 4) (by simp [opFee]) ?_
  intro num
  refine ask_then_within (n := 3) (by simp [opFee]) ?_
  intro res
  refine ask_then_within (n := 2) (by simp [opFee]) ?_
  intro a
  refine ask_then_within (n := 1) (by simp [opFee]) ?_
  intro ok
  exact (Method.within_ask (R := OpRet V) (.le (st.r c) (d.lo c)) (opFee hCost)).bind (m := 0)
    (fun _ => Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Cache
