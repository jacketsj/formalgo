import BlockFlow.Ipm.Nonlinear.Cache.Reference

/-!
# Per-block public precision dispatch

A chosen local response can have its own radius exponent. This
operation lets the trial controller sample and cap block calls
first, then run exactly the chosen response's finite schedule.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic

/-- Execute an already-selected option with the per-block schedule. -/
def scheduledOptionM {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V)
    (R ω : V) (B : Fin S.q → ℕ) (l : Option (Fin (S.p+S.q))) :
    Method (OpRet V) (Option (State V S.N S.p S.q)) :=
  match l with
  | none => pure (some st)
  | some k => Fin.addCases
      (motive := fun _ => Method (OpRet V) (Option (State V S.N S.p S.q)))
      (fun j => some <$> priceStepM d st j)
      (fun i => solveBlockM d st (axis i) (FCall i) R ω (B i) (B i+B i)) k

-- Sketch: Dispatch on the selected option. Use only its actual
-- response and off-block agreement to obtain the updated cache.
theorem scheduledOptionM_spec {S : SaddleSystem} {d : Data ℝ S.N S.p S.q}
    {st : State ℝ S.N S.p S.q} {r v} (hd : d.Rep S) (h : st.Rep S r v)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i ℝ)
    (R ω : ℝ) (B : Fin S.q → ℕ) (resp : Fin S.q → Fin S.N → ℝ)
    (hresp : ∀ i, evalExact (responseM d st (axis i) (FCall i) R ω (B i) (B i+B i)) = some (st,resp i))
    (hoff : ∀ i c, S.blk c ≠ i → resp i c = r c) (l : Option (Fin (S.p+S.q))) :
    ∃ out, evalExact (scheduledOptionM d st axis FCall R ω B l) = some out ∧
      out.Rep S (optionState S r v resp l).1 (optionState S r v resp l).2 := by
  cases l with
  | none => exact ⟨st,rfl,h⟩
  | some k =>
    induction k using Fin.addCases with
    | left j =>
      refine ⟨evalExact (priceStepM d st j), ?_, ?_⟩
      · simp [scheduledOptionM]
      · simpa [optionState,optStep] using priceStepM_spec hd h j
    | right i =>
      simpa [optionState,optStep,scheduledOptionM] using
        solveBlockM_spec hd h (axis i) (FCall i) R ω (B i) (B i+B i) (hresp i) (hoff i)

-- Sketch: The selected block's own budget is covered by the common
-- block allowance. Price and idle options incur no block-service fee.
theorem scheduledOptionM_within {S : SaddleSystem} {V : Type} [Inhabited V]
    (d : Data V S.N S.p S.q) (st : State V S.N S.p S.q)
    (axis : ∀ i, Layout S i) (FCall : ∀ i, BlockCall S i V)
    (R ω : V) (B : Fin S.q → ℕ) (L hCost blockFee : ℕ) (Ffee : Fin S.q → ℕ)
    (hrow : ∀ c, (d.rows c).length ≤ L)
    (hF : ∀ i x, (FCall i x).Within (opFee hCost) (Ffee i))
    (hblock : ∀ i, solveBlockFee d (axis i) (B i) (B i+B i) L hCost (Ffee i) ≤ blockFee)
    (l : Option (Fin (S.p+S.q))) :
    (scheduledOptionM d st axis FCall R ω B l).Within (opFee hCost)
      (optionFee S hCost blockFee l) := by
  cases l with
  | none => exact Method.within_pure _ _
  | some k =>
    induction k using Fin.addCases with
    | left j =>
      have hp : ¬ Cap.IsBlock S (some (Fin.castAdd S.q j)) := by
        change ¬ S.p ≤ j.val
        omega
      simp only [scheduledOptionM, Fin.addCases_left, optionFee, if_neg hp, Nat.add_zero]
      exact (priceStepM_within d st j hCost).map some
    | right i =>
      have hp : Cap.IsBlock S (some (Fin.natAdd S.p i)) := by
        change S.p ≤ S.p+i.val
        omega
      simp only [scheduledOptionM, Fin.addCases_right, optionFee, if_pos hp]
      exact (solveBlockM_within d st (axis i) (FCall i) R ω (B i) (B i+B i) L hCost (Ffee i)
        hrow (hF i)).mono ((hblock i).trans (Nat.le_add_left _ _))

end BlockFlow.Ipm.Nonlinear.Cache
