import BlockFlow.Ipm.Nonlinear.Cache.Run

/-!
# All-path scalar work of one capped trial

The controller charges one ordinary stop comparison and one
selection per live iteration, plus the price-style base charge.
Only a selected block incurs its separate response bill, and the
counter decreases before that response runs.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache

open Engine BlockFlow.Spec BlockFlow.Rbcd SaddleSystem BlockSolver
open BlockSolver.Arithmetic

/-- Uniform local fee parameters, sufficient on every scalar reply. -/
structure Program.Bills {S : SaddleSystem} {V : Type} [Inhabited V] (p : Program S V) where
  L : ℕ
  hCost : ℕ
  C : ℕ
  block : ℕ
  Ffee : Fin S.q → ℕ
  row : ∀ c, (p.data.rows c).length ≤ L
  col : ∀ j, (p.cols j).len ≤ C
  Ffits : ∀ i x, (p.FCall i x).Within (opFee hCost) (Ffee i)
  blockFits : ∀ i, solveBlockFee p.data (p.axis i) (p.bits i) (p.bits i+p.bits i) L hCost (Ffee i) ≤ block

/-- Base allowance for each trial tick. -/
def Program.Bills.base {S : SaddleSystem} {V : Type} [Inhabited V] {p : Program S V}
    (w : p.Bills) := 1+selectionFee S.p S.q w.C+priceFee S.p S.q w.hCost

/-- Total trial allowance with an explicit cap on expensive responses. -/
def Program.Bills.runFee {S : SaddleSystem} {V : Type} [Inhabited V] {p : Program S V}
    (w : p.Bills) (n b : ℕ) := n*w.base+b*w.block

-- Sketch: Rewrite the price-plus-block allowance as base plus
-- the actual integer block charge times its separate work bill.
theorem optionFee_eq (S : SaddleSystem) (hCost W : ℕ) (l : Option (Fin (S.p+S.q))) :
    optionFee S hCost W l = priceFee S.p S.q hCost+blockCharge S l*W := by
  unfold optionFee blockCharge
  split <;> simp

-- Sketch: For a nonstopping tick, the tail inherits the remaining
-- block allowance. Distributivity of multiplication across the
-- debited budget gives the same overall bound on every reply path.
theorem Program.runM_within {S : SaddleSystem} {V : Type} [Inhabited V]
    (p : Program S V) (w : p.Bills) {D : ℕ} (xs : List (Fin D × Fin D))
    (st : State V S.N S.p S.q) (b : ℕ) :
    (p.runM xs st b).Within (opFee w.hCost) (w.runFee xs.length b) := by
  induction xs generalizing st b with
  | nil => exact Method.within_pure _ _
  | cons x xs ih =>
    let T := selectionFee S.p S.q w.C
    let A := priceFee S.p S.q w.hCost
    let Z := xs.length*w.base+b*w.block
    have htot : w.runFee (x::xs).length b = 1+T+A+Z := by
      unfold Program.Bills.runFee Z Program.Bills.base T A
      rw [List.length_cons, Nat.add_mul]
      omega
    rw [htot]
    unfold Program.runM
    refine ask_then_within (n := T+A+Z) (by simp [opFee] <;> omega) ?_
    intro stop
    cases stop
    · simp only [Bool.false_eq_true, if_false]
      rw [Nat.add_assoc]
      refine (selectM_within p.data p.cols st p.rate x w.hCost w.C w.col).bind (m := A+Z) ?_
      intro l
      let fee := blockCharge S l
      change Method.Within (if fee ≤ b then (_ : Method (OpRet V) (Option (State V S.N S.p S.q)))
        else pure none) (opFee w.hCost) (A+Z)
      by_cases hf : fee ≤ b
      · rw [if_pos hf]
        have hopt := scheduledOptionM_within p.data st p.axis p.FCall p.radius p.tolerance p.bits
          w.L w.hCost w.block w.Ffee w.row w.Ffits w.blockFits l
        rw [optionFee_eq] at hopt
        have hopt' : (scheduledOptionM p.data st p.axis p.FCall p.radius p.tolerance p.bits l).Within
            (opFee w.hCost) (A+fee*w.block) := hopt
        have hsum : fee*w.block + (b-fee)*w.block = b*w.block := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hf]
        refine (hopt'.bind (m := w.runFee xs.length (b-fee)) ?_).mono ?_
        · intro out
          exact ih (out.getD st) (b-fee)
        · unfold Program.Bills.runFee Z
          omega
      · rw [if_neg hf]
        exact Method.within_pure _ _
    · exact Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Cache
