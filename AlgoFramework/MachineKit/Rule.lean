import MachineKit.Interface
import CompilerLab.Lower

/-!
# Compiling bounded store rules

LLM-generated; not checked by a human.
-/

namespace MachineKit

open CompilerLab Formalgo Formalgo.Lib.IR

/-- Slots 2 and 3 hold the request, slot 4 the old cell, and slot 6 the result. -/
def Rule.emit : Rule → Stmt
  | .keep => .setVar 6 (.var 4)
  | .set t => .setVar 6 (Word.lower t)
  | .add t => .setVar 6 (.bin .add (.var 4) (Word.lower t))
  | .ifLt t yes no => .ifThenElse (.bin .less (.var 4) (Word.lower t)) yes.emit no.emit

/-- The maximum exponent among the expressions used by the rule. -/
def Rule.degree : Rule → ℕ
  | .keep => 0
  | .set t | .add t => Word.exponent t
  | .ifLt t yes no => max (Word.exponent t) (max yes.degree no.degree)

/-- The worst-case number of AlgoIR steps for a local update. -/
def Rule.cost : Rule → ℕ
  | .keep | .set _ | .add _ => 1
  | .ifLt _ yes no => max yes.cost no.cost + 1

private theorem eval_old {env : Env} {W old : ℕ} (ho : env 4 = old) (hW : old < W) :
    evalExpr W env (.var 4) = some old := by
  simp [evalExpr, ho, hW]

/-- Every emitted rule implements the source update with a synthesized increment bound. -/
theorem Rule.implements (r : Rule) (m W : ℕ) (hm : 2 ≤ m) (hw : 1 < W) :
    Implements r.eval r.emit r.cost m (m ^ r.degree) W := by
  induction r with
  | keep =>
    constructor
    intro st i x old _ _ ho _ _ hcap
    have hOld := eval_old ho (by omega : old < W)
    exact ⟨Nat.le_add_right _ _, 1, Exec.setVar st hOld, le_rfl⟩
  | set t =>
    constructor
    intro st i x old ei ex _ hi hx hcap
    change old + m ^ Word.exponent t < W at hcap
    obtain ⟨hVal, hEval⟩ := Word.correct t i x m hm hi hx
    exact ⟨hVal.trans (Nat.le_add_left _ _), 1,
      Exec.setVar st (hEval W (by omega) st.env ei ex), le_rfl⟩
  | add t =>
    constructor
    intro st i x old ei ex ho hi hx hcap
    change old + m ^ Word.exponent t < W at hcap
    obtain ⟨hVal, hEval⟩ := Word.correct t i x m hm hi hx
    have hSum := Nat.add_le_add_left hVal old
    have hAdd : evalExpr W st.env (.bin .add (.var 4) (Word.lower t)) =
        some (old + Word.value t i x) := by
      rw [evalExpr, eval_old ho (by omega : old < W), hEval W (by omega) st.env ei ex]
      simp [evalBinOp, hSum.trans_lt hcap]
    exact ⟨hSum, 1, Exec.setVar st hAdd, le_rfl⟩
  | ifLt t yes no ihYes ihNo =>
    constructor
    intro st i x old ei ex ho hi hx hcap
    let d := (Rule.ifLt t yes no).degree
    change old + m ^ d < W at hcap
    have hTest : m ^ Word.exponent t ≤ m ^ d :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hYes : m ^ yes.degree ≤ m ^ d :=
      Nat.pow_le_pow_right (by omega) ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    have hNo : m ^ no.degree ≤ m ^ d :=
      Nat.pow_le_pow_right (by omega) ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    obtain ⟨_, hEval⟩ := Word.correct t i x m hm hi hx
    have hCond : evalExpr W st.env (.bin .less (.var 4) (Word.lower t)) =
        some (if old < t.eval Arith.eval i x then 1 else 0) := by
      have hWord := hEval W (by omega) st.env ei ex
      rw [evalExpr, eval_old ho (by omega : old < W), hWord]
      simp [evalBinOp, hw, Word.value]
    by_cases hlt : old < t.eval Arith.eval i x
    · obtain ⟨hBound, k, hRun, hCost⟩ :=
        ihYes.step st i x old ei ex ho hi hx (by omega)
      have hLimit := hBound.trans (Nat.add_le_add_left hYes old)
      refine ⟨by simpa only [Rule.eval, if_pos hlt] using hLimit, k + 1, ?_, ?_⟩
      · simp only [Rule.emit, Rule.eval, if_pos hlt]
        exact Exec.ifTrue (by simpa only [if_pos hlt] using hCond) Nat.one_ne_zero hRun
      · exact Nat.succ_le_succ (hCost.trans (Nat.le_max_left _ _))
    · obtain ⟨hBound, k, hRun, hCost⟩ :=
        ihNo.step st i x old ei ex ho hi hx (by omega)
      have hLimit := hBound.trans (Nat.add_le_add_left hNo old)
      refine ⟨by simpa only [Rule.eval, if_neg hlt] using hLimit, k + 1, ?_, ?_⟩
      · simp only [Rule.emit, Rule.eval, if_neg hlt]
        exact Exec.ifFalse (by simpa only [if_neg hlt] using hCond) hRun
      · exact Nat.succ_le_succ (hCost.trans (Nat.le_max_right _ _))

/-- The emitted rule fits in seven slots and has no procedure calls. -/
theorem Rule.wf (r : Rule) : r.emit.maxVar ≤ 7 ∧ r.emit.wfCalls [] := by
  induction r with
  | keep => exact ⟨by decide, trivial⟩
  | set t =>
    exact ⟨max_le le_rfl ((Word.slots t).trans (by decide)), trivial⟩
  | add t =>
    exact ⟨max_le le_rfl (max_le (by decide) ((Word.slots t).trans (by decide))), trivial⟩
  | ifLt t yes no hy hn =>
    exact ⟨max_le (max_le (by decide) ((Word.slots t).trans (by decide)))
      (max_le hy.1 hn.1), hy.2, hn.2⟩

end MachineKit
