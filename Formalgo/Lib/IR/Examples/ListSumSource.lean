import Formalgo.Lib.IR.Specification
import Formalgo.Lib.IR.Sugar

/-!
# List summation in AlgoIR

LLM-generated; not checked by a human.

The program reads a length followed by that many natural numbers and writes their sum.
The execution proof counts four steps per element and three fixed steps.
-/

namespace Formalgo.Lib.IR.Examples.ListSum

private def loopBody : Stmt :=
  .readIn 2 ;;
  (1 ←ₑ V 1 + V 2) ;;
  (0 ←ₑ V 0 - 1)

private def loop : Stmt :=
  .whileLoop (V 0 ≠ₑ 0) loopBody

/-- Slot 0 holds the remaining count. Slot 1 is the initially zero accumulator. -/
def prog : Prog where
  mainLocals := 3
  main := .readIn 0 ;; loop ;; .writeOut (V 1)

/-- The only valid output is the sum of the input list. -/
def spec : IOSpec (List ℕ) ℕ :=
  ⟨fun xs y => y = xs.sum⟩

theorem prog_wf : prog.wf := by
  simp only [prog, loop, loopBody, Prog.wf, Stmt.wfCalls, Stmt.maxVar, Expr.maxVar, V,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  decide

theorem prog_noMulDiv : prog.usesMulDiv = false := rfl

theorem encode_list (xs : List ℕ) :
    Code.encode (Value := ℕ) xs = xs.length :: xs := by
  change xs.length :: xs.flatMap (fun n => [n]) = xs.length :: xs
  simp

def valueBound (xs : List ℕ) : ℕ :=
  xs.sum + xs.length + 2

def stepBound (xs : List ℕ) : ℕ :=
  4 * xs.length + 3

private theorem loop_exec {W acc : ℕ} (xs : List ℕ) (st : State)
    (hin : st.inStream = xs) (hlen : st.env 0 = xs.length) (hacc : st.env 1 = acc)
    (hW : 1 < W) (hlenW : xs.length < W) (hsumW : acc + xs.sum < W) :
    ∃ finalState,
      Exec [] W loop st finalState (4 * xs.length + 1) ∧
      finalState.inStream = [] ∧
      finalState.outStream = st.outStream ∧ finalState.env 1 = acc + xs.sum := by
  induction xs generalizing st acc with
  | nil =>
      refine ⟨st, ?_, hin, rfl, by simpa using hacc⟩
      apply Exec.whileFalse
      have hzero : 0 < W := by omega
      simp [evalExpr, evalBinOp, hlen, hzero, hW]
  | cons x rest ih =>
      simp only [List.length_cons, List.sum_cons] at hlen hlenW hsumW
      have hxW : x < W := by omega
      have haccW : acc < W := by omega
      have haddW : acc + x < W := by omega
      let readState := { st with env := st.env.set 2 x, inStream := rest }
      let addState := { readState with env := readState.env.set 1 (acc + x) }
      let nextState := { addState with env := addState.env.set 0 rest.length }
      have hread : Exec [] W (.readIn 2) st readState 1 := Exec.readIn st hin hxW
      have hadd : Exec [] W (1 ←ₑ V 1 + V 2) readState addState 1 := by
        apply Exec.setVar
        change evalExpr W readState.env (.bin .add (.var 1) (.var 2)) = some (acc + x)
        simp [readState, evalExpr, evalBinOp, Env.set, hacc, haccW, hxW, haddW]
      have hdec : Exec [] W (0 ←ₑ V 0 - 1) addState nextState 1 := by
        apply Exec.setVar
        change evalExpr W addState.env (.bin .sub (.var 0) (.lit 1)) = some rest.length
        simp [addState, readState, evalExpr, evalBinOp, Env.set, hlen, hlenW, hW]
      have hbody : Exec [] W loopBody st nextState 3 := Exec.seq hread (Exec.seq hadd hdec)
      obtain ⟨finalState, hloop, hfinished, hout, hresult⟩ :=
        ih (acc := acc + x) nextState rfl (by simp [nextState])
          (by simp [nextState, addState, Env.set]) (by omega) (by omega)
      refine ⟨finalState, ?_, hfinished, hout, by simpa [Nat.add_assoc] using hresult⟩
      have hcost : 4 * (x :: rest).length + 1 = 1 + 3 + (4 * rest.length + 1) := by
        simp only [List.length_cons]
        omega
      rw [hcost]
      refine Exec.whileTrue (v := 1) ?_ (by decide) hbody hloop
      simp [evalExpr, evalBinOp, hlen, hlenW, hW, show 0 < W by omega]

/-- All correctness and time obligations for the source program. -/
theorem realizes : AlgoIR.Realizes prog spec valueBound stepBound := by
  intro xs
  let initial : State := ⟨Env.empty, [], xs.length :: xs, []⟩
  let afterLength : State := { initial with env := initial.env.set 0 xs.length, inStream := xs }
  have hW : 1 < valueBound xs := by simp [valueBound]
  have hlenW : xs.length < valueBound xs := by unfold valueBound; omega
  have hsumW : xs.sum < valueBound xs := by unfold valueBound; omega
  have hread : Exec [] (valueBound xs) (.readIn 0) initial afterLength 1 :=
    Exec.readIn initial rfl hlenW
  obtain ⟨afterLoop, hloop, hfinished, hout, hsum⟩ :=
    loop_exec (acc := 0) xs afterLength rfl (by simp [afterLength])
      (by simp [afterLength, initial, Env.set, Env.empty]) hW hlenW (by simpa using hsumW)
  let finalState : State := { afterLoop with outStream := afterLoop.outStream ++ [xs.sum] }
  have hwrite : Exec [] (valueBound xs) (.writeOut (V 1)) afterLoop finalState 1 := by
    apply Exec.writeOut
    have hresult : afterLoop.env 1 = xs.sum := by simpa using hsum
    simp [evalExpr, hresult, hsumW]
  refine ⟨xs.sum, finalState, 1 + (4 * xs.length + 1 + 1), ?_, ?_, hfinished, ?_, rfl⟩
  · rw [encode_list]
    exact Exec.seq hread (Exec.seq hloop hwrite)
  · unfold stepBound
    omega
  · simp [finalState, hout, afterLength, initial, Code.encode]

private theorem sum_le_length_mul (xs : List ℕ) (bound : ℕ)
    (h : ∀ n ∈ xs, n ≤ bound) : xs.sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx := h x List.mem_cons_self
      have hrest := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

theorem polynomial_bounds :
    ∃ C d, ∀ xs, valueBound xs + stepBound xs ≤ C * (inputMetric xs + 2) ^ d := by
  refine ⟨2, 2, fun xs => ?_⟩
  have hlen := length_le_inputMetric xs
  rw [encode_list, List.length_cons] at hlen
  have hsum := sum_le_length_mul xs (inputMetric xs) (fun n hn =>
    le_inputMetric xs (by rw [encode_list]; exact List.mem_cons_of_mem _ hn))
  have hlen_mul : xs.length * inputMetric xs ≤ inputMetric xs * inputMetric xs :=
    Nat.mul_le_mul_right _ (by omega)
  unfold valueBound stepBound
  simp only [pow_two, Nat.add_mul, Nat.mul_add]
  omega

end Formalgo.Lib.IR.Examples.ListSum
