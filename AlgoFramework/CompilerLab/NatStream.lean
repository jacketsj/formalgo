import CompilerLab.Source
import Formalgo.Lib.IR.Specification
import Formalgo.Lib.IR.Sugar

/-!
# Summing evaluated records in AlgoIR

LLM-generated; not checked by a human.

The input consists of a record count followed by consecutive pairs. The loop sums the
results of evaluating a supplied expression on each pair.
-/

namespace CompilerLab.NatStream

open Formalgo Formalgo.Lib.IR
open scoped Formalgo.Lib.IR

private def loopBody (e : Expr) : Stmt :=
  .readIn 2 ;;
  .readIn 3 ;;
  (1 ←ₑ V 1 + e) ;;
  (0 ←ₑ V 0 - 1)

private def loop (e : Expr) : Stmt :=
  .whileLoop (V 0 ≠ₑ 0) (loopBody e)

/-- Read the record count, accumulate the evaluated records, and write the resulting sum. -/
def prog (e : Expr) : Prog where
  mainLocals := 4
  main := .readIn 0 ;; loop e ;; .writeOut (V 1)

theorem wf (e : Expr) (h : e.maxVar ≤ 4) : (prog e).wf := by
  simp [prog, loop, loopBody, Prog.wf, Stmt.wfCalls, Stmt.maxVar, Expr.maxVar, h,
    HSub.hSub, Sub.sub]

theorem noMul (e : Expr) (h : e.usesMulDiv = false) : (prog e).usesMulDiv = false := by
  simp [prog, loop, loopBody, Prog.usesMulDiv, Stmt.usesMulDiv, Expr.usesMulDiv, h,
    HSub.hSub, Sub.sub]

theorem encode_pairs (xs : List (ℕ × ℕ)) :
    Code.encode (Value := ℕ) xs = xs.length :: xs.flatMap (fun p => [p.1, p.2]) := rfl

private theorem loop_exec (e : Expr) (f : ℕ → ℕ → ℕ) {W acc : ℕ}
    (xs : List (ℕ × ℕ)) (st : State)
    (hin : st.inStream = xs.flatMap (fun p => [p.1, p.2]))
    (hlen : st.env 0 = xs.length) (hacc : st.env 1 = acc)
    (hw : 1 < W) (hl : xs.length < W)
    (hv : ∀ p ∈ xs, p.1 < W ∧ p.2 < W)
    (he : ∀ p ∈ xs, ∀ env : Env, env 2 = p.1 → env 3 = p.2 →
      evalExpr W env e = some (f p.1 p.2))
    (hs : acc + (xs.map (fun p => f p.1 p.2)).sum < W) :
    ∃ finalState,
      Exec [] W (loop e) st finalState (5 * xs.length + 1) ∧
      finalState.inStream = [] ∧
      finalState.outStream = st.outStream ∧
      finalState.env 1 = acc + (xs.map (fun p => f p.1 p.2)).sum := by
  induction xs generalizing st acc with
  | nil =>
      refine ⟨st, ?_, hin, rfl, by simpa using hacc⟩
      apply Exec.whileFalse
      simp [evalExpr, evalBinOp, hlen, hw, show 0 < W by omega]
  | cons p rest ih =>
      simp only [List.length_cons] at hlen hl
      simp only [List.map_cons, List.sum_cons] at hs
      let restInput := rest.flatMap (fun p => [p.1, p.2])
      let afterLeft := { st with env := st.env.set 2 p.1, inStream := p.2 :: restInput }
      let afterRight := { afterLeft with env := afterLeft.env.set 3 p.2, inStream := restInput }
      let afterAdd := { afterRight with env := afterRight.env.set 1 (acc + f p.1 p.2) }
      let nextState := { afterAdd with env := afterAdd.env.set 0 rest.length }
      obtain ⟨hleft, hright⟩ := hv p List.mem_cons_self
      have hreadLeft : Exec [] W (.readIn 2) st afterLeft 1 := Exec.readIn st hin hleft
      have hreadRight : Exec [] W (.readIn 3) afterLeft afterRight 1 :=
        Exec.readIn afterLeft rfl hright
      have heval := he p List.mem_cons_self afterRight.env
        (by simp [afterRight, afterLeft, Env.set]) (by simp [afterRight])
      have hacc' : afterRight.env 1 = acc := by
        simp [afterRight, afterLeft, Env.set, hacc]
      have haccW : acc < W := by omega
      have haddW : acc + f p.1 p.2 < W := by omega
      have hadd : Exec [] W (1 ←ₑ V 1 + e) afterRight afterAdd 1 := by
        apply Exec.setVar
        change evalExpr W afterRight.env (.bin .add (.var 1) e) = some (acc + f p.1 p.2)
        simp [evalExpr, evalBinOp, hacc', haccW, heval, haddW]
      have hdec : Exec [] W (0 ←ₑ V 0 - 1) afterAdd nextState 1 := by
        apply Exec.setVar
        change evalExpr W afterAdd.env (.bin .sub (.var 0) (.lit 1)) = some rest.length
        simp [afterAdd, afterRight, afterLeft, evalExpr, evalBinOp, Env.set, hlen, hl, hw]
      have hbody : Exec [] W (loopBody e) st nextState 4 :=
        Exec.seq hreadLeft (Exec.seq hreadRight (Exec.seq hadd hdec))
      obtain ⟨finalState, hloop, hfinished, hout, hresult⟩ :=
        ih (acc := acc + f p.1 p.2) nextState rfl (by simp [nextState])
          (by simp [nextState, afterAdd, Env.set]) (by omega)
          (fun q hq => hv q (List.mem_cons_of_mem _ hq))
          (fun q hq => he q (List.mem_cons_of_mem _ hq)) (by omega)
      refine ⟨finalState, ?_, hfinished, hout, by simpa [Nat.add_assoc] using hresult⟩
      have hcost : 5 * (p :: rest).length + 1 = 1 + 4 + (5 * rest.length + 1) := by
        simp only [List.length_cons]
        omega
      rw [hcost]
      refine Exec.whileTrue (v := 1) ?_ (by decide) hbody hloop
      simp [evalExpr, evalBinOp, hlen, hl, hw, show 0 < W by omega]

/-- A correct expression evaluator gives a stream execution with five steps per record. -/
theorem run (e : Expr) (f : ℕ → ℕ → ℕ) (xs : List (ℕ × ℕ)) (W : ℕ)
    (hw : 1 < W) (hl : xs.length < W)
    (hv : ∀ p ∈ xs, p.1 < W ∧ p.2 < W)
    (he : ∀ p ∈ xs, ∀ env : Env, env 2 = p.1 → env 3 = p.2 →
      evalExpr W env e = some (f p.1 p.2))
    (hs : (xs.map (fun p => f p.1 p.2)).sum < W) :
    ∃ st k, Exec (prog e).procs W (prog e).main ⟨Env.empty, [], Code.encode (Value := ℕ) xs, []⟩
      st k ∧ k ≤ 5 * xs.length + 3 ∧ st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (xs.map (fun p => f p.1 p.2)).sum := by
  let input := xs.flatMap (fun p => [p.1, p.2])
  let total := (xs.map (fun p => f p.1 p.2)).sum
  let initial : State := ⟨Env.empty, [], xs.length :: input, []⟩
  let afterLength : State := { initial with env := initial.env.set 0 xs.length, inStream := input }
  have hread : Exec [] W (.readIn 0) initial afterLength 1 := Exec.readIn initial rfl hl
  obtain ⟨afterLoop, hloop, hfinished, hout, hsum⟩ :=
    loop_exec e f (acc := 0) xs afterLength rfl (by simp [afterLength])
      (by simp [afterLength, initial, Env.set, Env.empty]) hw hl hv he (by simpa using hs)
  let finalState : State := { afterLoop with outStream := afterLoop.outStream ++ [total] }
  have hwrite : Exec [] W (.writeOut (V 1)) afterLoop finalState 1 := by
    apply Exec.writeOut
    have hresult : afterLoop.env 1 = total := by simpa [total] using hsum
    simp [evalExpr, hresult, hs, total]
  refine ⟨finalState, 1 + (5 * xs.length + 1 + 1), ?_, by omega, hfinished, ?_⟩
  · rw [encode_pairs]
    exact Exec.seq hread (Exec.seq hloop hwrite)
  · simp [finalState, hout, afterLength, initial, Code.encode, total]

end CompilerLab.NatStream
