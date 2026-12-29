import Engine.Compile
import Engine.BatchBounds

/-! Run a lowered pair recurrence on each element of a length-prefixed list. -/

namespace Engine.Registers.Batch

open Formalgo Formalgo.Lib.IR

def each (goal : IOSpec Pair ℕ) : IOSpec (List Pair) (List ℕ) :=
  ⟨List.Forall₂ goal.valid⟩

private def decrement : Expr := .bin .sub (.var 3) (.lit 1)

private def item (a : Iteration Pair ℕ) [h : Lower a] : Stmt :=
  .seq (.readIn 0) (.seq (.readIn 1)
    (.seq (Registers.loop a) (.seq (.writeOut h.result.code) (.setVar 3 decrement))))

private def loop (a : Iteration Pair ℕ) [Lower a] : Stmt :=
  .whileLoop (.var 3) (item a)

def code (a : Iteration Pair ℕ) [Lower a] : Prog :=
  program (.seq (.readIn 3) (.seq (.writeOut (.var 3)) (loop a)))

theorem wf (a : Iteration Pair ℕ) [Lower a] : (code a).wf :=
  formed (by simp [plain, loop, item, Registers.loop, Registers.body])

private def words (xs : List Pair) : List ℕ :=
  xs.flatMap (fun x => [x.1, x.2])

private theorem encode_input (xs : List Pair) :
    Code.encode (Value := ℕ) xs = xs.length :: words xs := rfl

private theorem encode_output (ys : List ℕ) :
    Code.encode (Value := ℕ) ys = ys.length :: ys := by
  change ys.length :: ys.flatMap (fun y => [y]) = _
  simp

private theorem batch_exec (a : Iteration Pair ℕ) [lower : Lower a]
    {goal : IOSpec Pair ℕ} {budget : Pair → ℕ} (h : a.Solves goal budget)
    {w : ℕ} (hw : 1 < w) (xs : List Pair) (s : State)
    (hin : s.inStream = words xs) (hlen : s.env 3 = xs.length)
    (hsize : xs.length < w) (hfit : ∀ n ∈ words xs, n < w) :
    ∃ ys f k, Exec [] w (loop a) s f k ∧
      k ≤ 6 * ((xs.map (fun x => budget x + 1)).sum) + 1 ∧
      f.inStream = [] ∧ f.outStream = s.outStream ++ ys ∧ List.Forall₂ goal.valid xs ys := by
  induction xs generalizing s with
  | nil =>
    refine ⟨[], s, 1, ?_, by simp, hin, by simp, .nil⟩
    apply Exec.whileFalse
    simp [hlen, evalExpr, show 0 < w by omega]
  | cons x xs ih =>
    have hstream : s.inStream = x.1 :: x.2 :: words xs := hin
    have hx₀ := hfit x.1 (by simp [words])
    have hx₁ := hfit x.2 (by simp [words])
    obtain ⟨y, k, stops, hk, hy⟩ := h x
    let s₁ := { s with env := s.env.set 0 x.1, inStream := x.2 :: words xs }
    let s₂ := { s₁ with env := s₁.env.set 1 x.2, inStream := words xs }
    have read₀ : Exec [] w (.readIn 0) s s₁ 1 := Exec.readIn s hstream hx₀
    have read₁ : Exec [] w (.readIn 1) s₁ s₂ 1 := Exec.readIn s₁ rfl hx₁
    obtain ⟨f, run, hfin, hfout, hf₃, hy₀, hy₁, hyw₀, hyw₁⟩ := loop_exec a stops hw s₂
      (by simp [s₂, s₁, Env.set]) (by simp [s₂, Env.set]) hx₀ hx₁
    let out := { f with outStream := f.outStream ++ [a.result y] }
    let rest := { out with env := out.env.set 3 xs.length }
    have write : Exec [] w (.writeOut lower.result.code) f out 1 :=
      Exec.writeOut f (lower.result.eval y f.env w hy₀ hy₁ hw hyw₀ hyw₁)
    have count : f.env 3 = xs.length + 1 := by
      simp [hf₃, s₂, s₁, Env.set, hlen]
    have hcount : xs.length + 1 < w := hsize
    have dec : Exec [] w (.setVar 3 decrement) out rest 1 := by
      apply Exec.setVar
      simp [decrement, out, evalExpr, evalBinOp, count, hcount, hw]
    have executeItem : Exec [] w (item a) s rest (1 + (1 + ((4 * k + 1) + (1 + 1)))) :=
      Exec.seq read₀ (Exec.seq read₁ (Exec.seq run (Exec.seq write dec)))
    obtain ⟨ys, final, steps, exec, bound, finished, results, valid⟩ := ih rest
      (by simpa [rest, out, s₂] using hfin) (by simp [rest, Env.set])
      (by omega) (fun n hn => hfit n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))
    refine ⟨a.result y :: ys, final, 1 + (1 + (1 + ((4 * k + 1) + (1 + 1)))) + steps,
      ?_, ?_, finished, ?_, .cons hy valid⟩
    · refine Exec.whileTrue (v := xs.length + 1) ?_ (by omega) executeItem exec
      simp [evalExpr, hlen, hcount]
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simpa [rest, out, hfout, s₂, s₁, List.append_assoc] using results

theorem realizes (a : Iteration Pair ℕ) [lower : Lower a]
    {goal : IOSpec Pair ℕ} {budget : Pair → ℕ} (h : a.Solves goal budget) :
    AlgoIR.Realizes (code a) (each goal) (fun xs => inputMetric xs + 2)
      (fun xs => 6 * cost budget xs) := by
  intro xs
  let w := inputMetric xs + 2
  have hw : 1 < w := by dsimp [w]; omega
  have hfit : ∀ n ∈ xs.length :: words xs, n < w := by
    intro n hn
    have := le_inputMetric xs (by rwa [encode_input])
    dsimp [w]
    omega
  have hsize := hfit xs.length (by simp)
  let s : State := ⟨Env.empty, [], xs.length :: words xs, []⟩
  let loaded := { s with env := s.env.set 3 xs.length, inStream := words xs }
  let prefixed := { loaded with outStream := [xs.length] }
  have read : Exec [] w (.readIn 3) s loaded 1 := Exec.readIn s rfl hsize
  have write : Exec [] w (.writeOut (.var 3)) loaded prefixed 1 := by
    apply Exec.writeOut
    simp [loaded, Env.set, evalExpr, hsize]
  obtain ⟨ys, f, steps, run, bound, finished, output, valid⟩ := batch_exec a h hw xs prefixed
    rfl (by simp [prefixed, loaded, Env.set]) hsize
    (fun n hn => hfit n (List.mem_cons_of_mem _ hn))
  refine ⟨ys, f, 1 + (1 + steps), ?_, ?_, finished, ?_, valid⟩
  · rw [encode_input]
    exact Exec.seq read (Exec.seq write run)
  · simp only [cost]
    omega
  · rw [encode_output, output, ← valid.length_eq]
    rfl

end Engine.Registers.Batch
