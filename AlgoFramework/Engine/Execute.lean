import Engine.Registers

/-! Execution of lowered pair recurrences with a fixed register layout. -/

namespace Engine.Registers

open Formalgo Formalgo.Lib.IR

theorem loop_exec (a : Iteration Pair ℕ) [lower : Lower a]
    {x y : Pair} {k w : ℕ} (stops : a.Stops x y k) (hw : 1 < w)
    (s : State) (h₀ : s.env 0 = x.1) (h₁ : s.env 1 = x.2)
    (hx₀ : x.1 < w) (hx₁ : x.2 < w) :
    ∃ f, Exec [] w (loop a) s f (4 * k + 1) ∧
      f.inStream = s.inStream ∧ f.outStream = s.outStream ∧ f.env 3 = s.env 3 ∧
      f.env 0 = y.1 ∧ f.env 1 = y.2 ∧ y.1 < w ∧ y.2 < w := by
  induction stops generalizing s with
  | done h =>
    refine ⟨s, ?_, rfl, rfl, rfl, h₀, h₁, hx₀, hx₁⟩
    apply Exec.whileFalse
    simpa only [h] using lower.test.eval _ s.env w h₀ h₁ hw hx₀ hx₁
  | @step x y k h _ ih =>
    let next := a.next x
    let s₁ := { s with env := s.env.set 2 next.1 }
    let s₂ := { s₁ with env := s₁.env.set 1 next.2 }
    let s₃ := { s₂ with env := s₂.env.set 0 next.1 }
    have first := lower.first.eval x s.env w h₀ h₁ hw hx₀ hx₁
    have second := lower.second.eval x s₁.env w
      (by simpa [s₁, Env.set] using h₀) (by simpa [s₁, Env.set] using h₁) hw hx₀ hx₁
    have hn₀ : next.1 < w := evalExpr_lt first
    have hn₁ : next.2 < w := evalExpr_lt second
    have assignFirst : Exec [] w (.setVar 2 lower.first.code) s s₁ 1 :=
      Exec.setVar s first
    have assignSecond : Exec [] w (.setVar 1 lower.second.code) s₁ s₂ 1 :=
      Exec.setVar s₁ second
    have moveFirst : Exec [] w (.setVar 0 (.var 2)) s₂ s₃ 1 := by
      apply Exec.setVar
      simp [s₂, s₁, Env.set, evalExpr, hn₀]
    obtain ⟨f, run, hin, hout, h₃, bounds⟩ := ih s₃
      (by simp [s₃, Env.set, next]) (by simp [s₃, s₂, Env.set, next]) hn₀ hn₁
    refine ⟨f, ?_, hin, hout, h₃.trans (by simp [s₃, s₂, s₁, Env.set]), bounds⟩
    rw [show 4 * (k + 1) + 1 = 1 + 3 + (4 * k + 1) by omega]
    exact Exec.whileTrue (lower.test.eval x s.env w h₀ h₁ hw hx₀ hx₁) h
      (Exec.seq assignFirst (Exec.seq assignSecond moveFirst)) run

/-- A stopped recurrence runs the corresponding register program with four
source steps per transition and four fixed steps for I/O and the final test. -/
theorem realizes (a : Iteration Pair ℕ) [lower : Lower a]
    {goal : IOSpec Pair ℕ} {budget : Pair → ℕ} (h : a.Solves goal budget) :
    AlgoIR.Realizes (code a) goal (fun x => inputMetric x + 2)
      (fun x => 4 * (budget x + 1)) := by
  intro x
  obtain ⟨y, k, stops, cost, valid⟩ := h x
  let w := inputMetric x + 2
  have hw : 1 < w := by dsimp [w]; omega
  have encode : Code.encode (Value := ℕ) x = [x.1, x.2] := rfl
  have hin₀ : x.1 ≤ inputMetric x := le_inputMetric x (by simp [encode])
  have hin₁ : x.2 ≤ inputMetric x := le_inputMetric x (by simp [encode])
  have hx₀ : x.1 < w := by dsimp [w]; omega
  have hx₁ : x.2 < w := by dsimp [w]; omega
  let s : State := ⟨Env.empty, [], [x.1, x.2], []⟩
  let s₁ := { s with env := s.env.set 0 x.1, inStream := [x.2] }
  let s₂ := { s₁ with env := s₁.env.set 1 x.2, inStream := [] }
  have read₀ : Exec [] w (.readIn 0) s s₁ 1 := Exec.readIn s rfl hx₀
  have read₁ : Exec [] w (.readIn 1) s₁ s₂ 1 := Exec.readIn s₁ rfl hx₁
  obtain ⟨f, run, hin, hout, _, h₀, h₁, hy₀, hy₁⟩ := loop_exec a stops hw s₂
    (by simp [s₂, s₁, Env.set]) (by simp [s₂, Env.set]) hx₀ hx₁
  let out := { f with outStream := f.outStream ++ [a.result y] }
  have write : Exec [] w (.writeOut lower.result.code) f out 1 :=
    Exec.writeOut f (lower.result.eval y f.env w h₀ h₁ hw hy₀ hy₁)
  refine ⟨a.result y, out, 1 + (1 + ((4 * k + 1) + 1)), ?_, by dsimp; omega, hin, ?_, valid⟩
  · rw [encode]
    exact Exec.seq read₀ (Exec.seq read₁ (Exec.seq run write))
  · simp [out, hout, s₂, s₁, s, Code.encode]

end Engine.Registers
