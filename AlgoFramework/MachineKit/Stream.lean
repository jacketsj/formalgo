import MachineKit.Model
import MachineKit.Interface
import Formalgo.Lib.IR.Bounds

/-!
# Stream and resource arithmetic for the store compiler

LLM-generated; not checked by a human.
-/

namespace MachineKit
open Formalgo Formalgo.Lib.IR

def length (p : Input) : ℕ := p.1 + p.2.length + 1

def cap (d : ℕ) (p : Input) : ℕ := (inputMetric p + 2) ^ (d+1) + 2

def time (K : ℕ) (p : Input) : ℕ := (K+10) * length p

theorem encoding (p : Input) :
    Code.encode (Value := ℕ) p =
      p.1 :: p.2.length :: p.2.flatMap (fun q => [q.1, q.2]) := rfl

private theorem output_encoding (ys : List ℕ) :
    Code.encode (Value := ℕ) ys = ys.length :: ys := by
  change ys.length :: ys.flatMap (fun n => [n]) = ys.length :: ys
  simp

theorem trace_length (f : Update) (a : Array ℕ) (xs : Requests) :
    (trace f a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, x⟩ := p
    simp only [trace, List.length_cons]
    split <;> simp only [List.length_cons, ih]

theorem output (f : Update) (p : Input) :
    Code.encode (Value := ℕ) (run f p) = p.2.length :: run f p := by
  rw [output_encoding, run, trace_length]

theorem metric (p : Input) :
    p.1 ≤ inputMetric p ∧ p.2.length ≤ inputMetric p ∧
      ∀ q ∈ p.2, q.1 ≤ inputMetric p ∧ q.2 ≤ inputMetric p := by
  refine ⟨le_inputMetric p (by simp [encoding]),
    le_inputMetric p (by simp [encoding]), ?_⟩
  intro q hq
  constructor <;> apply le_inputMetric <;> rw [encoding] <;>
    apply List.mem_cons_of_mem <;> apply List.mem_cons_of_mem <;>
    exact List.mem_flatMap.mpr ⟨q, hq, by simp⟩

theorem power (p : Input) (d : ℕ) :
    inputMetric p + 2 ≤ (inputMetric p + 2) ^ (d + 1) :=
  Nat.le_self_pow (by omega) _

theorem room (p : Input) (d : ℕ) :
    inputMetric p + 2 < cap d p ∧ p.2.length * (inputMetric p + 2) ^ d < cap d p := by
  have h₁ := power p d
  have h₂ := Nat.mul_le_mul_right ((inputMetric p + 2) ^ d)
    (show p.2.length ≤ inputMetric p + 2 by have := (metric p).2.1; omega)
  rw [Nat.mul_comm (inputMetric p + 2), ← pow_succ] at h₂
  unfold cap
  omega

theorem polynomial (d K : ℕ) :
    ∃ C e : ℕ, ∀ p, cap d p + time K p ≤ C * (inputMetric p + 2) ^ e := by
  refine ⟨2 + (K + 10) * 2, d+1, fun p => ?_⟩
  have := power p d
  obtain ⟨hs, hl, _⟩ := metric p
  have h := Nat.mul_le_mul_left (K+10)
    (show length p ≤ 2 * (inputMetric p + 2) ^ (d+1) by unfold length; omega)
  unfold cap time
  rw [Nat.add_mul 2 ((K+10)*2), Nat.mul_assoc]
  omega

/-- The driver is common to all rules. -/
def driver (body : Stmt) : Prog where
  mainLocals := 7
  main := .readIn 1 ;; .readIn 0 ;; .writeOut (V 0) ;; .alloc 5 (V 1) 0 ;; body

theorem driver_wf {body : Stmt} (h : body.maxVar ≤ 7 ∧ body.wfCalls []) :
    (driver body).wf := by
  simp [driver, Prog.wf, Stmt.maxVar, Stmt.wfCalls, Expr.maxVar, V, h.1, h.2]

/-- Construction of the stream header, including the cost of allocation. -/
theorem start (body : Stmt) (p : Input) (W : ℕ) (hw : inputMetric p + 2 < W) :
    ∃ before : State, before.env 0 = p.2.length ∧ before.env 1 = p.1 ∧ before.env 5 = 0 ∧
      before.heap = [Array.replicate p.1 0] ∧
      before.inStream = p.2.flatMap (fun q => [q.1, q.2]) ∧ before.outStream = [p.2.length] ∧
      ∀ {after k}, Exec [] W body before after k →
        Exec [] W (driver body).main ⟨Env.empty, [], Code.encode (Value := ℕ) p, []⟩
          after (1 + (1 + (1 + (p.1 + 1 + k)))) := by
  obtain ⟨hs, hl, _⟩ := metric p
  let raw := p.2.flatMap (fun q => [q.1, q.2])
  let s₀ : State := ⟨Env.empty, [], Code.encode (Value := ℕ) p, []⟩
  let s₁ : State := ⟨s₀.env.set 1 p.1, [], p.2.length :: raw, []⟩
  let s₂ : State := ⟨s₁.env.set 0 p.2.length, [], raw, []⟩
  let s₃ := {s₂ with outStream := [p.2.length]}
  let s₄ := {s₃ with env := s₃.env.set 5 0, heap := [Array.replicate p.1 0]}
  refine ⟨s₄, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro after k hr
  have read₁ : Exec [] W (.readIn 1) s₀ s₁ 1 :=
    Exec.readIn (x := p.1) s₀ rfl (by omega)
  have read₂ : Exec [] W (.readIn 0) s₁ s₂ 1 :=
    Exec.readIn (x := p.2.length) s₁ rfl (by omega)
  have write : Exec [] W (.writeOut (V 0)) s₂ s₃ 1 :=
    Exec.writeOut (v := p.2.length) s₂ (by
      change (if p.2.length < W then some p.2.length else none) = _
      rw [if_pos (by omega)])
  have alloc : Exec [] W (.alloc 5 (V 1) 0) s₃ s₄ (p.1 + 1) :=
    Exec.alloc (len := p.1) (init := 0) s₃
      (by change (if p.1 < W then some p.1 else none) = _; rw [if_pos (by omega)])
      (by simp [evalExpr, show 0 < W by omega]) (by change 0 < W; omega)
  exact .seq read₁ (.seq read₂ (.seq write (.seq alloc hr)))

end MachineKit
