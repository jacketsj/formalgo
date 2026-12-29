import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Finite fair choices with work on the same path

LLM-generated; not checked by a human.

A tree is a semantics for one bounded run. Ordinary code contributes work via
`pay`. A flip costs one abstract unit. The replay interpreter explicitly consumes
fresh bits. A finite tree does not itself supply a uniform machine implementation.
-/

namespace CompilerLab

inductive Coin (α : Type) where
  | done (x : α)
  | pay (work : ℕ) (next : Coin α)
  | flip (left right : Coin α)

namespace Coin

variable {α β : Type}

def bind (t : Coin α) (k : α → Coin β) : Coin β :=
  match t with
  | .done x => k x
  | .pay w u => .pay w (u.bind k)
  | .flip u v => .flip (u.bind k) (v.bind k)

def bits : Coin α → ℕ
  | .done _ => 0
  | .pay _ t => t.bits
  | .flip l r => max l.bits r.bits + 1

def budget : Coin α → ℕ
  | .done _ => 0
  | .pay w t => w + t.budget
  | .flip l r => 1 + max l.budget r.budget

/-- A single observation can measure failure, cost, or their correlation. -/
def expect (t : Coin α) (g : α → ℕ → ℚ) : ℚ :=
  match t with
  | .done x => g x 0
  | .pay w u => u.expect (fun x n => g x (w + n))
  | .flip u v =>
    (u.expect (fun x n => g x (1 + n)) + v.expect (fun x n => g x (1 + n))) / 2

theorem expect_bind (t : Coin α) (k : α → Coin β) (g : β → ℕ → ℚ) :
    (t.bind k).expect g = t.expect (fun a n => (k a).expect (fun b m => g b (n + m))) := by
  induction t generalizing g with
  | done => simp [bind, expect]
  | pay _ _ ih => simp only [bind, expect, ih, Nat.add_assoc]
  | flip _ _ ih₁ ih₂ => simp only [bind, expect, ih₁, ih₂, Nat.add_assoc]

theorem budget_bind (t : Coin α) (k : α → Coin β) {b : ℕ} (h : ∀ x, (k x).budget ≤ b) :
    (t.bind k).budget ≤ t.budget + b := by
  induction t <;> simp only [budget, bind] <;> first | (rw [Nat.zero_add]; apply h) | omega

theorem bits_bind (t : Coin α) (k : α → Coin β) {b : ℕ} (h : ∀ x, (k x).bits ≤ b) :
    (t.bind k).bits ≤ t.bits + b := by
  induction t <;> simp only [bits, bind] <;> first | (rw [Nat.zero_add]; apply h) | omega

end Coin
end CompilerLab
