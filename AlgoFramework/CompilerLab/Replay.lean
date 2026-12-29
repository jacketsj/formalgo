import CompilerLab.Coin

/-!
# Deterministic replay on an explicit random tape

LLM-generated; not checked by a human.

Prove a resource bound for every tape and identify the joint law of output and
work for a uniformly random prefix. Bits left unread remain available to callers.
-/

namespace CompilerLab.Coin

abbrev Tape := ℕ → Bool

variable {α β : Type}

structure Trace (α : Type) where
  result : α
  work : ℕ
  used : ℕ

def drop (s : Tape) (n : ℕ) : Tape := fun i => s (n + i)

def run : Coin α → Tape → Trace α
  | .done x, _ => ⟨x, 0, 0⟩
  | .pay w t, s =>
    let r := t.run s
    ⟨r.result, w + r.work, r.used⟩
  | .flip l r, s =>
    let u := if s 0 then r.run (drop s 1) else l.run (drop s 1)
    ⟨u.result, 1 + u.work, 1 + u.used⟩

/-- Replaying a continuation starts after exactly the bits consumed by this path. -/
theorem run_bind (t : Coin α) (k : α → Coin β) (s : Tape) :
    (t.bind k).run s =
      let a := t.run s
      let b := (k a.result).run (drop s a.used)
      ⟨b.result, a.work + b.work, a.used + b.used⟩ := by
  have hd (s : Tape) (m n : ℕ) : drop (drop s m) n = drop s (m + n) := by
    funext i
    simp only [drop, Nat.add_assoc]
  induction t generalizing s with
  | done => simp [bind, run, show drop s 0 = s by funext i; simp [drop]]
  | pay _ _ ih => simp only [bind, run, ih, Nat.add_assoc]
  | flip _ _ ih₁ ih₂ =>
    cases h : s 0 <;> simp [bind, run, h, ih₁, ih₂, hd, Nat.add_assoc]

theorem run_bounds (t : Coin α) (s : Tape) :
    (t.run s).used ≤ t.bits ∧ (t.run s).work ≤ t.budget := by
  induction t generalizing s with
  | done => simp [run, bits, budget]
  | pay _ _ ih => simpa [run, bits, budget] using ih s
  | flip _ _ ih₁ ih₂ =>
    have := ih₁ (drop s 1)
    have := ih₂ (drop s 1)
    cases h : s 0 <;> simp [run, bits, budget, h] <;> omega

/-- The interpreter cannot see past the portion of the tape actually used. -/
theorem agrees (t : Coin α) (s s' : Tape) (h : ∀ i < (t.run s).used, s i = s' i) :
    t.run s = t.run s' := by
  induction t generalizing s s' with
  | done => rfl
  | pay _ _ ih => simp only [run, ih s s' h]
  | flip l r ih₁ ih₂ =>
    have hb := h 0 (by simp [run])
    cases he : s 0 with
    | false =>
      have ht := ih₁ (drop s 1) (drop s' 1) (fun i hi =>
        h (1+i) (by simpa [run, he] using hi))
      simp [run, ← hb, he, ht]
    | true =>
      have ht := ih₂ (drop s 1) (drop s' 1) (fun i hi =>
        h (1+i) (by simpa [run, he] using hi))
      simp [run, ← hb, he, ht]

def push (b : Bool) (s : Tape) : Tape
  | 0 => b
  | i+1 => s i

private theorem tail_push (b : Bool) (s : Tape) : drop (push b s) 1 = s := by
  funext i
  simp [drop, Nat.add_comm 1, push]

/-- Average over every length-n prefix. The fixed tail is arbitrary. -/
def average (tail : Tape) : ℕ → (Tape → ℚ) → ℚ
  | 0, f => f tail
  | n+1, f =>
    (average tail n (fun s => f (push false s)) +
      average tail n (fun s => f (push true s))) / 2

private theorem average_const (tail : Tape) (q : ℚ) (n : ℕ) :
    average tail n (fun _ => q) = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [average, ih]; ring

/-- Any prefix long enough for the worst path gives precisely the tree expectation,
including for observations that depend on cost and answer simultaneously. -/
theorem replay (t : Coin α) (tail : Tape) (n : ℕ) (hn : t.bits ≤ n) (g : α → ℕ → ℚ) :
    average tail n (fun s => g (t.run s).result (t.run s).work) = t.expect g := by
  induction t generalizing n g with
  | done x => exact average_const tail (g x 0) n
  | pay w t ih => exact ih n hn (fun x k => g x (w + k))
  | flip l r ih₁ ih₂ =>
    cases n with
    | zero => simp [bits] at hn
    | succ n =>
      simp only [bits, Nat.add_le_add_iff_right, max_le_iff] at hn
      rw [average, expect]
      simp only [run, push, Bool.false_eq_true, ↓reduceIte, tail_push]
      exact congrArg₂ (fun x y : ℚ => (x + y) / 2)
        (ih₁ n hn.1 (fun x k => g x (1 + k))) (ih₂ n hn.2 (fun x k => g x (1 + k)))

end CompilerLab.Coin
