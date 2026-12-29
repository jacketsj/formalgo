import Engine.Procedure

/-! One recursive subproblem followed by an ordinary expression using
its answer. The expression is a function in the mathematics. To implement
it we retain the current argument and reconstruct the expression on
return. No higher-order value is required in a stored representation. -/
namespace Engine

/-- A local equation either gives an immediate answer or uses one
recursive result. -/
inductive Equation (A B : Type) where
  | done (b : B)
  | recur (child : A) (use : B → B)

namespace Equation
variable {A B : Type}

/-- A nonrecursive result has no decrease obligation. -/
def Below (rank : A → Nat) (n : Nat) : Equation A B → Prop
  | .done _ => True
  | .recur c _ => rank c < n

@[simp] theorem below_done (rank : A → Nat) (n : Nat) (b : B) :
    Below rank n (.done b) := trivial

@[simp] theorem below_recur (rank : A → Nat) (n : Nat) (c : A) (g : B → B) :
    Below rank n (.recur c g) ↔ rank c < n := Iff.rfl

def decide (x : A) : Equation A B → Decision A A B
  | .done y => .done y
  | .recur c _ => .next c x

def apply (v : B) : Equation A B → B
  | .done b => b
  | .recur _ g => g v

end Equation

structure Recursive (A B : Type) where
  step : A → Equation A B
  rank : A → Nat
  decrease : ∀ x, (step x).Below rank (rank x)

namespace Recursive
variable {A B : Type} (q : Recursive A B)

/-- The only information needed on return is the original argument. -/
def ranked : Ranked A A B where
  step x := (q.step x).decide x
  resume x b := (q.step x).apply b
  rank := q.rank
  drop := by
    intro x c f h
    have smaller := q.decrease x
    cases eq : q.step x with
    | done b => simp [eq, Equation.decide] at h
    | recur y g =>
      simp only [eq, Equation.decide, Decision.next.injEq] at h
      rw [eq] at smaller
      exact h.1 ▸ show q.rank y < q.rank x from smaller

/-- The induction hypothesis is available exactly for the chosen child. -/
@[elab_as_elim] theorem induct {motive : A → Prop}
    (done : ∀ x b, q.step x = .done b → motive x)
    (recur : ∀ x c g, q.step x = .recur c g → motive c → motive x)
    (x : A) : motive x := by
  induction x using q.ranked.induct with
  | done x b h =>
    cases eq : q.step x with
    | done y => exact done _ _ eq
    | recur c g => simp [ranked, eq, Equation.decide] at h
  | next x c f h ih =>
    cases eq : q.step x with
    | done b => simp [ranked, eq, Equation.decide] at h
    | recur y g =>
      simp only [ranked, eq, Equation.decide, Decision.next.injEq] at h
      exact recur _ _ _ eq (h.1.symm ▸ ih)

variable [Inhabited B]

def eval (x : A) : B := q.ranked.eval x

theorem eval_done {x : A} {b : B} (h : q.step x = .done b) :
    q.eval x = b := q.ranked.eval_done (by simp [ranked, h, Equation.decide])

theorem eval_recur {x y : A} {g : B → B} (h : q.step x = .recur y g) :
    q.eval x = g (q.eval y) := by
  have e : q.ranked.step x = .next y x := by simp [ranked, h, Equation.decide]
  exact (q.ranked.eval_next e).trans (by simp [ranked, h, Equation.apply, eval])

theorem unfold_eval (x : A) : q.eval x =
    match q.step x with
    | .done b => b
    | .recur c g => g (q.eval c) := by
  cases h : q.step x with
  | done b => exact q.eval_done h
  | recur c g => exact q.eval_recur h

/-- Call the same mathematical function inside a larger computation. -/
def call (x : A) : Charged B := q.ranked.call x

@[simp] theorem call_value (x : A) : (q.call x).value = q.eval x := rfl
@[simp] theorem call_cost (x : A) : (q.call x).cost = q.rank x := rfl

end Recursive
end Engine
