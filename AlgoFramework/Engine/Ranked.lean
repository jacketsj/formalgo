import Engine.RecursiveDecision

/-! A ranked decision specifies a total recursive function. Its termination
argument is supplied once and shared by its equations, induction principle,
and executable descent and unwind plan. -/

namespace Engine

structure Ranked (A F B : Type) where
  step : A → Decision A F B
  resume : F → B → B
  rank : A → Nat
  drop : ∀ a b f, step a = .next b f → rank b < rank a

namespace Ranked

variable {A F B : Type} (q : Ranked A F B)

/-- Prove a local contract using the rank decrease already supplied by the
recursive function. -/
theorem contract {valid : A → Prop} {post : A → B → Prop}
    (done : ∀ a b, valid a → q.step a = .done b → post a b)
    (next : ∀ a c f, valid a → q.step a = .next c f →
      valid c ∧ (∀ b, post c b → post a (q.resume f b))) :
    Decision.Contract q.step q.resume valid post q.rank where
  done := done
  next a c f ha hs := ⟨(next a c f ha hs).1, q.drop a c f hs, (next a c f ha hs).2⟩

private theorem totalContract :
    Decision.Contract q.step q.resume (fun _ => True) (fun _ _ => True) q.rank :=
  q.contract (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩)

/-- Induct along the recursive calls of the decision, keeping the decision
itself available in each case. -/
@[elab_as_elim] theorem induct {motive : A → Prop}
    (done : ∀ a b, q.step a = .done b → motive a)
    (next : ∀ a c f, q.step a = .next c f → motive c → motive a)
    (a : A) : motive a := by
  suffices h : ∀ n a, q.rank a = n → motive a from h _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha
    cases h : q.step a with
    | done b => exact done a b h
    | next c f =>
      have hc := q.drop a c f h
      exact next a c f h (ih _ (by omega) _ rfl)

variable [Inhabited B]

/-- The mathematical function associated with the ranked decision. -/
def eval (a : A) : B := Decision.eval q.step q.resume q.rank a

theorem eval_done {a : A} {b : B} (h : q.step a = .done b) : q.eval a = b :=
  Decision.eval_done h

theorem eval_next {a c : A} {f : F} (h : q.step a = .next c f) :
    q.eval a = q.resume f (q.eval c) :=
  q.totalContract.eval_next trivial h

/-- Unfold one recursive decision without exposing the bounded evaluator. -/
theorem unfold_eval (a : A) : q.eval a =
    match q.step a with
    | .done b => b
    | .next c f => q.resume f (q.eval c) := by
  cases h : q.step a with
  | done b => exact q.eval_done h
  | next c f => exact q.eval_next h

variable [Inhabited A] [Inhabited F]

/-- Every argument is valid for the ranked decision's recursion plan. -/
theorem solves : (Recursion.ofDecision q.step q.resume).Solves (fun _ => True) q.eval q.rank :=
  q.totalContract.solves

/-- Execute the ranked function with work bounded by its supplied rank. -/
def algorithm : Algorithm q.eval := q.totalContract.algorithm

end Ranked

end Engine
