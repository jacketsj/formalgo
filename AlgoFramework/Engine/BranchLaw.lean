import Engine.RecursiveRule

/-! Local branch laws and call rules for pair-valued procedures. -/
namespace Engine.Equation

variable {A B : Type}

theorem below_ite (rank : A → Nat) (n : Nat) (p : Prop) [Decidable p]
    (a b : Equation A B) :
    (if p then a else b).Below rank n ↔ (p → a.Below rank n) ∧ (¬ p → b.Below rank n) := by
  by_cases hp : p <;> simp [hp]

theorem below_cond (rank : A → Nat) (n : Nat) (p : Bool)
    (a b : Equation A B) :
    (bif p then a else b).Below rank n ↔ (p → a.Below rank n) ∧ (¬ p → b.Below rank n) := by
  cases p <;> simp

end Engine.Equation

namespace Engine.Recursive

variable {A B C D E : Type} [Inhabited (C × D)]
  {q : Recursive (A × B) (C × D)} {pre : A → B → Prop}

/-- Pass the two outputs of a call to the continuation separately. -/
theorem Correct₂.bindPair {post : A → B → C × D → Prop} (h : q.Correct₂ pre post)
    {a : A} {b : B} (hx : pre a b) {f : C × D → Charged E} {goal : E → Nat → Prop}
    (next : ∀ l r, post a b (l, r) → (f (l, r)).Ensures fun z k => goal z (q.rank (a, b) + k)) :
    (q.call (a, b) >>= f).Ensures goal := by
  apply h.bind hx
  rintro ⟨l,r⟩
  exact next l r

/-- A curried output predicate lifted to a predicate on a pair.
Keeping this predicate named allows the call rules to infer its curried form. -/
def pairPost (post : A → B → C → D → Prop) (a : A) (b : B) (z : C × D) : Prop :=
  post a b z.1 z.2

/-- Verify a pair-valued procedure with a curried output predicate. -/
theorem verifyParts {post : A → B → C → D → Prop}
    (body : ∀ a b, pre a b → (q.step (a, b)).Check
      (fun x => pre x.1 x.2) (fun x => pairPost post x.1 x.2) (pairPost post a b)) :
    q.Correct₂ pre (pairPost post) :=
  verify₂ body

/-- A curried postcondition on both outputs of a pair-valued call. -/
theorem Correct₂.bindParts {post : A → B → C → D → Prop}
    (h : q.Correct₂ pre (pairPost post))
    {a : A} {b : B} (hx : pre a b) {f : C × D → Charged E} {goal : E → Nat → Prop}
    (next : ∀ l r, post a b l r → (f (l, r)).Ensures fun z k => goal z (q.rank (a, b) + k)) :
    (q.call (a, b) >>= f).Ensures goal :=
  h.bindPair hx next

section

variable {post : A → B → C → D → Prop}

example {post' : A → B → C → D → Prop}
    (h : q.Correct₂ pre (pairPost (fun a b l r => post a b l r ∧ post' a b l r)))
    {a : A} {b : B} (hx : pre a b) {f : C × D → Charged E} {goal : E → Nat → Prop}
    (next : ∀ l r, post a b l r ∧ post' a b l r →
      (f (l, r)).Ensures fun z k => goal z (q.rank (a, b) + k)) :
    (q.call (a, b) >>= f).Ensures goal := by
  apply h.bindParts
  · exact hx
  · intro l r hp
    exact next l r hp

end

end Engine.Recursive

