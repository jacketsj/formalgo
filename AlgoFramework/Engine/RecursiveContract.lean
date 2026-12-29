import Engine.Recursive
import Engine.PricedSimulation

/-! Prove a recursive operation by inspecting the body once. The recursive
call is seen through its public contract. There are no equations for the
stack or the internal evaluator in an author's proof. -/
namespace Engine.Equation
variable {A B : Type}

/-- Conditions sufficient for a single call in a larger argument. -/
def Establishes (valid : A → Prop) (post : A → B → Prop) (goal : B → Prop) :
    Equation A B → Prop
  | .done b => goal b
  | .recur c use => valid c ∧ ∀ y, post c y → goal (use y)

variable {valid : A → Prop} {post : A → B → Prop} {goal : B → Prop}

@[simp] theorem establishes_done (b : B) :
    Establishes valid post goal (.done b) ↔ goal b := Iff.rfl

@[simp] theorem establishes_recur (c : A) (f : B → B) :
    Establishes valid post goal (.recur c f) ↔
      valid c ∧ ∀ y, post c y → goal (f y) := Iff.rfl

end Engine.Equation

namespace Engine.Recursive
variable {A B : Type} {q : Recursive A B} {valid : A → Prop} {post : A → B → Prop}

/-- A modular guarantee to use in another proof. -/
def Correct [Inhabited B] (q : Recursive A B) (valid : A → Prop) (post : A → B → Prop) :=
  ∀ x, valid x → post x (q.eval x)

variable [Inhabited B]

theorem contract (localStep : ∀ x, valid x →
    (q.step x).Establishes valid post (post x)) : q.Correct valid post := by
  intro x
  induction x using q.induct with
  | done x b h =>
    intro hx
    rw [q.eval_done h]
    simpa only [h, Equation.establishes_done] using localStep x hx
  | recur x c f h ih =>
    intro hx
    have e := localStep x hx
    rw [h, Equation.establishes_recur] at e
    rw [q.eval_recur h]
    exact e.2 _ (ih e.1)

theorem Correct.call (h : q.Correct valid post) {x : A} (hx : valid x) :
    (q.call x).Ensures (fun b k => post x b ∧ k = q.rank x) :=
  ⟨h x hx, rfl⟩

theorem Correct.weaken {allowed : A → Prop} {goal : A → B → Prop} (h : q.Correct valid post)
    (sub : ∀ x, allowed x → valid x) (imp : ∀ x b, allowed x → post x b → goal x b) :
    q.Correct allowed goal :=
  fun x hx => imp x _ hx (h x (sub x hx))

end Engine.Recursive

namespace Engine.Equation
variable {A B : Type}

/-- Interpret a single recursive equation with an arbitrary answer
function for its recursive call. -/
def plug (answer : A → B) : Equation A B → B
  | .done b => b
  | .recur c f => f (answer c)

@[simp] theorem plug_done (answer : A → B) (b : B) :
    plug answer (.done b) = b := rfl

@[simp] theorem plug_recur (answer : A → B) (c : A) (f : B → B) :
    plug answer (.recur c f) = f (answer c) := rfl

end Engine.Equation

namespace Engine.Recursive
variable {A B : Type} [Inhabited B] (q : Recursive A B)

/-- The mathematical answer is unique. It is enough to substitute the
candidate answer in the body once. -/
theorem eval_eq (answer : A → B)
    (law : ∀ x, (q.step x).plug answer = answer x) (x : A) :
    q.eval x = answer x := by
  induction x using q.induct with
  | done x b h =>
    rw [q.eval_done h]
    simpa only [h, Equation.plug_done] using law x
  | recur x c f h ih =>
    rw [q.eval_recur h, ih]
    simpa only [h, Equation.plug_recur] using law x

end Engine.Recursive
