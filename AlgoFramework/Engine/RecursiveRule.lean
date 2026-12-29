import Engine.OperationLaw

/-! Keep a call's public predicates intact when simplifying the body of
a recursive procedure. Two-argument procedures can state and consume
their contracts directly on their two inputs. -/
namespace Engine.Equation
variable {A B : Type}

/-- The local proof at a recursive call. The client supplies one valid
input and receives one answer satisfying the postcondition. -/
def Return (pre : A → Prop) (post : A → B → Prop) (goal : B → Prop)
    (c : A) (resume : B → B) : Prop :=
  pre c ∧ ∀ y, post c y → goal (resume y)

/-- A presentation of the local step that only simplifies the outer
equation. In particular, a conjunction in a postcondition remains one
hypothesis, regardless of the simplifier's rules for implications. -/
def Check (pre : A → Prop) (post : A → B → Prop) (goal : B → Prop)
    (e : Equation A B) : Prop := e.Establishes pre post goal

variable {pre : A → Prop} {post : A → B → Prop} {goal : B → Prop}

@[simp] theorem check_done (v : B) :
    Check pre post goal (.done v) ↔ goal v := Iff.rfl

@[simp] theorem check_recur (c : A) (f : B → B) :
    Check pre post goal (.recur c f) ↔ Return pre post goal c f := Iff.rfl

end Engine.Equation

namespace Engine.Recursive
variable {A B C D : Type}

theorem verify {q : Recursive A B} [Inhabited B] {pre : A → Prop} {post : A → B → Prop}
    (body : ∀ x, pre x → (q.step x).Check pre post (post x)) :
    q.Correct pre post := contract body

variable [Inhabited C] {q : Recursive (A × B) C} {pre : A → B → Prop}
  {post : A → B → C → Prop}

/-- A curried specification on the mathematical arguments of a call. -/
def Correct₂ (q : Recursive (A × B) C) (pre : A → B → Prop) (post : A → B → C → Prop) :=
  ∀ a b, pre a b → post a b (q.eval (a,b))

theorem Correct₂.unary (h : q.Correct₂ pre post) :
    q.Correct (fun x => pre x.1 x.2) (fun x => post x.1 x.2) :=
  fun x hx => h x.1 x.2 hx

theorem verify₂ (body : ∀ a b, pre a b → (q.step (a,b)).Check
    (fun x => pre x.1 x.2) (fun x => post x.1 x.2) (post a b)) :
    q.Correct₂ pre post := by
  have h : q.Correct (fun x => pre x.1 x.2) (fun x => post x.1 x.2) :=
    verify (fun x => body x.1 x.2)
  exact fun a b => h (a,b)

theorem Correct₂.call (h : q.Correct₂ pre post) {a : A} {b : B} (hx : pre a b) :
    (q.call (a,b)).Ensures (fun y k => post a b y ∧ k = q.rank (a,b)) :=
  ⟨h a b hx, rfl⟩

theorem Correct₂.bind (h : q.Correct₂ pre post) {a : A} {b : B}
    (hx : pre a b) {f : C → Charged D} {goal : D → Nat → Prop}
    (next : ∀ y, post a b y → (f y).Ensures fun z k => goal z (q.rank (a,b) + k)) :
    (q.call (a,b) >>= f).Ensures goal :=
  Charged.use (h.call hx) next

end Engine.Recursive
