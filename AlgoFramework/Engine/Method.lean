import Mathlib.Data.Nat.Basic

/-! A paper algorithm can use an oracle by its promise alone. A question q
has a type of admissible replies R q. In particular that type can carry a
feasibility proof, an error guarantee, or a certificate of nonexistence.
No enumeration, deterministic choice, state representation or price is
required to write a method or establish its postcondition. -/
namespace Engine

inductive Method {Q : Type} (R : Q → Type) (A : Type) where
  | done (answer : A)
  | call (q : Q) (continueWith : R q → Method R A)

namespace Method
variable {Q J L A B C : Type} {R : Q → Type} {T : J → Type} {U : L → Type}

def ask (q : Q) : Method R (R q) := .call q .done

def thenDo (f : A → Method R B) : Method R A → Method R B
  | .done x => f x
  | .call q k => .call q fun a => thenDo f (k a)

instance : Monad (Method R) where
  pure := .done
  bind p f := thenDo f p

instance : LawfulMonad (Method R) := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  · intro α p
    induction p with
    | done => rfl
    | call q k ih => exact congrArg (Method.call q) (funext ih)
  · intros; rfl
  · intro α β γ p f g
    induction p with
    | done => rfl
    | call q k ih => exact congrArg (Method.call q) (funext ih)

/-- A reduction answers each source question by a method using the next
interface. Linking substitutes calls, including those chosen adaptively. -/
abbrev Reduction (R : Q → Type) (T : J → Type) := ∀ q, Method T (R q)

def link (impl : Reduction R T) : Method R A → Method T A
  | .done x => .done x
  | .call q k => (impl q).thenDo fun x => link impl (k x)

/-- Any sequence of admissible answers suffices, including inconsistent tie
breaking on repeated questions. -/
def Ensures (p : Method R A) (goal : A → Prop) : Prop :=
  match p with
  | .done x => goal x
  | .call _ k => ∀ x, (k x).Ensures goal

theorem Ensures.weaken {p : Method R A} {P P' : A → Prop} (h : p.Ensures P)
    (imp : ∀ a, P a → P' a) : p.Ensures P' := by
  induction p with
  | done a => exact imp a h
  | call q k ih => exact fun x => ih x (h x)

@[simp] theorem ensures_pure (x : A) (P : A → Prop) :
    (pure x : Method R A).Ensures P ↔ P x := Iff.rfl

@[simp] theorem ensures_ask (q : Q) (P : R q → Prop) :
    (ask q : Method R (R q)).Ensures P ↔ ∀ x, P x := Iff.rfl

@[simp] theorem ensures_bind (p : Method R A) (f : A → Method R B) (P : B → Prop) :
    (p >>= f).Ensures P ↔ p.Ensures (fun a => (f a).Ensures P) := by
  induction p with
  | done => exact Iff.rfl
  | call q k ih => exact forall_congr' ih

theorem any_reply (p : Method R A) (P : A → Prop) (all : ∀ a, P a) : p.Ensures P := by
  induction p with
  | done x => exact all x
  | call q k ih => exact ih

theorem Ensures.link {p : Method R A} {P : A → Prop} (h : p.Ensures P)
    (impl : Reduction R T) : (p.link impl).Ensures P := by
  induction p with
  | done => exact h
  | call q k ih =>
    exact (ensures_bind (impl q) (fun x => (k x).link impl) P).mpr
      (any_reply _ _ (fun x => ih x (h x)))

/-- Export a separately proved postcondition as the reply type of a subroutine. -/
def certify (p : Method R A) {P : A → Prop} (h : p.Ensures P) : Method R {x // P x} :=
  match p with
  | .done x => .done ⟨x,h⟩
  | .call q k => .call q fun x => (k x).certify (h x)

@[simp] theorem link_ask (q : Q) (impl : Reduction R T) :
    (ask q : Method R (R q)).link impl = impl q := by
  exact bind_pure (impl q)

theorem link_bind (p : Method R A) (f : A → Method R B) (impl : Reduction R T) :
    (p >>= f).link impl = (p.link impl >>= fun x => (f x).link impl) := by
  induction p with
  | done => rfl
  | call q k ih =>
    change (impl q >>= fun x => (k x >>= f).link impl) =
      ((impl q >>= fun x => (k x).link impl) >>= fun a => (f a).link impl)
    rw [bind_assoc]
    exact congrArg (thenDo · (impl q)) (funext ih)

theorem link_link (p : Method R A) (f : Reduction R T) (g : Reduction T U) :
    (p.link f).link g = p.link (fun q => (f q).link g) := by
  induction p with
  | done => rfl
  | call q k ih =>
    change (f q >>= fun x => (k x).link f).link g =
      ((f q).link g >>= fun x => (k x).link (fun i => (f i).link g))
    rw [link_bind]
    exact congrArg (thenDo · ((f q).link g)) (funext ih)

@[simp] theorem ensures_map (f : A → B) (p : Method R A) (P : B → Prop) :
    (f <$> p).Ensures P ↔ p.Ensures (fun x => P (f x)) := by
  rw [← bind_pure_comp, ensures_bind]
  simp

section Interpretation
variable {M : Type → Type} [Monad M]

def interpret (p : Method R A) (provide : ∀ q, M (R q)) : M A :=
  match p with
  | .done a => pure a
  | .call q k => provide q >>= fun x => (k x).interpret provide

@[simp] theorem interpret_ask [LawfulMonad M] (q : Q) (provide : ∀ q, M (R q)) :
    (ask q).interpret provide = provide q := bind_pure _

@[simp] theorem interpret_bind [LawfulMonad M] (p : Method R A) (f : A → Method R B)
    (provide : ∀ q, M (R q)) :
    (p >>= f).interpret provide =
      (p.interpret provide >>= fun x => (f x).interpret provide) := by
  induction p with
  | done a => exact (pure_bind a (fun x => (f x).interpret provide)).symm
  | call q k ih =>
    change (provide q >>= fun x => (k x >>= f).interpret provide) =
      ((provide q >>= fun x => (k x).interpret provide) >>= _)
    simp only [bind_assoc,ih]

/-- A reduction followed by an interpretation can be fused at each call. -/
theorem interpret_link [LawfulMonad M] {J : Type} {T : J → Type} (p : Method R A)
    (impl : Reduction R T) (provide : ∀ j, M (T j)) :
    (p.link impl).interpret provide =
      p.interpret (fun q => (impl q).interpret provide) := by
  induction p with
  | done => rfl
  | call q k ih =>
    change (impl q >>= fun x => (k x).link impl).interpret provide = _
    rw [interpret_bind]
    exact congrArg (fun f => (impl q).interpret provide >>= f) (funext ih)

end Interpretation

/-- Simulate a mathematical fold through an arbitrary representation
relation. The invariant can record the whole prefix, or just a summary. -/
theorem foldlM {M : Type} {step : B → A → Method R B}
    (update : M → A → M) (inv : M → B → Prop)
    (localStep : ∀ m b a, inv m b → (step b a).Ensures (inv (update m a)))
    {m : M} {b : B} (init : inv m b) (xs : List A) :
    (xs.foldlM step b).Ensures (inv (xs.foldl update m)) := by
  induction xs generalizing m b with
  | nil => exact init
  | cons x xs ih =>
    rw [List.foldlM_cons,ensures_bind]
    exact (localStep _ _ _ init).weaken fun _ h => ih h

end Method
end Engine
