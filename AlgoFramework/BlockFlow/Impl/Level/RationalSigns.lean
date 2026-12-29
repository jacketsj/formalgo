import BlockFlow.Impl.Level.Node
import BlockFlow.Spec.RationalGather

/-!
# Eliminate deterministic scalar questions from a random level

At rational scalar type the supported requests have executable
finite answers. At real scalar type their exact mathematical
answers are pure. Lower both computations to the same sign-only
method. This provides a direct executable random path and a simple
coupling relation preserving the exact sequence of sign requests.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec Engine.Independent BlockFlow.Gen

/-- Fresh sign tape dimensions. -/
structure SignQuery where
  vertices : ℕ
  rounds : ℕ

abbrev SignRet (q : SignQuery) := List (Fin q.vertices → Bool)

/-- Actual finite scalar evaluation keeps only sign queries. A
nonrational question causes explicit optional failure. -/
def rationalSigns {A : Type} : Method (Ret ℚ) A → Method SignRet (Option A)
  | .done a => pure (some a)
  | .call (.scalar q) k => match replyRat q with
    | none => pure none
    | some x => rationalSigns (k x)
  | .call (.signs n T) k => .call ⟨n, T⟩ fun tape => rationalSigns (k tape)

/-- Exact real evaluation leaves the same sign interface. -/
noncomputable def realSigns {A : Type} : Method (Ret ℝ) A → Method SignRet A
  | .done a => pure a
  | .call (.scalar q) k => realSigns (k (evalOp q))
  | .call (.signs n T) k => .call ⟨n, T⟩ fun tape => realSigns (k tape)

/-- Bind a successfully evaluated rational computation and propagate
its failure before making any further sign requests. -/
def signBind {A B : Type} (p : Method SignRet (Option A))
    (f : A → Method SignRet (Option B)) : Method SignRet (Option B) :=
  p >>= fun a => match a with | none => pure none | some x => f x

-- Sketch: On each supported scalar answer or sign tape follow the
-- continuation. An unsupported scalar answer causes immediate failure.
theorem rationalSigns_bind {A B : Type} (p : Method (Ret ℚ) A) (f : A → Method (Ret ℚ) B) :
    rationalSigns (p >>= f) = signBind (rationalSigns p) (fun a => rationalSigns (f a)) := by
  induction p with
  | done a => rfl
  | call q k ih =>
    cases q with
    | scalar q =>
      change rationalSigns (.call (.scalar q) (fun x => k x >>= f)) = _
      simp only [rationalSigns]
      cases h : replyRat q with
      | none => rfl
      | some x => exact ih x
    | signs n T =>
      change Method.call (R := SignRet) ⟨n,T⟩ (fun tape => rationalSigns (k tape >>= f)) =
        Method.call (R := SignRet) ⟨n,T⟩ (fun tape => signBind (rationalSigns (k tape)) (fun a => rationalSigns (f a)))
      exact congrArg (Method.call (R := SignRet) ⟨n,T⟩) (funext ih)

-- Sketch: Exact scalar elimination and sign queries both preserve binds.
theorem realSigns_bind {A B : Type} (p : Method (Ret ℝ) A) (f : A → Method (Ret ℝ) B) :
    realSigns (p >>= f) = realSigns p >>= fun a => realSigns (f a) := by
  induction p with
  | done a => rfl
  | call q k ih =>
    cases q with
    | scalar q => exact ih (evalOp q)
    | signs n T =>
      change Method.call (R := SignRet) ⟨n,T⟩ (fun tape => realSigns (k tape >>= f)) =
        Method.call (R := SignRet) ⟨n,T⟩ (fun tape => realSigns (k tape) >>= fun a => realSigns (f a))
      exact congrArg (Method.call (R := SignRet) ⟨n,T⟩) (funext ih)

-- Sketch: A lifted scalar method has no sign questions; evaluate
-- its basic operations in the finite interpreter.
theorem rationalSigns_lift {A : Type} (p : Method (OpRet ℚ) A) :
    rationalSigns (liftScalar p) = pure (evalRat p) := by
  induction p with
  | done a => rfl
  | call q k ih =>
    change rationalSigns (.call (.scalar q) (fun x => liftScalar (k x))) = _
    simp only [rationalSigns]
    cases h : replyRat q with
    | none => simp [evalRat, Method.interpret, h]
    | some x => simpa [evalRat, Method.interpret, h] using ih x

-- Sketch: In the real interpretation a scalar lift is pure exact evaluation.
theorem realSigns_lift {A : Type} (p : Method (OpRet ℝ) A) :
    realSigns (liftScalar p) = pure (evalExact p) := by
  induction p with
  | done a => rfl
  | call q k ih => exact ih (evalOp q)

/-- The remaining two sign-only methods have identical queries and
related successful outputs at each terminal. -/
inductive SignLink {A B : Type} (rep : A → B → Prop) :
    Method SignRet (Option A) → Method SignRet B → Prop where
  | done {a b} : rep a b → SignLink rep (.done (some a)) (.done b)
  | call {q k k'} : (∀ tape : SignRet q, SignLink rep (k tape) (k' tape)) →
      SignLink rep (.call q k) (.call q k')

/-- Representation of the level methods after scalar elimination. -/
def LevelLink {A B : Type} (rep : A → B → Prop) (p : Method (Ret ℚ) A) (q : Method (Ret ℝ) B) : Prop :=
  SignLink rep (rationalSigns p) (realSigns q)

namespace SignLink

variable {A B C D : Type} {rep : A → B → Prop} {rel : C → D → Prop}

-- Sketch: On every shared sign reply apply the inductive bind;
-- the successful terminal supplies the related continuation input.
theorem bind {p : Method SignRet (Option A)} {q : Method SignRet B} (h : SignLink rep p q)
    {f : A → Method SignRet (Option C)} {g : B → Method SignRet D}
    (hk : ∀ a b, rep a b → SignLink rel (f a) (g b)) :
    SignLink rel (signBind p f) (q >>= g) := by
  induction h with
  | done hab => exact hk _ _ hab
  | call h ih => exact .call ih

-- Sketch: At every terminal equality gives the exact corresponding
-- result. The identical query and continuation equality yield
-- equality of the entire sign-only method, with successful wrapping.
theorem eq {p : Method SignRet (Option A)} {q : Method SignRet A} (h : SignLink Eq p q) :
    p = some <$> q := by
  induction h with
  | done h => cases h; rfl
  | call h ih => exact congrArg (Method.call _) (funext ih)

end SignLink

namespace LevelLink

variable {A B C D : Type} {rep : A → B → Prop} {rel : C → D → Prop}

-- Sketch: A lifted successful scalar link becomes a related pure terminal.
theorem lift {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) B} (h : RatLink rep p q) :
    LevelLink rep (liftScalar p) (liftScalar q) := by
  obtain ⟨a, he, hr⟩ := h
  unfold LevelLink
  rw [rationalSigns_lift, realSigns_lift, he]
  exact .done hr

-- Sketch: Both pure outputs are already related.
theorem pure {a : A} {b : B} (h : rep a b) : LevelLink rep (Pure.pure a) (Pure.pure b) :=
  .done h

-- Sketch: The fresh sign query is identical and every returned tape
-- is related by equality.
theorem signs (n T : ℕ) : LevelLink Eq
    (Method.ask (R := Ret ℚ) (.signs n T)) (Method.ask (R := Ret ℝ) (.signs n T)) :=
  .call fun _ => .done rfl

-- Sketch: Lowering commutes with each bind, then apply sign coupling.
theorem bind {p : Method (Ret ℚ) A} {q : Method (Ret ℝ) B} (h : LevelLink rep p q)
    {f : A → Method (Ret ℚ) C} {g : B → Method (Ret ℝ) D}
    (hk : ∀ a b, rep a b → LevelLink rel (f a) (g b)) : LevelLink rel (p >>= f) (q >>= g) := by
  unfold LevelLink at *
  rw [rationalSigns_bind, realSigns_bind]
  exact h.bind hk

end LevelLink

/-- Interpret the sign-only interface with independent uniform tapes. -/
noncomputable def signProvide (q : SignQuery) : PMF (SignRet q) :=
  tapePMF (Law.uniform (Fin q.vertices → Bool)) q.rounds

-- Sketch: Exact scalar replies are pure, and the remaining sign
-- calls have exactly the original independent tape law.
theorem realSigns_law {A : Type} (p : Method (Ret ℝ) A) :
    (realSigns p).interpret signProvide = p.interpret provide := by
  induction p with
  | done a => rfl
  | call q k ih =>
    cases q with
    | scalar q =>
      change (realSigns (k (evalOp q))).interpret signProvide = (PMF.pure (evalOp q)).bind _
      rw [PMF.pure_bind]
      exact ih _
    | signs n T =>
      change (signProvide ⟨n,T⟩).bind (fun tape => (realSigns (k tape)).interpret signProvide) =
        (signProvide ⟨n,T⟩).bind (fun tape => (k tape).interpret provide)
      exact congrArg (fun f => (signProvide ⟨n,T⟩).bind f) (funext ih)

end BlockFlow.Impl.Level
