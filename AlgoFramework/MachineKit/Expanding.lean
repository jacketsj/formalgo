import MachineKit.Pass

/-! Scalar expressions and simultaneous updates with inferred polynomial bounds.
The range of a local action composes with its enclosing metered control flow. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

/-- A scalar expression can enlarge its local value cap by an explicit envelope. -/
structure Value {A : Type} [Layout A] (limit : Nat) (f : A → Nat) where
  expr : Expr
  range : Envelope
  sound : ∀ {W x st}, Resident limit W x st →
    evalExpr (range.eval W 1) st.env expr = some (f x)

variable {A B C : Type} [Layout A] [Layout B] [Layout C] {limit : Nat}

/-- The enlarged cap retains a witness of the original represented state. -/
def At (limit : Nat) (range : Envelope) : Rep A :=
  fun V x st => ∃ W, Resident limit W x st ∧ V = range.eval W 1

theorem atResident {r : Envelope} {V : Nat} {x : A} {st : State}
    (hr : At (A := A) limit r V x st) : Resident limit V x st := by
  obtain ⟨W, h, rfl⟩ := hr
  exact h.widen (r.covers W 1)

/-- A previously cap-preserving scalar uses the identity envelope. -/
def Scalar.value {f : A → Nat} (a : Scalar (ready A limit) f) : Value limit f :=
  ⟨a.expr, .stable, a.sound⟩

namespace Value
variable {f g : A → Nat}

def promote (a : Value limit f) (r : Envelope)
    (le : ∀ W, a.range.eval W 1 ≤ r.eval W 1) : Scalar (At limit r) f where
  expr := a.expr
  sound := by
    intro V x st hr
    obtain ⟨W, h, rfl⟩ := hr
    exact widen_eval (a.sound h) (le W)

private def pack (r : Envelope) (a : Scalar (At limit r) f) : Value limit f where
  expr := a.expr
  range := r
  sound h := a.sound ⟨_, h, rfl⟩

def together (a : Value limit f) (b : Value limit g) (r : Envelope)
    (larger : ∀ W, (a.range.join b.range).eval W 1 ≤ r.eval W 1) :
    Scalar (At limit r) f × Scalar (At limit r) g :=
  ⟨a.promote r (fun W => (le_max_left _ _).trans (larger W)),
   b.promote r (fun W => (le_max_right _ _).trans (larger W))⟩

private theorem joinBound (a : Value limit f) (b : Value limit g)
    {W : Nat} {x : A} {st : State} (h : Resident limit W x st) :
    f x < (a.range.join b.range).eval W 1 ∧ g x < (a.range.join b.range).eval W 1 :=
  ⟨(evalExpr_lt (a.sound h)).trans_le (le_max_left _ _),
   (evalExpr_lt (b.sound h)).trans_le (le_max_right _ _)⟩

def add (a : Value limit f) (b : Value limit g) : Value limit (fun x => f x + g x) :=
  let r := (a.range.join b.range).thenDo .plus
  let pair := together a b r (fun W => Envelope.plus.covers ((a.range.join b.range).eval W 1) 1)
  pack r (pair.1.add pair.2 (by
    intro V x st hr
    obtain ⟨W, h, rfl⟩ := hr
    obtain ⟨hf, hg⟩ := joinBound a b h
    exact Nat.add_lt_add hf hg))

def mul (a : Value limit f) (b : Value limit g) : Value limit (fun x => f x * g x) :=
  let r := (a.range.join b.range).thenDo .square
  let pair := together a b r (fun W => Envelope.square.covers ((a.range.join b.range).eval W 1) 1)
  pack r (pair.1.mul pair.2 (by
    intro V x st hr
    obtain ⟨W, h, rfl⟩ := hr
    obtain ⟨hf, hg⟩ := joinBound a b h
    have hm := Nat.mul_le_mul hf.le hg.le
    change f x * g x < (a.range.join b.range).eval W 1 *
      (a.range.join b.range).eval W 1 + (a.range.join b.range).eval W 1
    omega))

/-- Adding a fixed constant increases the cap by a fixed amount per action. -/
def shift (a : Value limit f) (n : Nat) : Value limit (fun x => f x + n) :=
  let r := a.range.thenDo (.linear n)
  let s := a.promote r (fun _ => (Envelope.linear n).covers _ _)
  let lit : Scalar (At limit r) (fun _ => n) := Scalar.lit n (by
    intro V x st hr
    obtain ⟨W, h, rfl⟩ := hr
    have hw := h.one
    have hc := a.range.covers W 1
    change n < a.range.eval W 1 + n * 1
    omega)
  pack r (s.add lit (by
    intro V x st hr
    obtain ⟨W, h, rfl⟩ := hr
    have hv := evalExpr_lt (a.sound h)
    change f x + n < a.range.eval W 1 + n * 1
    simpa only [Nat.mul_one] using Nat.add_lt_add_right hv n))

def sub (a : Value limit f) (b : Value limit g) : Value limit (fun x => f x - g x) :=
  let r := a.range.join b.range
  let pair := together a b r (fun _ => le_rfl)
  pack r (pair.1.sub pair.2 (fun h => (atResident h).one))

def min (a : Value limit f) (b : Value limit g) : Value limit (fun x => min (f x) (g x)) :=
  let r := a.range.join b.range
  let pair := together a b r (fun _ => le_rfl)
  pack r (pair.1.min pair.2 (fun h => (atResident h).one))

def max (a : Value limit f) (b : Value limit g) : Value limit (fun x => max (f x) (g x)) :=
  let r := a.range.join b.range
  let pair := together a b r (fun _ => le_rfl)
  pack r (pair.1.max pair.2 (fun h => (atResident h).one))

def choose {p : A → Prop} [DecidablePred p] (test : Guard p (ready A limit))
    (a : Value limit f) (b : Value limit g) : Value limit (fun x => if p x then f x else g x) :=
  let r := a.range.join b.range
  let pair := together a b r (fun _ => le_rfl)
  let guard := test.weaken (atResident (r := r))
  pack r (guard.choose pair.1 pair.2 (fun h => (atResident h).one))

end Value

/-- Evaluate all fields in the original state, using a common enlarged cap. -/
structure Updates {A B : Type} [Layout A] [Layout B] (limit : Nat) (f : A → B) where
  exprs : List Expr
  range : Envelope
  sound : ∀ {W x st}, Resident limit W x st →
    evalExprs (range.eval W 1) st.env exprs = some (fields (f x))

def Terms.updates {f : A → B} (a : Terms (ready A limit) f) : Updates limit f :=
  ⟨a.exprs, .stable, a.sound⟩

def Value.updates {f : A → Nat} (a : Value limit f) : Updates limit f where
  exprs := [a.expr]
  range := a.range
  sound h := by
    change _ = some [f _]
    simp [evalExprs, a.sound h]

namespace Updates

def pair {f : A → B} {g : A → C} (a : Updates limit f) (b : Updates limit g) :
    Updates limit (fun x => (f x, g x)) where
  exprs := a.exprs ++ b.exprs
  range := a.range.join b.range
  sound h := eval_append (widen_evals (a.sound h) (le_max_left _ _))
    (widen_evals (b.sound h) (le_max_right _ _))

private def asTerms {f : A → B} (a : Updates limit f) : Terms (At limit a.range) f where
  exprs := a.exprs
  sound := by
    intro V x st h
    obtain ⟨W, hr, rfl⟩ := h
    exact a.sound hr

/-- Parallel assignment with a cap inferred from all updated fields. -/
def assign {f : A → B} (us : Updates limit f)
    (preserve : ∀ x, arrays (f x) = arrays x) : Pass (Kernel.act f) limit :=
  let implementation := us.asTerms.assignFrom (limit := limit) atResident preserve
  { stmt := implementation.stmt
    formed := implementation.formed
    factor := implementation.factor
    range := us.range
    sound := by
      intro W x y k st h hr
      change y = f x ∧ k = 1 at h
      obtain ⟨rfl, rfl⟩ := h
      exact implementation.sound ⟨rfl, rfl⟩ ⟨W, hr, rfl⟩ }

end Updates
end MachineKit.Control
