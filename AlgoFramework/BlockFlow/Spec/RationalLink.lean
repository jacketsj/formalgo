import BlockFlow.Spec.EvalGather

/-!
# Finite rational interpretation of scalar methods

Only rational scalar questions have finite exact answers here. The
nonlinear H/Hinv questions produce failure. A successful linked
rational computation therefore executes no such unsupported query.
The binary link relates an executable rational result to the exact
real interpretation, and composes over adaptive method binds.
-/

namespace BlockFlow.Spec

open Engine

/-- Exact finite rational replies for the basic scalar operations. -/
def replyRat : (q : OpQ ℚ) → Option (OpRet ℚ q)
  | .const c => some c
  | .add a b => some (a + b)
  | .sub a b => some (a - b)
  | .mul a b => some (a * b)
  | .div a b => some (a / b)
  | .abs a => some (|a| : ℚ)
  | .le a b => some (decide (a ≤ b))
  | .H _ => none
  | .Hinv _ => none

/-- Interpret the finite query path. -/
def evalRat {A : Type} (p : Method (OpRet ℚ) A) : Option A := p.interpret replyRat

-- Sketch: Applying the interpreter to a pure result yields a
-- successful option and performs no arithmetic.
@[simp] theorem evalRat_pure {A : Type} (a : A) :
    evalRat (pure a : Method (OpRet ℚ) A) = some a := rfl

-- Sketch: Interpreter composition preserves adaptive binds.
@[simp] theorem evalRat_bind {A B : Type} (p : Method (OpRet ℚ) A)
    (f : A → Method (OpRet ℚ) B) : evalRat (p >>= f) = (evalRat p).bind (fun a => evalRat (f a)) :=
  Method.interpret_bind p f replyRat

-- Sketch: An isolated query uses its specified finite rational reply.
@[simp] theorem evalRat_ask (q : OpQ ℚ) : evalRat (Method.ask q : Method (OpRet ℚ) _) = replyRat q :=
  Method.interpret_ask q replyRat

/-- Real-valued interpretation of a rational scalar. -/
def ScalarRep (a : ℚ) (b : ℝ) : Prop := (a : ℝ) = b

/-- A link between the same algorithm instantiated with rational
and real scalar values. The finite computation has a successful
result related to its exact mathematical evaluation. -/
def RatLink {A B : Type} (rep : A → B → Prop)
    (p : Method (OpRet ℚ) A) (q : Method (OpRet ℝ) B) : Prop :=
  ∃ a, evalRat p = some a ∧ rep a (evalExact q)

namespace RatLink

variable {A B C D : Type} {rep : A → B → Prop} {rel : C → D → Prop}

-- Sketch: The pure results are already related.
theorem pure {a : A} {b : B} (h : rep a b) : RatLink rep (Pure.pure a) (Pure.pure b) :=
  ⟨a, rfl, h⟩

-- Sketch: Follow the successful rational result from the first
-- method and apply the continuation link at its related real result.
theorem bind {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) B}
    (h : RatLink rep p q) {f : A → Method (OpRet ℚ) C} {g : B → Method (OpRet ℝ) D}
    (hk : ∀ a b, rep a b → RatLink rel (f a) (g b)) : RatLink rel (p >>= f) (q >>= g) := by
  obtain ⟨a, he, ha⟩ := h
  obtain ⟨c, hc, hr⟩ := hk a (evalExact q) ha
  exact ⟨c, by rw [evalRat_bind, he]; exact hc, by rw [evalExact_bind]; exact hr⟩

-- Sketch: Transport only the related result postcondition.
theorem mono {p : Method (OpRet ℚ) A} {q : Method (OpRet ℝ) B}
    (h : RatLink rep p q) {rep' : A → B → Prop} (hh : ∀ a b, rep a b → rep' a b) :
    RatLink rep' p q := by
  obtain ⟨a, he, ha⟩ := h
  exact ⟨a, he, hh _ _ ha⟩

-- Sketch: The successive finite and real fold accumulators remain
-- related because the local step preserves the representation.
theorem foldlM {E F : Type} {item : E → F → Prop}
    {step : A → E → Method (OpRet ℚ) A} {step' : B → F → Method (OpRet ℝ) B}
    (hs : ∀ a b e f, rep a b → item e f → RatLink rep (step a e) (step' b f))
    {a : A} {b : B} (hab : rep a b) {xs : List E} {ys : List F}
    (hxs : List.Forall₂ item xs ys) : RatLink rep (xs.foldlM step a) (ys.foldlM step' b) := by
  induction hxs generalizing a b with
  | nil => exact pure hab
  | @cons x y xs ys hxy ht ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (hs a b x y hab hxy).bind fun a b h => ih h

-- Sketch: Identical finite index lists are coupled pointwise.
theorem foldlM_same {E : Type} {step : A → E → Method (OpRet ℚ) A}
    {step' : B → E → Method (OpRet ℝ) B}
    (hs : ∀ a b e, rep a b → RatLink rep (step a e) (step' b e))
    {a : A} {b : B} (hab : rep a b) (xs : List E) :
    RatLink rep (xs.foldlM step a) (xs.foldlM step' b) := by
  induction xs generalizing a b with
  | nil => exact pure hab
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (hs a b x hab).bind fun a b h => ih h

end RatLink

-- Sketch: Each constant is exactly represented by its rational cast.
theorem ratLink_const (a : ℚ) : RatLink ScalarRep
    (Method.ask (OpQ.const (V := ℚ) a)) (Method.ask (OpQ.const (V := ℝ) a)) :=
  ⟨a, rfl, rfl⟩

-- Sketch: Rational casting preserves each field operation, including
-- total division at zero.
theorem ratLink_add {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y) :
    RatLink ScalarRep (Method.ask (OpQ.add a b)) (Method.ask (OpQ.add x y)) := by
  refine ⟨a + b, rfl, ?_⟩
  change ((a + b : ℚ) : ℝ) = x + y
  rw [Rat.cast_add, ha, hb]

theorem ratLink_sub {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y) :
    RatLink ScalarRep (Method.ask (OpQ.sub a b)) (Method.ask (OpQ.sub x y)) := by
  refine ⟨a - b, rfl, ?_⟩
  change ((a - b : ℚ) : ℝ) = x - y
  rw [Rat.cast_sub, ha, hb]

theorem ratLink_mul {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y) :
    RatLink ScalarRep (Method.ask (OpQ.mul a b)) (Method.ask (OpQ.mul x y)) := by
  refine ⟨a * b, rfl, ?_⟩
  change ((a * b : ℚ) : ℝ) = x * y
  rw [Rat.cast_mul, ha, hb]

theorem ratLink_div {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y) :
    RatLink ScalarRep (Method.ask (OpQ.div a b)) (Method.ask (OpQ.div x y)) := by
  refine ⟨a / b, rfl, ?_⟩
  change ((a / b : ℚ) : ℝ) = x / y
  rw [Rat.cast_div, ha, hb]

-- Sketch: The cast preserves absolute value.
theorem ratLink_abs {a : ℚ} {x : ℝ} (ha : ScalarRep a x) :
    RatLink ScalarRep (Method.ask (OpQ.abs a)) (Method.ask (OpQ.abs x)) := by
  refine ⟨|a|, rfl, ?_⟩
  change ((|a| : ℚ) : ℝ) = |x|
  rw [Rat.cast_abs, ha]

-- Sketch: Rational casting is order-reflecting, so comparisons
-- choose exactly the same branch in both computations.
theorem ratLink_le {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y) :
    RatLink Eq (Method.ask (OpQ.le a b)) (Method.ask (OpQ.le x y)) := by
  refine ⟨decide (a ≤ b), rfl, ?_⟩
  change decide (a ≤ b) = decide (x ≤ y)
  rw [← ha, ← hb]
  simp

end BlockFlow.Spec
