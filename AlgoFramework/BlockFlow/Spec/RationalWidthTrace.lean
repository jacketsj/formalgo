import BlockFlow.Spec.RationalPost
import BlockFlow.Gen.RationalWidth

/-!
# Exact rational query traces

Track the actual rational replies through an adaptive method.
Every query on this path has an operand-width bound, including
constant numerators and denominators. Unsupported nonlinear queries
are excluded by the trace property itself. Postconditions on results
are carried independently by the existing RatPost combinators.
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Gen

variable {A B : Type}

/-- All actual queries obey the predicate and return a supported
finite reply. The check follows only the chosen rational answer. -/
def RatTrace (P : OpQ ℚ → Prop) : Method (OpRet ℚ) A → Prop
  | .done _ => True
  | .call q k => P q ∧ ∃ x, replyRat q = some x ∧ RatTrace P (k x)

/-- Canonical rational operands fit the width. -/
def OpWidth (bits : ℕ) : OpQ ℚ → Prop
  | .const a | .abs a => RatWidth bits a
  | .add a b | .sub a b | .mul a b | .div a b | .le a b =>
    RatWidth bits a ∧ RatWidth bits b
  | .H _ | .Hinv _ => False

/-- Uniform bound on the canonical input fields of every actual
rational query. The unreduced arithmetic temporaries have a separate
constant-factor expansion bound. -/
abbrev RatWidthTrace (bits : ℕ) (p : Method (OpRet ℚ) A) : Prop :=
  RatTrace (OpWidth bits) p

namespace RatTrace

variable {P Q : OpQ ℚ → Prop} {p : Method (OpRet ℚ) A}

-- Sketch: A pure result makes no numerical requests.
theorem pure (a : A) : RatTrace P (.done a) := trivial

-- Sketch: Each checked query preserves support under implication.
theorem mono (h : RatTrace P p) (hp : ∀ q, P q → Q q) :
    RatTrace Q p := by
  induction p with
  | done => trivial
  | call q k ih =>
    obtain ⟨hq,x,hx,hrest⟩ := h
    exact ⟨hp q hq, x,hx,ih x hrest⟩

-- Sketch: Following the actual rational answers leads to a
-- successful result whenever the trace holds.
theorem total (h : RatTrace P p) : ∃ a, evalRat p = some a := by
  induction p with
  | done a => exact ⟨a,rfl⟩
  | call q k ih =>
    obtain ⟨_,x,hx,hrest⟩ := h
    obtain ⟨a,ha⟩ := ih x hrest
    exact ⟨a, by change (replyRat q >>= fun y => evalRat (k y)) = _; rw [hx]; exact ha⟩

-- Sketch: A single scalar query followed by a terminal uses
-- precisely its specified finite reply.
theorem ask {q : OpQ ℚ} {x : OpRet ℚ q} (hq : P q)
    (hx : replyRat q = some x) : RatTrace P (Method.ask q) :=
  ⟨hq,x,hx,trivial⟩

-- Sketch: The first trace chooses its unique successful result.
-- Only that result must satisfy the continuation's trace.
theorem bind (h : RatTrace P p) {post : A → Prop} (hp : RatPost p post)
    {f : A → Method (OpRet ℚ) B} (hk : ∀ a, post a → RatTrace P (f a)) :
    RatTrace P (p >>= f) := by
  induction p with
  | done a => exact hk a (hp a rfl)
  | call q k ih =>
    obtain ⟨hq,x,hx,hrest⟩ := h
    exact ⟨hq, x, hx, ih x hrest (fun a ha =>
      hp a (by change (replyRat q >>= fun y => evalRat (k y)) = _; rw [hx]; exact ha))⟩

-- Sketch: A known exact query result supplies the continuation
-- directly, without repeating the rational interpreter.
theorem atValue (h : RatTrace P p) {a : A} (ha : evalRat p = some a)
    {f : A → Method (OpRet ℚ) B} (hf : RatTrace P (f a)) :
    RatTrace P (p >>= f) := by
  refine h.bind (post := fun x => x = a) (fun x hx => Option.some.inj (hx.symm.trans ha)) ?_
  intro x hx
  subst x
  exact hf

-- Sketch: Preserve the loop invariant on each visited prefix.
theorem fold {ι : Type} {step : A → ι → Method (OpRet ℚ) A}
    {inv : A → Prop} (h : ∀ a x, inv a → RatTrace P (step a x))
    (hp : ∀ a x, inv a → RatPost (step a x) inv)
    {a : A} (ha : inv a) (xs : List ι) : RatTrace P (xs.foldlM step a) := by
  induction xs generalizing a with
  | nil => exact pure a
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (h a x ha).bind (hp a x ha) fun _ hb => ih hb

-- Sketch: Each gather step invokes only its own checked indexed
-- method, and the pure writes make no scalar queries.
theorem gather [Inhabited A] {n : ℕ} {f : Fin n → Method (OpRet ℚ) A}
    (h : ∀ i, RatTrace P (f i)) : RatTrace P (Method.gather f) := by
  rw [Method.gather_eq]
  apply fold (inv := fun _ => True)
  · intro a i _
    exact (h i).bind (fun _ _ => trivial) fun _ _ => pure _
  · intro a i _
    exact fun _ _ => trivial
  · trivial

end RatTrace

-- Sketch: Enlarge the power-of-two envelope.
theorem ratWidth_mono {k l : ℕ} {q : ℚ} (h : RatWidth k q) (hk : k ≤ l) :
    RatWidth l q := ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) hk),
      h.2.trans_le (Nat.pow_le_pow_right (by decide) hk)⟩

-- Sketch: Every operand bound survives the wider envelope.
theorem ratWidthTrace_mono {k l : ℕ} {p : Method (OpRet ℚ) A}
    (h : RatWidthTrace k p) (hk : k ≤ l) : RatWidthTrace l p := by
  apply h.mono
  intro q hq
  cases q <;> simp only [OpWidth] at *
  all_goals first
    | exact ratWidth_mono hq hk
    | exact ⟨ratWidth_mono hq.1 hk, ratWidth_mono hq.2 hk⟩
    | contradiction

-- Sketch: Each supported basic operation has a finite exact reply;
-- a width-checked query is necessarily supported.
theorem ratWidthTrace_ask (bits : ℕ) (q : OpQ ℚ) (h : OpWidth bits q) :
    RatWidthTrace bits (Method.ask q) := by
  cases q <;> first
    | exact RatTrace.ask h rfl
    | exact False.elim h

end BlockFlow.Spec
