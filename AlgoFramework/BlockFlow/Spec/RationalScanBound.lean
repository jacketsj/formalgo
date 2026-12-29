import BlockFlow.Spec.RationalWidthTrace
import BlockFlow.Gen.GridBound

/-!
# Count-indexed width bounds for sparse folds

A magnitude bound can grow with the visited prefix while its common
denominator remains fixed. The enclosing list length fixes the
uniform query width used throughout the scan.
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Gen

variable {A X : Type} {P : OpQ ℚ → Prop}

/-- A trace and its successful terminal postcondition. -/
def RatBounded (P : OpQ ℚ → Prop) (p : Method (OpRet ℚ) A) (post : A → Prop) : Prop :=
  RatTrace P p ∧ RatPost p post

namespace RatBounded

variable {B : Type} {p : Method (OpRet ℚ) A} {post : A → Prop}

-- Sketch: A checked pure output incurs no numerical asks.
theorem pure {a : A} (h : post a) : RatBounded P (.done a) post :=
  ⟨RatTrace.pure _,RatPost.pure h⟩

-- Sketch: Compose both the actual query trace and the exact
-- terminal postcondition through the same successful continuation.
theorem bind (h : RatBounded P p post) {f : A → Method (OpRet ℚ) B}
    {Q : B → Prop} (hk : ∀ a, post a → RatBounded P (f a) Q) :
    RatBounded P (p >>= f) Q :=
  ⟨h.1.bind h.2 fun a ha => (hk a ha).1, h.2.bind fun a ha => (hk a ha).2⟩

-- Sketch: Weaken only the terminal invariant.
theorem mono (h : RatBounded P p post) {Q : A → Prop} (hq : ∀ a, post a → Q a) :
    RatBounded P p Q := ⟨h.1,h.2.mono hq⟩

-- Sketch: One exact scalar reply supplies a known terminal.
theorem ask {q : OpQ ℚ} (h : P q) {x : OpRet ℚ q} (hx : replyRat q = some x) :
    RatBounded P (Method.ask q) (fun a => a = x) := by
  refine ⟨RatTrace.ask h hx, ?_⟩
  intro a ha
  exact Option.some.inj ((evalRat_ask q ▸ ha).symm.trans hx)

-- Sketch: At each indexed step preserve the next-prefix invariant;
-- use the enclosing list length to keep the uniform trace bound.
theorem foldCount {step : A → X → Method (OpRet ℚ) A} {inv : ℕ → A → Prop}
    (N i : ℕ) (xs : List X) (hN : i + xs.length ≤ N)
    (hstep : ∀ j < N, ∀ a x, inv j a → RatBounded P (step a x) (inv (j+1)))
    {a : A} (ha : inv i a) :
    RatBounded P (xs.foldlM step a) (inv (i + xs.length)) := by
  induction xs generalizing i a with
  | nil => exact pure (by simpa using ha)
  | cons x xs ih =>
    rw [List.foldlM_cons]
    refine (hstep i (by simp at hN; omega) a x ha).bind fun b hb => ?_
    have hi : i + 1 + xs.length ≤ N := by simp at hN; omega
    have he : i + 1 + xs.length = i + (x :: xs).length := by simp; omega
    rw [← he]
    exact ih (i+1) hi hb

-- Sketch: Each indexed gather method has the same bound, and
-- gathering preserves the pointwise result predicate.
theorem gather [Inhabited A] {n : ℕ} {f : Fin n → Method (OpRet ℚ) A}
    (hd : post default) (h : ∀ i, RatBounded P (f i) post) :
    RatBounded P (Method.gather f) (fun out => ∀ i, post (out i)) :=
  ⟨RatTrace.gather fun i => (h i).1, RatPost.gather hd fun i => (h i).2⟩

end RatBounded

/-- A scalar computation whose actual queries fit a public bit
envelope and whose result has an independently specified bound. -/
abbrev WidthBounded (bits : ℕ) (p : Method (OpRet ℚ) A) (post : A → Prop) :=
  RatBounded (OpWidth bits) p post

-- Sketch: A single rational query on bounded operands evaluates
-- to the known exact field operation result.
theorem widthBounded_ask (bits : ℕ) (q : OpQ ℚ) (h : OpWidth bits q)
    {x : OpRet ℚ q} (hx : replyRat q = some x) :
    WidthBounded bits (Method.ask q) (fun y => y = x) :=
  RatBounded.ask h hx

-- Sketch: Widen all query operand widths while retaining the same
-- exact postcondition.
theorem WidthBounded.widen {k l : ℕ} {p : Method (OpRet ℚ) A} {post : A → Prop}
    (h : WidthBounded k p post) (hk : k ≤ l) : WidthBounded l p post :=
  ⟨ratWidthTrace_mono h.1 hk,h.2⟩

end BlockFlow.Spec
