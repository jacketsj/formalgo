import BlockFlow.Spec.RationalWidthTrace

/-!
# Composing actual operand bounds with rational postconditions

The continuation may use the established properties of its exact
input. The trace includes every supported scalar query, even when
the outer method returns a failure value.
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Gen

variable {A B : Type} {w v : ℕ}

structure RatRun (w : ℕ) (p : Method (OpRet ℚ) A) (P : A → Prop) : Prop where
  trace : RatWidthTrace w p
  post : RatPost p P

namespace RatRun

variable {p : Method (OpRet ℚ) A} {P : A → Prop} {Q : B → Prop}

theorem pure {a : A} (h : P a) : RatRun w (Pure.pure a) P :=
  ⟨RatTrace.pure _, RatPost.pure h⟩

theorem weaken (h : RatRun w p P) {R : A → Prop} (g : ∀ a, P a → R a) : RatRun w p R :=
  ⟨h.trace, h.post.mono g⟩

theorem mono (h : RatRun w p P) (hw : w ≤ v) : RatRun v p P :=
  ⟨ratWidthTrace_mono h.trace hw, h.post⟩

theorem bind (h : RatRun w p P) {f : A → Method (OpRet ℚ) B}
    (k : ∀ a, P a → RatRun w (f a) Q) : RatRun w (p >>= f) Q :=
  ⟨h.trace.bind h.post fun a ha => (k a ha).trace,
    h.post.bind fun a ha => (k a ha).post⟩

theorem atValue (h : RatWidthTrace w p) (a : A) (ha : evalRat p = some a)
    {f : A → Method (OpRet ℚ) B} (k : RatRun w (f a) Q) : RatRun w (p >>= f) Q :=
  ⟨h.atValue ha k.trace, RatPost.atValue a ha k.post⟩

theorem next (h : RatWidthTrace w p) {f : A → Method (OpRet ℚ) B}
    (k : ∀ a, RatRun w (f a) Q) : RatRun w (p >>= f) Q :=
  bind ⟨h, fun _ _ => trivial⟩ fun a _ => k a

theorem gather [Inhabited A] {n : ℕ} {f : Fin n → Method (OpRet ℚ) A}
    (hd : P default) (h : ∀ i, RatRun w (f i) P) :
    RatRun w (Method.gather f) (fun y => ∀ i, P (y i)) :=
  ⟨RatTrace.gather fun i => (h i).trace, RatPost.gather hd fun i => (h i).post⟩

theorem ask {q : OpQ ℚ} {x : OpRet ℚ q} (h : OpWidth w q)
    (he : replyRat q = some x) {P : OpRet ℚ q → Prop} (hp : P x) :
    RatRun w (Method.ask (R := OpRet ℚ) q) P := by
  refine ⟨RatTrace.ask h he, ?_⟩
  intro y hy
  rw [evalRat_ask, he] at hy
  exact Option.some.inj hy ▸ hp

end RatRun
end BlockFlow.Spec
