import BlockFlow.Spec.RationalWidthTrace

/-! Combine an actual rational operand-width trace with a postcondition
on successful replies. This allows the width invariant of a mutable
accumulator to follow its exact finite execution path. -/
namespace BlockFlow.Spec
open Engine

structure RatChecked {A : Type} (bits : Nat) (m : Method (OpRet ℚ) A) (post : A → Prop) : Prop where
  trace : RatWidthTrace bits m
  result : RatPost m post

namespace RatChecked
variable {A B : Type} {w : Nat} {m : Method (OpRet ℚ) A} {P : A → Prop} {Q : B → Prop}

theorem pure {a : A} (h : P a) : RatChecked w (Pure.pure a) P :=
  ⟨RatTrace.pure a,RatPost.pure h⟩

theorem weaken (h : RatChecked w m P) {Q : A → Prop} (hm : ∀ a, P a → Q a) : RatChecked w m Q :=
  ⟨h.trace,h.result.mono hm⟩

theorem bind (h : RatChecked w m P) {f : A → Method (OpRet ℚ) B}
    (hf : ∀ a, P a → RatChecked w (f a) Q) : RatChecked w (m >>= f) Q :=
  ⟨h.trace.bind h.result (fun a ha => (hf a ha).trace),h.result.bind (fun a ha => (hf a ha).result)⟩

theorem ask {q : OpQ ℚ} {a : OpRet ℚ q} {post : OpRet ℚ q → Prop}
    (hq : OpWidth w q) (ha : replyRat q = some a) (hp : post a) :
    RatChecked w (Method.ask q) post :=
  ⟨RatTrace.ask hq ha,fun b hb => by rw [evalRat_ask,ha] at hb; exact Option.some.inj hb ▸ hp⟩

end RatChecked
end BlockFlow.Spec
