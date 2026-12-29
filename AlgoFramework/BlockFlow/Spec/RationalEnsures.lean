import BlockFlow.Spec.RationalPost

/-! A universal method postcondition also holds on every successful
exact rational interpretation. Unsupported arithmetic still fails,
so the result only concerns a returned value. -/

namespace BlockFlow.Spec
open Engine

-- Sketch: On a successful request the universal continuation
-- hypothesis specializes to the actual rational answer.
theorem ratPost_of_ensures {A : Type} {p : Method (OpRet ℚ) A} {P : A → Prop}
    (h : p.Ensures P) : RatPost p P := by
  intro a ha
  induction p with
  | done b =>
    have he : b=a := Option.some.inj ha
    exact he ▸ h
  | call q k ih =>
    change (replyRat q).bind (fun r => evalRat (k r))=some a at ha
    obtain ⟨r,hr,hk⟩ := Option.bind_eq_some_iff.mp ha
    exact ih r (h r) hk

end BlockFlow.Spec
