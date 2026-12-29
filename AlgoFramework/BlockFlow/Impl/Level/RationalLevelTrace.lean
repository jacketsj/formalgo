import BlockFlow.Impl.Level.RationalSigns
import BlockFlow.Spec.RationalWidthTrace

/-!
# Width traces with fresh sign tapes

Every scalar request follows its unique exact rational reply.
Sign requests remain arbitrary tapes. A trace certifies the same
bit bound on every resulting path, including unsuccessful game
outcomes, without enumerating a sign tape.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec

variable {A B : Type}

/-- Scalar checks along all sign paths of the finite level. -/
def WidthTrace (bits : ℕ) : Method (Ret ℚ) A → Prop
  | .done _ => True
  | .call (.scalar q) k =>
    OpWidth bits q ∧ ∃ a, replyRat q = some a ∧ WidthTrace bits (k a)
  | .call (.signs _ _) k => ∀ tape, WidthTrace bits (k tape)

/-- Successful finite outputs on arbitrary sign paths. -/
def RationalPost (p : Method (Ret ℚ) A) (P : A → Prop) : Prop :=
  (rationalSigns p).Ensures (fun out => ∀ a, out = some a → P a)

namespace WidthTrace

variable {bits : ℕ} {p : Method (Ret ℚ) A}

-- Sketch: Pure results make no scalar requests.
theorem pure (a : A) : WidthTrace bits (.done a) := trivial

-- Sketch: Sign-tape requests are permitted in their entirety.
theorem signs (n T : ℕ) : WidthTrace bits (Method.ask (R := Ret ℚ) (.signs n T)) :=
  fun _ => trivial

-- Sketch: Lifted rational arithmetic asks the same scalar
-- queries and follows the same finite replies as the original.
theorem lift {p : Method (OpRet ℚ) A} (h : RatWidthTrace bits p) :
    WidthTrace bits (liftScalar p) := by
  induction p with
  | done => trivial
  | call q k ih =>
    obtain ⟨hq,a,ha,ht⟩ := h
    exact ⟨hq,a,ha,ih a ht⟩

-- Sketch: The selected exact scalar reply supplies a
-- successful continuation result; sign branches preserve the
-- postcondition on every supplied tape.
theorem bind {P : A → Prop} (h : WidthTrace bits p) (hp : RationalPost p P)
    {f : A → Method (Ret ℚ) B} (hf : ∀ a, P a → WidthTrace bits (f a)) :
    WidthTrace bits (p >>= f) := by
  induction p with
  | done a => exact hf a (hp a rfl)
  | call q k ih =>
    cases q with
    | scalar q =>
      obtain ⟨hq,a,ha,ht⟩ := h
      have hpost : RationalPost (k a) P := by
        unfold RationalPost at hp ⊢
        simpa only [rationalSigns,ha] using hp
      exact ⟨hq,a,ha,ih a ht hpost⟩
    | signs n T =>
      exact fun tape => ih tape (h tape) (by exact hp tape)

-- Sketch: When every continuation has the same bound the prefix
-- needs no informative result postcondition.
theorem next (h : WidthTrace bits p) {f : A → Method (Ret ℚ) B}
    (hf : ∀ a, WidthTrace bits (f a)) : WidthTrace bits (p >>= f) :=
  h.bind (P := fun _ => True) (Method.any_reply _ _ fun _ _ _ => trivial)
    fun a _ => hf a

end WidthTrace

namespace RationalPost

-- Sketch: Opaque all-reply results imply the finite exact
-- interpreter postcondition along every remaining sign path.
theorem of_ensures {p : Method (Ret ℚ) A} {P : A → Prop} (h : p.Ensures P) :
    RationalPost p P := by
  induction p with
  | done a =>
    intro b hb
    exact Option.some.inj hb ▸ h
  | call q k ih =>
    cases q with
    | scalar q =>
      unfold RationalPost
      cases hx : replyRat q with
      | none => simp only [rationalSigns,hx]; exact fun _ hn => by contradiction
      | some a => simpa only [RationalPost,rationalSigns,hx] using ih a (h a)
    | signs n T => exact fun tape => ih tape (h tape)

-- Sketch: A lifted scalar's optional result is its partial exact
-- evaluation, and the scalar postcondition is already available.
theorem lift {p : Method (OpRet ℚ) A} {P : A → Prop} (h : RatPost p P) :
    RationalPost (liftScalar p) P := by
  unfold RationalPost
  rw [rationalSigns_lift]
  exact h

end RationalPost

-- Sketch: Increase the same operand bound on each exact scalar
-- query and every sign continuation.
theorem WidthTrace.mono {k l : ℕ} {p : Method (Ret ℚ) A}
    (h : WidthTrace k p) (hk : k ≤ l) : WidthTrace l p := by
  induction p with
  | done => trivial
  | call q ks ih =>
    cases q with
    | scalar q =>
      obtain ⟨hq,a,ha,ht⟩ := h
      have hq' : OpWidth l q := by
        cases q <;> simp only [OpWidth] at *
        all_goals first
          | exact ratWidth_mono hq hk
          | exact ⟨ratWidth_mono hq.1 hk,ratWidth_mono hq.2 hk⟩
      exact ⟨hq',a,ha,ih a ht⟩
    | signs n T => exact fun tape => ih tape (h tape)

end BlockFlow.Impl.Level
