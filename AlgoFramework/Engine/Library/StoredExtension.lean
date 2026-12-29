import Engine.Library.StoredDecision

/-! Persistent recursion preserves independently maintained invariants
through descent, base conversion and unwinding. For stored decisions,
the original node table remains a prefix of the final table. -/

namespace Engine.Recursion.PersistentRepresents

variable {A F B X G Y : Type} {r : Recursion A F B} {q : Recursion X G Y}
  {input : X → A → Prop} {frameIn : X → G → F → Prop}
  {frameOut : Y → G → F → Prop} {output : Y → B → Prop}

/-- Strengthen the argument and result representations with an
invariant preserved by the three operations of a recursive plan. -/
theorem withInvariant (h : PersistentRepresents r q input frameIn frameOut output)
    (before : X → Prop) (after : Y → Prop)
    (child : ∀ x a, input x a → ¬ r.done a → before x → before (q.child x))
    (base : ∀ x a, input x a → r.done a → before x → after (q.base x))
    (combine : ∀ y b g f, output y b → frameOut y g f → after y → after (q.combine g y)) :
    PersistentRepresents r q (fun x a => input x a ∧ before x) frameIn frameOut
      (fun y b => output y b ∧ after y) where
  test x a hr := h.test x a hr.1
  base x a hr hd := ⟨h.base x a hr.1 hd, base x a hr.1 hd hr.2⟩
  child x a hr hn := ⟨h.child x a hr.1 hn, child x a hr.1 hn hr.2⟩
  save x a hr hn := h.save x a hr.1 hn
  descFrame x a hr hn := h.descFrame x a hr.1 hn
  baseFrame x a hr hd := h.baseFrame x a hr.1 hd
  combine y b g f hr hf :=
    ⟨h.combine y b g f hr.1 hf, combine y b g f hr.1 hf hr.2⟩
  unwindFrame y b g f hr hf := h.unwindFrame y b g f hr.1 hf

end Engine.Recursion.PersistentRepresents

namespace Engine.Stored.DecisionCode

open BinaryStore
variable {α A F B X G Y : Type} {s : Stored α A X} {frame : Stored α F G}
  {t : Stored α B Y} {step : A → Decision A F B} {resume : F → B → B}
  [Inhabited A] [Inhabited F] [Inhabited B]
  [Inhabited X] [Inhabited G] [Inhabited Y]

/-- Execute a represented recursion while preserving its original
node table as a prefix and returning its frame stack empty. -/
theorem extending (code : DecisionCode s s frame t step)
    (combine : Write (frame.prod t) t (fun p => resume p.1 p.2))
    {valid : A → Prop} {f : A → B} {rank : A → Nat}
    (solved : (Recursion.ofDecision step resume).Solves valid f rank)
    {x : Store α × X} {a : A} (related : StateRep s x a) (ha : valid a) :
    (code.physical combine).planWithFrames.Meets (x, [])
      (fun y => StateRep t y.1 (f a) ∧ y.2 = [] ∧ ∃ rest, y.1.1 = x.1 ++ rest)
      (4 * rank a + 3) := by
  let before (u : Store α × X) := ∃ rest, u.1 = x.1 ++ rest
  let after (u : Store α × Y) := ∃ rest, u.1 = x.1 ++ rest
  have hbase : ∀ u b, StateRep s u b →
      ∃ more, ((code.physical combine).base u).1 = u.1 ++ more := by
    intro u b hr
    have ok := code.ok hr.1 hr.2
    cases hp : code.run u.1 u.2 with
    | next arg saved => exact ⟨[], by simp [physical, hp]⟩
    | done result =>
      cases hs : step b with
      | done out =>
        simp only [hp, hs, DecisionRep] at ok
        simpa only [physical, hp] using ok.2.1
      | next arg saved => simp [hp, hs, DecisionRep] at ok
  have strong := (code.represents combine).withInvariant before after
    (fun _ _ _ _ h => h)
    (by
      rintro u b hr _ ⟨rest, prior⟩
      obtain ⟨more, eq⟩ := hbase u b hr
      exact ⟨rest ++ more, by rw [eq, prior, List.append_assoc]⟩)
    (by
      rintro y b g f hr hf ⟨rest, prior⟩
      obtain ⟨_, ⟨more, eq⟩, _⟩ := combine.ok hr.1
        (show (frame.prod t).rep y.1 (g, y.2) (f, b) from ⟨hf, hr.2⟩)
      refine ⟨rest ++ more, ?_⟩
      change (combine.run y.1 (g, y.2)).1 = _
      rw [eq, prior, List.append_assoc])
  have result := strong.meetsWithFrames solved
    (x := x) (a := a) ⟨related, ⟨[], by simp⟩⟩ ha
  exact result.weaken (fun _ h => ⟨h.1.1, h.2, h.1.2⟩) le_rfl

end Engine.Stored.DecisionCode
