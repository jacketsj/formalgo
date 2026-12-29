import Engine.Library.StoredProgram
import Engine.Procedure

/-! Tail recursion on represented arguments needs only the current
argument. A terminal operation may extend the persistent store. -/

namespace Engine.Stored.Program

open BinaryStore

variable {α A F B X G Y : Type} {s : Stored α A X} {frame : Stored α F G}
  {t : Stored α B Y} {step : A → Decision A F B}

private def tailGuard (code : DecisionCode s s frame t step) (x : Store α × X) : Prop :=
  ¬ (code.run x.1 x.2).isDone = true

private def tailChild (code : DecisionCode s s frame t step) (x : Store α × X) : Store α × X :=
  (x.1, match code.run x.1 x.2 with
    | .done _ => x.2
    | .next child _ => child)

private def tailBase [Inhabited Y] (code : DecisionCode s s frame t step)
    (x : Store α × X) : Store α × Y :=
  match code.run x.1 x.2 with
  | .done result => result ()
  | .next _ _ => (x.1, default)

/-- Execute a ranked decision whose continuation is the identity on every
reachable frame. The loop retains the input context and uses fixed scratch. -/
def tail [Inhabited B] [Inhabited Y] (q : Ranked A F B)
    (step : DecisionCode s s frame t q.step)
    (tail : ∀ a c f, q.step a = .next c f → ∀ b, q.resume f b = b) : Program s t q.call where
  code := {
    Scratch := Nat
    start := 0
    run H := (Kernel.loop (fun z => tailGuard step z.1.1)
      (Kernel.act (fun z => ((tailChild step z.1.1, z.1.2), z.2)))).map
        (fun z => ((tailBase step z.1.1, z.1.2), z.2)) }
  factor := 2
  ok := by
    intro x a hx H data
    let T := ((Store α × X) × H) × Nat
    let I (z : T) (b : A) : Prop := StateRep s z.1.1 b ∧ z.1.1.1 = x.1 ∧
      z.1.2 = data ∧ z.2 = 0 ∧ q.eval b = q.eval a
    have initial : I ((x, data), 0) a := ⟨hx, rfl, rfl, rfl, rfl⟩
    have work := Kernel.meets_loop_with_witness (g := fun z : T => tailGuard step z.1.1)
      (body := Kernel.act (fun z => ((tailChild step z.1.1, z.1.2), z.2))) I
      (fun _ b => 2 * q.rank b) (by
        intro z b hb hg
        obtain ⟨hr, rows, held, scratch, equ⟩ := hb
        have ok := step.ok hr.1 hr.2
        cases hp : step.run z.1.1.1 z.1.1.2 with
        | done result => simp [tailGuard, hp, Decision.isDone] at hg
        | next child saved =>
          cases ha : q.step b with
          | done value => simp [hp, ha, DecisionRep] at ok
          | next c f =>
            simp only [hp, ha, DecisionRep] at ok
            have he := q.eval_next ha
            rw [tail b c f ha] at he
            have drop := q.drop b c f ha
            refine ⟨((tailChild step z.1.1, z.1.2), z.2), c, 1, ⟨rfl, rfl⟩, ?_, by omega⟩
            exact ⟨⟨hr.1, by simpa [tailChild, hp] using ok.1⟩, rows, held, scratch,
              he.symm.trans equ⟩) initial
    refine (work.map (fun z => ((tailBase step z.1.1, z.1.2), z.2)) (fun z hz => ?_)).weaken
      (fun _ hy => hy) ?_
    · obtain ⟨hg, b, hr, rows, held, scratch, equ⟩ := hz
      have ok := step.ok hr.1 hr.2
      cases hp : step.run z.1.1.1 z.1.1.2 with
      | next child saved => simp [tailGuard, hp, Decision.isDone] at hg
      | done result =>
        cases ha : q.step b with
        | next child saved => simp [hp, ha, DecisionRep] at ok
        | done value =>
          simp only [hp, ha, DecisionRep] at ok
          obtain ⟨wf, ⟨rest, ext⟩, rep⟩ := ok
          have eval := q.eval_done ha
          have valueEq : value = q.eval a := eval.symm.trans equ
          refine ⟨⟨⟨?_, ?_⟩, rest, ?_⟩, held, scratch⟩
          · simpa [tailBase, hp] using wf
          · simpa [tailBase, hp, Ranked.call, ← valueEq] using rep
          · simpa [tailBase, hp] using ext.trans (congrArg (fun rows => rows ++ rest) rows)
    · simp [Ranked.call, Nat.mul_add]

end Engine.Stored.Program
