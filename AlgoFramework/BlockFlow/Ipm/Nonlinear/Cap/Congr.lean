import BlockFlow.Ipm.Nonlinear.Cap.Amplify

/-! # Stopped charged process congruence on an invariant

All streams of draws produce the same capped result when the
controllers agree on their reachable live states. Therefore the
actual amplified tape law is equal, including after a failed
attempt and on the absorbing stopped branch. -/
namespace BlockFlow.Ipm.Nonlinear.Cap
open Engine.Stochastic Engine.Independent

variable {Ω C : Type} {P Q : Process Ω C} {fee fee' : C → Ω → Nat}
    {Inv : C → Prop}

-- Sketch: Induct over the remaining draws. A stopped state and an
-- unaffordable draw return immediately. An affordable draw uses
-- the same successor, which again satisfies the common invariant.
theorem run_congr_live
    (hstop : ∀ s, Inv s → P.stop s=Q.stop s)
    (hfee : ∀ s, Inv s → P.stop s=false → ∀ x, fee s x=fee' s x)
    (hstep : ∀ s, Inv s → P.stop s=false → ∀ x, P.step s x=Q.step s x)
    (hkeep : ∀ s, Inv s → P.stop s=false → ∀ x, Inv (P.step s x))
    (xs : List Ω) (s : C) (b : Nat) (hs : Inv s) :
    run P fee xs s b=run Q fee' xs s b := by
  induction xs generalizing s b with
  | nil => rfl
  | cons x xs ih =>
    have he := hstop s hs
    cases hp : P.stop s with
    | true =>
      have hq : Q.stop s=true := he.symm.trans hp
      simp [run,hp,hq]
    | false =>
      have hq : Q.stop s=false := he.symm.trans hp
      simp only [run,hp,hq,Bool.false_eq_true,if_false,← hfee s hs hp x,← hstep s hs hp x]
      split
      · exact ih _ _ (hkeep s hs hp x)
      · rfl

/-- A single capped attempt applies the same acceptance test to
the same deterministic result on the represented initial state. -/
theorem attempt_congr_live
    (hstop : ∀ s, Inv s → P.stop s=Q.stop s)
    (hfee : ∀ s, Inv s → P.stop s=false → ∀ x, fee s x=fee' s x)
    (hstep : ∀ s, Inv s → P.stop s=false → ∀ x, P.step s x=Q.step s x)
    (hkeep : ∀ s, Inv s → P.stop s=false → ∀ x, Inv (P.step s x))
    (s : C) (hs : Inv s) (test : C → Prop) (a : ℝ) (K : Nat) :
    attempt P fee s test a K=attempt Q fee' s test a K := by
  funext g
  unfold attempt
  rw [run_congr_live hstop hfee hstep hkeep _ _ _ hs]

variable [Fintype Ω] [Nonempty Ω]

/-- Exact equality of the amplified capped-trial laws. Consequently
any Almost statement for one law transfers to the other by rewriting. -/
theorem draw_congr_live
    (hstop : ∀ s, Inv s → P.stop s=Q.stop s)
    (hfee : ∀ s, Inv s → P.stop s=false → ∀ x, fee s x=fee' s x)
    (hstep : ∀ s, Inv s → P.stop s=false → ∀ x, P.step s x=Q.step s x)
    (hkeep : ∀ s, Inv s → P.stop s=false → ∀ x, Inv (P.step s x))
    (s : C) (hs : Inv s) (test : C → Prop) (a : ℝ) (K t : Nat) :
    draw P fee s test a K t=draw Q fee' s test a K t := by
  unfold draw
  rw [attempt_congr_live hstop hfee hstep hkeep s hs test a K]

end BlockFlow.Ipm.Nonlinear.Cap
