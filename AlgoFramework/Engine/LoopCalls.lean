import Engine.Loop
import Engine.Charged

/-! Connect paper-level invariants and prefix budgets to priced recurrences. -/
namespace Engine.repeatWhile

variable {I S B : Type}

/-- The mathematical iteration underlying a priced recurrence. Only its
transition relation is used, so a proof need not supply a decision procedure. -/
noncomputable def iteration (start : I → Charged S) (more : S → Prop)
    (step : I → S → Charged S) (x : I) : Loop S :=
  @Loop.mk S (start x).value more (fun s => (step x s).value)
    (fun _ => Classical.propDecidable _)

variable {start : I → Charged S} {more : S → Prop} {step : I → S → Charged S}
  {finish : S → B} {goal : I → B → Prop} {cap : I → Nat} {P : I → S → Prop}

/-- The immutable first component fixes the underlying loop and its fee
throughout a path. -/
private theorem projectPath (fee : I → S → Nat) {p q : I × S} {k : Nat}
    (path : (Dynamics.whileDo (fun p : I × S => more p.2)
      (fun p => (p.1, (step p.1 p.2).value))).Path
      (fun p _ => fee p.1 p.2) p q k) :
    q.1 = p.1 ∧ (iteration start more step p.1).dynamics.Path
      (fun s _ => fee p.1 s) p.2 q.2 k := by
  induction path with
  | nil => exact ⟨rfl, .nil _⟩
  | @cons p q r n move _ ih =>
    rcases move with ⟨active, rfl⟩
    exact ⟨ih.1, .cons ⟨active, rfl⟩ ih.2⟩

/-- The logical context selects the original input. This allows both
unrestricted and domain-restricted applications of the same proof. -/
private theorem byBudgetFor {X : Type} (input : X → I)
    (inv : ∀ x, (iteration start more step (input x)).Invariant (P (input x)))
    (pay : ∀ x, (iteration start more step (input x)).Bound
      (fun s => (step (input x) s).cost + 1) (cap (input x)))
    (done : ∀ x s, P (input x) s → ¬ more s → goal (input x) (finish s)) :
    (repeatWhile start more step finish).Triple (fun x a => input x = a)
      (fun x => goal (input x)) (fun x => (start (input x)).cost + cap (input x)) := by
  let init (x : X) := (input x, (start (input x)).value)
  let guard (p : I × S) := more p.2
  let advance (p : I × S) := (p.1, (step p.1 p.2).value)
  let fee (p : I × S) := (step p.1 p.2).cost
  have track : (Dynamics.whileDo guard advance).Tracks init
      (fun x _ p => P (input x) p.2) := by
    intro x n p path
    exact inv x (i := ()) (projectPath (start := start) (fun _ _ => 1) path).2
  have bound : (Dynamics.whileDo guard advance).Budget init
      (fun p _ => fee p + 1) (fun x => cap (input x)) := by
    intro x p n path
    exact pay x (i := ())
      (projectPath (start := start) (fun i s => (step i s).cost + 1) path).2
  have pass := Dynamics.Tracks.loop (fee := fee) track bound
    (Kernel.Triple.call (f := advance) (time := fee)
      (by rintro _ _ ⟨rfl, _⟩; rfl) (by rintro _ _ ⟨rfl, _⟩; exact le_rfl))
  have enter : (Kernel.call (fun a => (a, (start a).value)) (fun a => (start a).cost)).Triple
      (fun x a => input x = a) (fun x p => init x = p) (fun x => (start (input x)).cost) :=
    .call (by rintro _ _ rfl; rfl) (by rintro _ _ rfl; exact le_rfl)
  exact (enter.thenDo pass).map (fun p => finish p.2) (by
    rintro x p ⟨stop, n, hs⟩
    exact done x p.2 hs stop)

/-- Separate paper-level invariant and budget proofs establish a uniform
contract for the priced recurrence. The budget includes its per-iteration
charge and the initialization cost is added separately. -/
theorem byBudget
    (inv : ∀ x, (iteration start more step x).Invariant (P x))
    (pay : ∀ x, (iteration start more step x).Bound
      (fun s => (step x s).cost + 1) (cap x))
    (done : ∀ x s, P x s → ¬ more s → goal x (finish s)) :
    (repeatWhile start more step finish).RunsIn goal (fun x => (start x).cost + cap x) :=
  (byBudgetFor id inv pay done).close

/-- The same proof restricted to inputs satisfying a given predicate. -/
theorem byBudgetOn {valid : I → Prop} {sample : Subtype valid}
    (inv : ∀ x, valid x → (iteration start more step x).Invariant (P x))
    (pay : ∀ x, valid x → (iteration start more step x).Bound
      (fun s => (step x s).cost + 1) (cap x))
    (done : ∀ x, valid x → ∀ s, P x s → ¬ more s → goal x (finish s)) :
    (repeatWhile start more step finish).RunsOn (Domain.subtype valid sample)
      (fun x => goal x.val) (fun x => (start x).cost + cap x) :=
  (byBudgetFor (fun x : Subtype valid => x.val) (fun x => inv x.val x.property)
    (fun x => pay x.val x.property) (fun x => done x.val x.property)).on
      (Domain.subtype valid sample) (fun _ => rfl) _ (fun _ => le_rfl)

end Engine.repeatWhile
