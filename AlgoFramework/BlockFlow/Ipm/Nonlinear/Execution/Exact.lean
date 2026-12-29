import BlockFlow.Spec.Eval
import Engine.AllowancePost

/-! # Deterministic composition of exact scalar methods

Use the exact reply types in the controller. In particular, a
Boolean test can supply a proof usable by the successful branch,
without evaluating its mathematical predicate a second time.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution

open Engine Spec

abbrev Code := Method OpR

variable {A B : Type}

private noncomputable def answer : (q : OpQ ℝ) → OpR q := by
  intro q
  cases q <;> exact ⟨_,rfl⟩

noncomputable def observe : Code A → A
  | .done x => x
  | .call q k => observe (k (answer q))

theorem sound {p : Code A} {P : A → Prop} (h : p.Ensures P) : P (observe p) := by
  induction p with
  | done => exact h
  | call q k ih => exact ih _ (h (answer q))

theorem determined (p : Code A) : p.Ensures (fun x => x = observe p) := by
  induction p with
  | done => rfl
  | call q k ih =>
    intro r
    have he : r = answer q := by
      generalize answer q = s
      cases q <;> exact Subtype.ext (r.property.trans s.property.symm)
    subst r
    exact ih _

theorem observe_link (p : Method (OpRet ℝ) A) : observe (p.link exact) = evalExact p :=
  sound (link_exact_eval p)

theorem observe_bind (p : Code A) (f : A → Code B) :
    observe (p >>= f) = observe (f (observe p)) := by
  apply sound (P := fun z => z = observe (f (observe p)))
  rw [Method.ensures_bind]
  exact (determined p).weaken fun x hx => by subst x; exact determined _

theorem observe_pure (x : A) : observe (pure x) = x := rfl

noncomputable def checked (p : Code A) (P : A → Prop) (h : P (observe p)) :
    Code {x // P x} :=
  p.certify ((determined p).weaken (fun _ he => he.symm ▸ h))

theorem observe_checked (p : Code A) (P : A → Prop) (h : P (observe p)) :
    observe (checked p P h) = ⟨observe p,h⟩ := by
  suffices ∀ (hp : p.Ensures P), (observe (p.certify hp)).val = observe p from
    Subtype.ext (this _)
  clear h
  induction p with
  | done => intro; rfl
  | call q k ih => intro hp; exact ih (answer q) (hp _)

theorem checked_within (p : Code A) (P : A → Prop) (h : P (observe p))
    {fee : OpQ ℝ → ℕ} {n : ℕ} (hp : p.Within fee n) :
    (checked p P h).Within fee n := hp.certify _

end BlockFlow.Ipm.Nonlinear.Execution
