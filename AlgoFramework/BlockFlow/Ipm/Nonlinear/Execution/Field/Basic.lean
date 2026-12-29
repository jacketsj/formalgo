import BlockFlow.Ipm.Nonlinear.Execution.Field.Expand

/-! # Programs whose question type excludes both regularizers -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Regularizer

variable {A B : Type} {P : OpQ ℝ → Prop} {p : Code A}

/-- Requests for rational constants, arithmetic, comparison and absolute value. -/
abbrev Question := {q : OpQ ℝ // FieldQuery q}

abbrev Reply (q : Question) := OpR q.val

abbrev Basic := Method Reply

def restrict : (p : Code A) → Safe FieldQuery p → Basic A
  | .done x, _ => pure x
  | .call q k, h => .call ⟨q,h.1⟩ (fun x => restrict (k x) (h.2 x))

def includeQuery : Method.Reduction Reply OpR :=
  fun q => Method.ask q.val

noncomputable def run (b : Basic A) : A := observe (b.link includeQuery)

theorem restrict_link (h : Safe FieldQuery p) :
    (restrict p h).link includeQuery = p := by
  induction p with
  | done => rfl
  | call q k ih =>
    change Method.call q (fun x => (restrict (k x) (h.2 x)).link includeQuery) = _
    exact congrArg (Method.call q) (funext (fun x => ih x _))

theorem restrict_within (h : Safe FieldQuery p) {n : ℕ} (hb : p.Within (opFee 1) n) :
    (restrict p h).Within (fun _ => 1) n := by
  induction p generalizing n with
  | done => exact Method.within_pure _ _
  | call q k ih =>
    obtain ⟨h1,hs⟩ := split_bill hb
    have he : opFee 1 q = 1 := by cases q <;> rfl
    rw [he] at h1 hs
    intro x
    exact (ih x (h.2 x) (hs x)).weaken (fun _ t ht => by change 1+t ≤ n; omega)

variable (f : ℕ) (p : Code A) (hp : Safe (Supported f) p) {n : ℕ}
    (hb : p.Within (opFee 1) n)

/-- The restriction erases a proof and retains every actual request. -/
noncomputable def compile : Basic A :=
  restrict (expand f p hp) (Safe.uniform (expand_within f hp hb))

theorem compile_eq : run (compile f p hp hb) = observe p := by
  rw [compile,run,restrict_link,expand_eval]

theorem compile_within :
    (compile f p hp hb).Within (fun _ => 1) (n * fee f) :=
  restrict_within _ (expand_within f hp hb 1)

end BlockFlow.Ipm.Nonlinear.Execution.Field
