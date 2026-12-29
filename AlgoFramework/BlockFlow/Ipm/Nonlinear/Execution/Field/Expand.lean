import BlockFlow.Ipm.Nonlinear.Execution.Field.Trace
import BlockFlow.Spec.ExactFee

/-! # Replace the two regularizer queries by exact field algorithms

The provider returns the subtype requested by the old continuation.
The proof of that subtype follows from the public fuel bound.
There is no run-time test of a regularizer value. -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Regularizer

variable {A B : Type} {P : OpQ ℝ → Prop} {p : Code A}

variable (f : ℕ)

noncomputable def provide : (q : OpQ ℝ) → Supported f q → Code (OpR q)
  | .H x, h => checked ((hM x f).link exact) (fun z => z = H x)
      ((observe_link _).trans (hM_eval x f h))
  | .Hinv x, h => checked ((hinvM x f).link exact) (fun z => z = Hinv x)
      ((observe_link _).trans (hinvM_eval x f h))
  | q, _ => Method.ask q

theorem provide_within (q : OpQ ℝ) (hq : Supported f q) (u : ℕ) :
    (provide f q hq).Within (opFee u) (fee f) := by
  have h1 : 1 ≤ fee f := by unfold fee; omega
  cases q with
  | H x => rw [provide]; apply checked_within; exact (link_exact_within (hM_within x f u))
  | Hinv x => rw [provide]; apply checked_within; exact (link_exact_within (hinvM_within x f u))
  | _ => exact (Method.within_ask _ _).mono h1

noncomputable def expand : (p : Code A) → Safe (Supported f) p → Code A
  | .done x, _ => pure x
  | .call q k, h => do
    let x ← provide f q h.1
    expand (k x) (h.2 x)

theorem expand_eval (hp : Safe (Supported f) p) :
    observe (expand f p hp) = observe p := by
  induction p with
  | done => rfl
  | call q k ih =>
    rw [expand,observe_bind,ih]
    exact (first _).symm

-- Sketch: Each old operation funds one field implementation.
-- The bound is uniform in the new price of a regularizer.
theorem expand_within (hp : Safe (Supported f) p) {n : ℕ}
    (h : p.Within (opFee 1) n) (u : ℕ) :
    (expand f p hp).Within (opFee u) (n * fee f) := by
  induction p generalizing n with
  | done => exact Method.within_pure _ _
  | call q k ih =>
    obtain ⟨h1,hs⟩ := split_bill h
    have he : opFee 1 q = 1 := by cases q <;> rfl
    rw [he] at h1 hs
    rw [expand]
    refine ((provide_within f q hp.1 u).bind (m := (n-1)*fee f)
      (fun x => ih x (hp.2 x) (hs x))).mono ?_
    conv => lhs; lhs; rw [← Nat.one_mul (fee f)]
    rw [← Nat.add_mul, Nat.add_sub_of_le h1]

end BlockFlow.Ipm.Nonlinear.Execution.Field
