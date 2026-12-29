import BlockFlow.Applications.Scaling.Search.Controller
import Engine.Allowance

/-! # Number and price of clipped calls

The allowance counts both endpoint solves and the prescribed
midpoint solves. Any public fee for a clipped solver can be
substituted for the unit call count. Work for evaluating a clipped
total and comparing it to one half must be included in the trial
service price when using the caller's arithmetic work bound.
-/
namespace BlockFlow.Applications.Scaling.Search

open Engine

variable {α ι Q : Type} [Fintype ι] {R : Q → Type}

noncomputable def calls (p : ℕ) (lower upper : ℝ) : ℕ := steps p lower upper + 2

theorem loop_work (base : α → ι → ℝ) (p : ℕ) (solve : ℝ → Method R α)
    (fee : Q → ℕ) (C : ℕ) (h : ∀ r, (solve r).Within fee C)
    (n : ℕ) (s : Bracket α) :
    (loop base p solve n s).Within fee (n*C) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [loop,Nat.succ_mul,Nat.add_comm]
    exact (h s.mid).bind (fun x => ih (s.record base p x))

theorem start_work (solve : ℝ → Method R α) (fee : Q → ℕ) (C : ℕ)
    (h : ∀ r, (solve r).Within fee C) (lower upper : ℝ) :
    (start solve lower upper).Within fee (2*C) := by
  unfold start
  rw [two_mul]
  exact (h _).bind fun x => (h _).bind (m := 0) fun _ => Method.within_pure _ _

theorem search_work (base : α → ι → ℝ) (p : ℕ) (solve : ℝ → Method R α)
    (fee : Q → ℕ) (C : ℕ) (h : ∀ r, (solve r).Within fee C)
    (lower upper : ℝ) :
    (search base p solve lower upper).Within fee (calls p lower upper*C) := by
  unfold search calls
  rw [Nat.add_mul,Nat.add_comm]
  exact (start_work solve fee C h lower upper).bind fun s =>
    (loop_work base p solve fee C h _ s).bind (m := 0) fun _ => Method.within_pure _ _

theorem method_calls (base : α → ι → ℝ) (p : ℕ) (lower upper : ℝ) :
    (method base p lower upper).Within (fun _ => 1) (calls p lower upper) := by
  simpa only [method,Nat.mul_one] using
    search_work base p Method.ask (fun _ => 1) 1 (fun _ => Method.within_ask _ _) lower upper

theorem calls_le {p k : ℕ} {lower upper R : ℝ}
    (hR : 2 ≤ R) (hl : 0 < lower) (hu : 0 ≤ upper)
    (hp : (p : ℝ) ≤ R ^ k) (hupper : upper ≤ R ^ k)
    (hlower : 1 / R ^ k ≤ lower) :
    calls p lower upper ≤ 6 + 3 * k * Gen.scaleBits R := by
  have h := steps_le hR hl hu hp hupper hlower
  unfold calls
  omega

end BlockFlow.Applications.Scaling.Search
