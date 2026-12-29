import Engine.Covers

/-! # Recording bounded adaptive calls

One slot per step. A failed call remains in the record, followed by
empty slots. The observation proof needs only a single-step equation.
-/
namespace Engine.Recorded

variable {S A : Type}
    (emit : S → PMF (Option A × Option S))

abbrev Log (A : Type) (n : ℕ) := Fin n → Option A

noncomputable def history : (n : ℕ) → S → PMF (Log A n × Option S)
  | 0, s => PMF.pure (Fin.elim0, some s)
  | n + 1, s => (emit s).bind fun first =>
    match first.2 with
    | none => PMF.pure (Fin.cons first.1 (fun _ => none), none)
    | some t => (history n t).map fun rest => (Fin.cons first.1 rest.1, rest.2)

-- Sketch: Project the last state through each successive bind.
theorem erase (run : ℕ → S → PMF (Option S))
    (zero : ∀ s, run 0 s = PMF.pure (some s))
    (succ : ∀ n s, run (n + 1) s = ((emit s).map Prod.snd).bind (Covers.resume (run n)))
    (n : ℕ) (s : S) :
    (history emit n s).map Prod.snd = run n s := by
  induction n generalizing s with
  | zero => rw [zero]; exact PMF.pure_map _ _
  | succ n ih =>
    rw [history, PMF.map_bind, succ, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext ⟨c,o⟩
    cases o with
    | none => exact PMF.pure_map _ _
    | some t =>
      rw [PMF.map_comp]
      exact ih t

def charge {n : ℕ} (fee : A → ℕ) (l : Log A n) :=
  ∑ i, ((l i).map fee).getD 0

theorem charge_le {n : ℕ} (fee : A → ℕ) (l : Log A n) {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ a, (fee a : ℝ) ≤ M) :
    (charge fee l : ℝ) ≤ n * M := by
  unfold charge
  rw [Nat.cast_sum]
  apply le_trans (b := ∑ _ : Fin n, M)
  · refine Finset.sum_le_sum fun i _ => ?_
    cases l i with
    | none => simpa using hm
    | some a => exact h a
  · simp

end Engine.Recorded
