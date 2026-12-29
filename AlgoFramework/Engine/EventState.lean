import Engine.Pending
import Engine.Dictionary

namespace Engine.Events

variable {K A : Type} (p : Events K A)

variable [DecidableEq K] (D : Dictionary.Implementation K A)

/-- Store and expand the first fact popped for a slot. -/
def handle (s : D.State) (x : A) : D.State × List A :=
  match D.lookup s (p.slot x) with
  | some _ => (s, [])
  | none => (D.update s (p.slot x) x, p.issue x)

theorem pending_initial (rank : A → Nat) :
    p.Pending rank (D.lookup D.empty) p.seeds := by
  rw [funext D.lookup_empty]
  exact Pending.empty p rank

theorem pending_step (rank : A → Nat) (ordered : p.Ordered rank)
    (s : D.State) (x : A) (rest : List A)
    (h : p.Pending rank (D.lookup s) (x :: rest))
    (minimum : ∀ y ∈ rest, rank x ≤ rank y) :
    p.Pending rank (D.lookup (p.handle D s x).1) ((p.handle D s x).2 ++ rest) := by
  cases existing : D.lookup s (p.slot x) with
  | some stored =>
    simp only [handle, existing, List.nil_append]
    exact h.discard (by rw [existing]; simp)
  | none =>
    simp only [handle, existing]
    have update : D.lookup (D.update s (p.slot x) x) =
        Function.update (D.lookup s) (p.slot x) (some x) := by
      funext k
      by_cases eq : p.slot x = k
      · subst k
        simp [D.lookup_update]
      · simp [D.lookup_update, eq, Ne.symm eq]
    rw [update]
    exact h.admitFact existing minimum (fun _ hy => ordered hy)

end Engine.Events
