import Engine.Phases

/-! Reusable facts at any point in an execution. The input may differ from
the evolving state. The index can measure steps or another additive cost. -/
namespace Engine.Dynamics
variable {I S O : Type*} {a b : Dynamics S O} {init : I → S}
    {P Q : I → Nat → S → Prop} {fee : S → S → Nat}

def Tracks (a : Dynamics S O) (init : I → S) (P : I → Nat → S → Prop)
    (fee : S → S → Nat := fun _ _ => 1) : Prop :=
  ∀ ⦃i n s⦄, a.Path fee (init i) s n → P i n s

theorem track (a : Dynamics S O) (init : I → S) (P : I → Nat → S → Prop)
    (start : ∀ i, P i 0 (init i))
    (step : ∀ i n s t, P i n s → a.step s t → P i (n + fee s t) t) :
    a.Tracks init P fee := by
  intro i n s path
  suffices ∀ k, P i k (init i) → P i (k + n) s by simpa using this 0 (start i)
  generalize init i = u at path ⊢
  induction path with
  | nil => exact fun _ h => h
  | cons move _ ih =>
    intro k h
    rw [← Nat.add_assoc]
    exact ih _ (step i _ _ _ h move)

theorem initial (a : Dynamics S O) (init : I → S) :
    a.Tracks init (fun _ _ _ => True) := fun _ _ _ _ => trivial

/-- Measure any reachable prefix in the units needed by an argument. -/
theorem Path.ofReach {s t : S} (measure : S → S → Nat) (reach : a.Reach s t) :
    ∃ n, a.Path measure s t n := by
  induction reach with
  | refl => exact ⟨0, .nil _⟩
  | tail _ move ih =>
    obtain ⟨_, before⟩ := ih
    exact ⟨_, before.append (.cons move (.nil _))⟩

namespace Tracks

theorem reached (h : a.Tracks init P fee) {i : I} {s : S} (reach : a.Reach (init i) s) :
    ∃ n, P i n s := by
  obtain ⟨n, p⟩ := Path.ofReach fee reach
  exact ⟨n, h p⟩

theorem map (h : a.Tracks init P fee) (f : ∀ i n s, P i n s → Q i n s) :
    a.Tracks init Q fee :=
  fun _ _ _ p => f _ _ _ (h p)

theorem and (h : a.Tracks init P fee) (g : a.Tracks init Q fee) :
    a.Tracks init (fun i n s => P i n s ∧ Q i n s) fee :=
  fun _ _ _ p => ⟨h p,g p⟩

theorem all {J : Type*} {F : J → I → Nat → S → Prop} (h : ∀ j, a.Tracks init (F j) fee) :
    a.Tracks init (fun i n s => ∀ j, F j i n s) fee :=
  fun _ _ _ p j => h j p

theorem refine (h : a.Tracks init P fee) (sub : b.Refines a) : b.Tracks init P fee :=
  fun _ _ _ p => h (p.refine sub)

/-- Prove just the new fact, using previously established ones as hypotheses. -/
theorem derive (h : a.Tracks init P fee) (Q : I → Nat → S → Prop)
    (start : ∀ i, Q i 0 (init i))
    (step : ∀ i n s t, P i n s → Q i n s → a.step s t → Q i (n + fee s t) t) :
    a.Tracks init Q fee := by
  have both : a.Tracks init (fun i n s => a.Path fee (init i) s n ∧ Q i n s) fee := by
    apply a.track
    · exact fun i => ⟨.nil _,start i⟩
    · rintro i n s t ⟨path,q⟩ move
      exact ⟨path.append (.cons move (.nil _)),step _ _ _ _ (h path) q move⟩
  exact both.map fun _ _ _ r => r.2

theorem finish (h : a.Tracks init P fee) {goal : I → O → Prop}
    (last : ∀ i n s o, P i n s → a.returns s o → goal i o)
    {i : I} {s : S} {o : O} (path : a.Reach (init i) s) (done : a.returns s o) :
    goal i o := by
  obtain ⟨n, hs⟩ := h.reached path
  exact last i n s o hs done

variable {F : S → Nat → S → Prop}

theorem correct (h : a.Tracks id F fee) {goal : S → O → Prop}
    (last : ∀ i n s o, F i n s → a.returns s o → goal i o) :
    a.Correct goal := fun _ _ p _ done => h.finish last p done

theorem bounded (h : a.Tracks id F fee) {cap : S → Nat}
    (le : ∀ i n s, F i n s → n ≤ cap i) : a.Bounded fee cap :=
  fun i s _ path => le i _ s (h path)

/-- Stopping by a deadline requires a proof only at the deadline. -/
theorem deadlineFrom (h : a.Tracks init P) {cap : I → Nat}
    (stop : ∀ i s t, P i (cap i) s → a.step s t → False) :
    ∀ ⦃i t n⦄, a.Steps (init i) t n → n ≤ cap i := by
  intro i t n path
  apply Nat.le_of_not_lt
  intro late
  obtain ⟨u,p,q⟩ := path.cut (Nat.le_of_lt late)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show n - cap i ≠ 0 by omega)
  rw [e,steps_succ] at q
  obtain ⟨v,move,_⟩ := q
  exact stop _ _ _ (h p) move

theorem deadline (h : a.Tracks id F) {cap : S → Nat}
    (stop : ∀ i s t, F i (cap i) s → a.step s t → False) : a.Duration cap :=
  fun _ _ _ path => h.deadlineFrom stop path

end Tracks
end Engine.Dynamics
