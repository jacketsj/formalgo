import Engine.PathBudget

/-! A choice only has to be justified when it can actually be made.
Transfer assertions and prefix estimates independently of what is returned. -/
namespace Engine.Dynamics

variable {I S O B : Type*} {d : Dynamics S O} {e : Dynamics S B}
  {start : I → S} {P : I → Nat → S → Prop} {tracked : S → S → Nat}
  {cost : S → S → Nat} {cap : I → Nat}

/-- Every finite prefix of the chosen transitions is an allowed one,
in every additive measure. No condition on the outputs is imposed. -/
def Follows (e : Dynamics S B) (d : Dynamics S O) (start : I → S) : Prop :=
  ∀ ⦃i fee s n⦄, e.Path fee (start i) s n → d.Path fee (start i) s n

/-- Use known invariants to justify a strategy. -/
theorem Tracks.allow (h : d.Tracks start P tracked) (e : Dynamics S B)
    (legal : ∀ i n s t, P i n s → e.step s t → d.step s t) : e.Follows d start := by
  intro i fee t n path
  suffices ∀ s k, e.Path fee s t k → d.Reach (start i) s → d.Path fee s t k from
    this _ _ path .refl
  clear path n
  intro s k p
  induction p with
  | nil => exact fun _ => .nil _
  | @cons s t _ _ edge _ ih =>
    intro before
    obtain ⟨j, hs⟩ := h.reached before
    have move := legal i j s t hs edge
    exact .cons move (ih (before.tail move))

theorem Tracks.follow (h : d.Tracks start P tracked) (legal : e.Follows d start) :
    e.Tracks start P tracked :=
  fun _ _ _ p => h (legal p)

theorem Budget.follow (h : d.Budget start cost cap) (legal : e.Follows d start) :
    e.Budget start cost cap :=
  fun _ _ _ p => h (legal p)

theorem Follows.trans {C : Type*} {c : Dynamics S C}
    (h : c.Follows e start) (g : e.Follows d start) : c.Follows d start :=
  fun _ _ _ _ p => g (h p)

end Engine.Dynamics
