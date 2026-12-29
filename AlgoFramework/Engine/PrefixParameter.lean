import Engine.PrefixEdit

/-! A fixed parameter of a prefix editor can be retained in its state.
The parameter remains unchanged while the editable state evolves. -/

namespace Engine.editPrefix

variable {A S P X : Type}

/-- Retain the immutable parameter alongside the changing state. -/
def carry (step : P → S → A → A × S × Bool) (z : P × S) (a : A) : A × (P × S) × Bool :=
  let t := step z.1 z.2 a
  (t.1, (z.1, t.2.1), t.2.2)

/-- Retaining the parameter changes neither the edited values nor the charge. -/
theorem carry_eq (step : P → S → A → A × S × Bool) (p : P) (s : S) (xs : List A) :
    editPrefix (carry step) (p, s) xs =
      Charged.map (fun t => (t.1, p, t.2)) (editPrefix (step p) s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    simp only [cons, carry]
    split
    · rw [ih]
      rfl
    · rfl

/-- Execute a prefix edit with a parameter, initial state and input list
computed from a common input. The cost counts only actual edits and fixed
initialization and projection work. -/
def parameterized [Inhabited A] (step : P → S → A → A × S × Bool)
    (param : X → P) (start : X → S) (rows : X → List A) :
    Algorithm (fun x => (editPrefix (step (param x)) (start x) (rows x)).value) := by
  let plan := ((algorithm (carry step)).prepare (fun x => (rows x, param x, start x))).map
    (fun z => (z.1, z.2.2))
  refine { kernel := plan.kernel
           cost := fun x => 2 * (editPrefix (step (param x)) (start x) (rows x)).cost + 5
           correct := ?_ }
  intro x
  refine (plan.correct x).weaken ?_ ?_
  · intro y hy
    change y = ((editPrefix (carry step) (param x, start x) (rows x)).value.1,
      (editPrefix (carry step) (param x, start x) (rows x)).value.2.2) at hy
    rw [carry_eq] at hy
    exact hy
  · change 1 + (2 * (editPrefix (carry step) (param x, start x) (rows x)).cost + 3) + 1 ≤
      2 * (editPrefix (step (param x)) (start x) (rows x)).cost + 5
    rw [carry_eq, Charged.map_cost]
    omega

@[simp] theorem parameterized_cost [Inhabited A] (step : P → S → A → A × S × Bool)
    (param : X → P) (start : X → S) (rows : X → List A) (x : X) :
    (parameterized step param start rows).cost x =
      2 * (editPrefix (step (param x)) (start x) (rows x)).cost + 5 := rfl

end Engine.editPrefix
