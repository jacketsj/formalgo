import Engine.DifferenceConstraints
import Engine.Library.Extremum
import Mathlib.Algebra.Order.Group.Nat

namespace Engine.DifferenceConstraints

open Function

variable {E V : Type*} [DecidableEq V]

/-- The minimum current upper bound from enabled outgoing constraints, or the
current label when there are no such constraints in the list. -/
def limitAt (xs : List E) (tail head : E → V) (cost : E → Nat)
    (active : E → Prop) [DecidablePred active] (h : V → Nat) (v : V) : Nat :=
  Extremum.minimumD xs (fun a => tail a = v ∧ active a)
    (fun a => h (head a) + cost a) (h v)

variable {xs : List E} {tail head : E → V} {cost : E → Nat}
  {active : E → Prop} [DecidablePred active] {h : V → Nat} {v : V}

/-- The limit is bounded above by every listed enabled outgoing constraint. -/
theorem limitAt_le {a : E} (mem : a ∈ xs) (ht : tail a = v) (ha : active a) :
    limitAt xs tail head cost active h v ≤ h (head a) + cost a :=
  Extremum.minimumD_le _ _ _ mem ⟨ht, ha⟩

/-- A nonempty family of listed enabled outgoing constraints attains the limit. -/
theorem limitAt_attained (hex : ∃ a ∈ xs, tail a = v ∧ active a) :
    ∃ a ∈ xs, tail a = v ∧ active a ∧
      limitAt xs tail head cost active h v = h (head a) + cost a := by
  obtain ⟨a, mem, ⟨ht, ha⟩, eq⟩ := Extremum.minimumD_attained
    (fun a => tail a = v ∧ active a) (fun a => h (head a) + cost a) (h v) hex
  exact ⟨a, mem, ht, ha, eq⟩

/-- With no listed enabled outgoing constraint the limit is the current label. -/
theorem limitAt_empty (empty : ∀ a ∈ xs, tail a = v → ¬ active a) :
    limitAt xs tail head cost active h v = h v :=
  Extremum.minimumD_empty _ _ _ (fun a mem ha => empty a mem ha.1 ha.2)

/-- A feasible label is no larger than the limit, including the empty case. -/
theorem Feasible.le_limitAt (feasible : Feasible tail head cost active h) :
    h v ≤ limitAt xs tail head cost active h v := by
  classical
  by_cases hex : ∃ a ∈ xs, tail a = v ∧ active a
  · obtain ⟨a, _, ht, ha, eq⟩ := limitAt_attained (h := h) (head := head) (cost := cost) hex
    rw [eq, ← ht]
    exact feasible a ha
  · rw [limitAt_empty (fun a mem ht ha => hex ⟨a, mem, ht, ha⟩)]

/-- Increasing a label to any value bounded by the limit preserves feasibility
when the list contains every enabled outgoing constraint. -/
theorem Feasible.update_le_limitAt (feasible : Feasible tail head cost active h)
    (complete : ∀ a, tail a = v → active a → a ∈ xs)
    {k : Nat} (increase : h v ≤ k)
    (bound : k ≤ limitAt xs tail head cost active h v) :
    Feasible tail head cost active (update h v k) := by
  apply (feasible.update_increase_iff increase).2
  intro a ha ht
  have upper : h ≤ update h v k := le_update_self_iff.mpr increase
  exact bound.trans ((limitAt_le (complete a ht ha) ht ha).trans
    (Nat.add_le_add_right (upper (head a)) (cost a)))

/-- Setting the label to the minimum listed outgoing bound preserves feasibility
for a complete list of constraints. -/
theorem Feasible.set_limitAt (feasible : Feasible tail head cost active h)
    (complete : ∀ a, a ∈ xs) :
    Feasible tail head cost active
      (update h v (limitAt xs tail head cost active h v)) :=
  feasible.update_le_limitAt (fun a _ _ => complete a) feasible.le_limitAt le_rfl

/-- When an enabled outgoing constraint exists and every enabled outgoing
constraint is slack, setting the label to the limit strictly raises it. -/
theorem Feasible.lt_limitAt (feasible : Feasible tail head cost active h)
    (hex : ∃ a, tail a = v ∧ active a) (complete : ∀ a, a ∈ xs)
    (slack : ∀ a, tail a = v → active a → h v ≠ h (head a) + cost a) :
    h v < limitAt xs tail head cost active h v := by
  obtain ⟨b, ht, ha⟩ := hex
  obtain ⟨a, _, ht', ha', eq⟩ := limitAt_attained (h := h) (head := head) (cost := cost)
    ⟨b, complete b, ht, ha⟩
  rw [eq]
  apply lt_of_le_of_ne
  · rw [← ht']
    exact feasible a ha'
  · exact slack a ht' ha'

end Engine.DifferenceConstraints
