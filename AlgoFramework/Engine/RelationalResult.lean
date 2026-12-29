import Engine.Reusable

/-! Use the result of a proved procedure as a mathematical function.
The selected output comes from the same run as the cost witness. Clients
can inspect the postcondition without extracting this witness themselves. -/

namespace Engine.Kernel

variable {A B : Type} {p : Kernel A B} {spec : A → B → Prop} {time : A → Nat}

namespace Solves

/-- The result of one bounded run on each input. No uniqueness is needed. -/
noncomputable def result (h : p.Solves spec time) (a : A) : B := (h a).choose

theorem result_spec (h : p.Solves spec time) (a : A) : spec a (h.result a) :=
  (h a).choose_spec.choose_spec.2.1

/-- Retain the original kernel, including its initialization, and exact budget. -/
noncomputable def resultPlan (h : p.Solves spec time) : Algorithm h.result where
  kernel := p
  cost := time
  correct a := by
    obtain ⟨k, run, _, cost⟩ := (h a).choose_spec
    exact ⟨_, k, run, rfl, cost⟩

end Solves

namespace RunsIn

/-- A constant in a running-time proof is an analytical quantity. The
underlying kernel has no parameter for it. -/
noncomputable def result (h : p.RunsIn spec time) : A → B :=
  h.choose_spec.result

theorem result_spec (h : p.RunsIn spec time) (a : A) : spec a (h.result a) :=
  h.choose_spec.result_spec a

noncomputable def resultPlan (h : p.RunsIn spec time) : Algorithm h.result :=
  h.choose_spec.resultPlan

theorem resultPlan_cost (h : p.RunsIn spec time) (a : A) :
    h.resultPlan.cost a = h.choose * (time a + 1) := rfl

end RunsIn

end Engine.Kernel
