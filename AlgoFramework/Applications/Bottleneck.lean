import Engine.Materialize
import Mathlib.Data.Nat.Basic

namespace Bottleneck

open Engine
open scoped BigOperators

variable {n : Nat}

abbrev Edge (n : Nat) := Fin n × Nat
abbrev Graph (n : Nat) := Fin n → List (Edge n)

/-- A walk is recorded in reverse order. Each edge records its destination and weight.
The empty walk at the source has cost zero. -/
inductive Walk (g : Graph n) (source : Fin n) : Fin n → List (Edge n) → Nat → Prop
  | start : Walk g source source [] 0
  | step {u e es d} : Walk g source u es d → e ∈ g u →
      Walk g source e.1 (e :: es) (max d e.2)

theorem Walk.cost_le_iff {g : Graph n} {source v : Fin n}
    {es : List (Edge n)} {d : Nat} (walk : Walk g source v es d) (threshold : Nat) :
    d ≤ threshold ↔ ∀ e ∈ es, e.2 ≤ threshold := by
  induction walk with
  | start => simp
  | step _ _ ih =>
    rw [max_le_iff, List.forall_mem_cons, ih]
    exact and_comm

/-- The heap orders labels by cached cost. Their edge lists supply the witnesses. -/
structure Label (n : Nat) where
  reverseEdges : List (Edge n)
  cost : Nat

def routing (g : Graph n) (source : Fin n) : Routing (Fin n) (Label n) (Edge n) where
  seeds := [(source, ⟨[], 0⟩)]
  rules := g
  fire := fun label e => (e.1, ⟨e :: label.reverseEdges, max label.cost e.2⟩)

theorem realizes (g : Graph n) (source : Fin n) :
    (routing g source).Realizes Label.cost
      (fun v label => Walk g source v label.reverseEdges label.cost) := by
  apply Routing.Realizes.of_induction
  · intro a b _ h
    exact ⟨rfl, max_le_max h le_rfl⟩
  · intro label e
    exact le_max_left label.cost e.2
  · intro v label h
    simp only [routing, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Walk.start
  · intro _ _ _ h he
    exact Walk.step h he
  · intro P seed next v label h
    obtain ⟨es, d⟩ := label
    change Walk g source v es d at h
    induction h with
    | start => exact seed (by simp [routing])
    | step _ he ih => exact next ih he

def run (g : Graph n) (source : Fin n) (store : Routing.Store (Fin n) (Label n)) :=
  (routing g source).run Label.cost store (.heap _)

def output (g : Graph n) (source : Fin n) (store : Routing.Store (Fin n) (Label n)) :
    Fin n → Option (Label n) :=
  (routing g source).output Label.cost store (.heap _)

/-- Every returned label represents a valid walk and minimizes its maximum edge weight.
An empty output has no walk to that vertex. -/
theorem correct (g : Graph n) (source : Fin n) (store : Routing.Store (Fin n) (Label n)) :
    Optimum (fun v label => Walk g source v label.reverseEdges label.cost)
      (fun a b => a.cost ≤ b.cost) (output g source store) :=
  ((realizes g source).heap store).1

theorem unreachable (g : Graph n) (source : Fin n) (store : Routing.Store (Fin n) (Label n))
    (v : Fin n) : output g source store v = none ↔ ¬ ∃ es d, Walk g source v es d := by
  have spec := correct g source store v
  cases h : output g source store v with
  | none =>
    simp only [h] at spec
    exact ⟨fun _ ⟨es, d, walk⟩ => spec ⟨⟨es, d⟩, walk⟩, fun _ => rfl⟩
  | some label =>
    simp only [h] at spec
    constructor
    · intro impossible
      cases impossible
    · intro absent
      exact (absent ⟨label.reverseEdges, label.cost, spec.1⟩).elim

/-- The finite output meets a threshold exactly when a walk uses only edges within it. -/
theorem threshold_iff (g : Graph n) (source : Fin n) (store : Routing.Store (Fin n) (Label n))
    (v : Fin n) (threshold : Nat) :
    (∃ label, output g source store v = some label ∧ label.cost ≤ threshold) ↔
      ∃ es d, Walk g source v es d ∧ ∀ e ∈ es, e.2 ≤ threshold := by
  have spec := correct g source store v
  constructor
  · rintro ⟨label, h, within⟩
    simp only [h] at spec
    exact ⟨label.reverseEdges, label.cost, spec.1, (spec.1.cost_le_iff threshold).mp within⟩
  · rintro ⟨es, d, walk, within⟩
    cases h : output g source store v with
    | none =>
      simp only [h] at spec
      exact (spec ⟨⟨es, d⟩, walk⟩).elim
    | some label =>
      simp only [h] at spec
      exact ⟨label, rfl, (spec.2 ⟨es, d⟩ walk).trans ((walk.cost_le_iff threshold).mpr within)⟩

/-- The source seed and each adjacency entry pay for at most one push.
The leftist heap meter counts successful pops and key comparisons. -/
theorem heap_work (g : Graph n) (source : Fin n) (store : Routing.Store (Fin n) (Label n)) :
    let m := 1 + ∑ v, (g v).length
    let result := run g source store
    result.pushes ≤ m ∧ result.pops ≤ m ∧
      result.charge ≤ (1 + 3 * Nat.log 2 (m + 1)) * m := by
  simpa only [run, Routing.Measured, Routing.volume, routing, List.length_cons, List.length_nil]
    using ((realizes g source).heap store).2

end Bottleneck
