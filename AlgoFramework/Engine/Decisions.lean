import Engine.Service
import Engine.GreedyWork
import Engine.Counting

/-! Staged decisions. An expensive preparation can serve every query in a row.
The two-dimensional cache hides both the producer and the representation. -/
namespace Engine
open Dictionary Stochastic Independent
variable {A B V : Type}

structure Decisions (P : A → B → Prop) where
  row : A → Plan (B → Plan Bool)
  correct : ∀ a b, ((row a).value b).value = true ↔ P a b

namespace Decisions
variable {P : A → B → Prop}

def thresholds {R : A → B → V → Prop} {score : V → Nat}
    (provide : ∀ a, Prepared (R a) score) (limit : B → Nat) (price : Nat := 1) :
    Decisions (fun a b => ∃ v, R a b v ∧ score v ≤ limit b) where
  row a := (provide a).build.map fun (read : B → Plan (Option V)) (b : B) =>
    (read b).bind fun v => Plan.event price (v.any fun x => decide (score x ≤ limit b))
  correct a b := (provide a).answer.within_iff b (limit b)

def tests (d : Decisions P) : Tests P :=
  ⟨fun a b => ((d.row a).value b).value,d.correct⟩

section
variable [DecidableEq A] [DecidableEq B] [Storage A] [Storage B]

/-- The outer table contains ready-to-use functions backed by the inner tables. -/
def cache (d : Decisions P) (rows : Enumeration A) (cols : Enumeration B)
    (write : Nat := 1) : Plan (Tests P) :=
  let table := Plan.table indexed write rows fun a =>
    (d.row a).bind fun f => Plan.table indexed write cols f
  have ok : ∀ a b, table.value a b = true ↔ P a b := by
    intro a b
    simp only [table,Plan.table_value,Plan.bind,d.correct]
  ⟨⟨table.value,ok⟩,table.spent,table.budget,table.bound⟩

@[simp] theorem cache_check (d : Decisions P) (rows : Enumeration A) (cols : Enumeration B)
    (write : Nat) (a : A) (b : B) :
    (d.cache rows cols write).value.check a b = d.tests.check a b := by
  simp only [cache,Plan.table_value,Plan.bind,tests]

@[simp] theorem cache_budget (d : Decisions P) (rows : Enumeration A) (cols : Enumeration B)
    (write : Nat) :
    (d.cache rows cols write).budget =
      (rows.keys.map fun a => (d.row a).budget +
        (cols.keys.map fun b => ((d.row a).value b).budget + write).sum + write).sum := by
  simp only [cache, Plan.table_budget, Plan.bind]

end

@[simp] theorem thresholds_setup {R : A → B → V → Prop} {score : V → Nat}
    (provide : ∀ a, Prepared (R a) score) (limit : B → Nat) (p : Nat) (a : A) :
    ((thresholds provide limit p).row a).budget = (provide a).build.budget := rfl

@[simp] theorem thresholds_query {R : A → B → V → Prop} {score : V → Nat}
    (provide : ∀ a, Prepared (R a) score) (limit : B → Nat) (p : Nat) (a : A) (b : B) :
    (((thresholds provide limit p).row a).value b).budget =
      ((provide a).build.value b).budget + p := rfl

end Decisions

namespace Plan
variable {P : A → B → Prop} [Fintype B]

/-- Price each use of the decision interface. In a two-level cache the default
counts two dictionary lookups. The same precomputed row can be used many times. -/
def greedy (table : Plan (Tests P)) (actions : Enumeration A) (n : Nat) (s : Finset B)
    (read : Nat := 2) : Plan (Finset B) :=
  table.bind fun t =>
    let run := GreedyWork.runTests t actions.keys (fun _ _ => read) n s
    ⟨run.1, run.2, n * (2 * actions.keys.length + 1) * (Fintype.card B * read),
      GreedyWork.runTests_cost_le _ _ _ _ _ _ (fun _ _ => le_rfl)⟩

@[simp] theorem greedy_budget (table : Plan (Tests P)) (actions : Enumeration A) (n : Nat)
    (s : Finset B) (read : Nat) :
    (table.greedy actions n s read).budget = table.budget +
      n * (2 * actions.keys.length + 1) * (Fintype.card B * read) := rfl

theorem greedy_value (table : Plan (Tests P)) (actions : Enumeration A) (n : Nat)
    (s : Finset B) (read : Nat) :
    (table.greedy actions n s read).value =
      GreedyPolicy.run (GreedyWork.testProcess table.value) id
        (fun t => (t.card : ℚ)) actions.keys n s :=
  GreedyWork.runTests_state table.value actions.keys (fun _ _ => read) n s

end Plan
end Engine
