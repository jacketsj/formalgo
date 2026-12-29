import Applications.Pipeline
import Applications.Obligations
import Engine.Tests

namespace CompositeTables

open Engine Engine.Stochastic Engine.Independent

variable {W C K : Type}

def Qualifies (system : W → Pipeline.System K) (budget : Nat)
    (accepted : C → List K) (deadline : C → Nat) (w : W) (c : C) : Prop :=
  ∃ t, Pipeline.Feasible (system w) budget accepted c t ∧ t ≤ deadline c

section Build

variable [DecidableEq W] [DecidableEq C] [Dictionary.Storage W] [Dictionary.Storage C]

/-- Materialize each provider's decisions for all customers before making choices. -/
def table (system : W → Pipeline.System K) (budget : Nat)
    (accepted : C → List K) (deadline : C → Nat)
    (provide : ∀ w, Answer (Pipeline.Feasible (system w) budget accepted) id)
    (rows : Enumeration W) (cols : Enumeration C) :
    Tests (Qualifies system budget accepted deadline) :=
  (Tests.thresholds provide deadline).cache rows cols

def pipelineTable [Fintype K] [DecidableEq K] [Dictionary.Storage K]
    (system : W → Pipeline.System K) (budget : Nat)
    (accepted : C → List K) (deadline : C → Nat)
    (rows : Enumeration W) (cols : Enumeration C) :
    Tests (Qualifies system budget accepted deadline) :=
  table system budget accepted deadline
    (fun w => Pipeline.answer (system w) budget accepted) rows cols

end Build

variable {P : W → C → Prop}

theorem remains [Fintype W] [Fintype C]
    (tests : Tests P) (s : Finset C) (w : W) (c : C) :
    c ∈ (Obligations.process tests.check).step s w ↔ c ∈ s ∧ ¬ P w c := by
  change c ∈ s.filter (fun i => tests.check w i = false) ↔ _
  rw [Finset.mem_filter, ← tests.correct w c]
  cases tests.check w c <;> simp

/-- The same cached decisions serve independent sampling and greedy selection. -/
theorem guarantees [Fintype W] [Fintype C]
    (tests : Tests P) (rows : Enumeration W) (law : Law W)
    {q : ℚ} (factor : 0 ≤ q ∧ q < 1) (miss : ∀ c, Tests.miss law P c ≤ q)
    (n : Nat) (s : Finset C) :
    let p := Obligations.process tests.check
    p.failureProbability law n s ≤ (s.card : ℚ) * q ^ n ∧
    ((s.card : ℚ) * q ^ n < 1 →
      p.stop (GreedyPolicy.run p id (fun t => (t.card : ℚ)) rows.keys n s) = true) := by
  have bound : ∀ c, Obligations.missMass law tests.check c ≤ q := fun c =>
    (tests.miss_eq law c).trans_le (miss c)
  have decay := Obligations.decay tests.check law factor bound
  exact ⟨decay.random n s, decay.greedy rows.covers⟩

end CompositeTables
