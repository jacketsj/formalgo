import Applications.Pipeline
import Applications.Obligations
import Engine.Lookup

namespace Composite

open Engine Engine.Stochastic Engine.Independent
open scoped BigOperators

variable {K I Ω : Type}

def Qualifies (systems : Ω → Pipeline.System K) (budget : Nat)
    (members : I → List K) (deadline : I → Nat) (w : Ω) (i : I) : Prop :=
  ∃ t, Pipeline.Feasible (systems w) budget members i t ∧ t ≤ deadline i

variable [DecidableEq I] [DecidableEq Ω]
variable [Dictionary.Storage I] [Dictionary.Storage Ω]
variable {systems : Ω → Pipeline.System K} {budget : Nat} {members : I → List K}
variable (deadline : I → Nat)
variable (provider : ∀ w, Answer (Pipeline.Feasible (systems w) budget members) id)
variable (actions : List Ω) (actionCover : ∀ w, w ∈ actions)
variable (customers : List I) (customerCover : ∀ i, i ∈ customers)

def hit : Ω → I → Bool :=
  let rows := Dictionary.tabulate Dictionary.indexed actions actionCover fun w =>
    let a := provider w
    let row := Dictionary.tabulate Dictionary.indexed customers customerCover fun i =>
      a.within i (deadline i)
    row.get
  fun w i => rows.get w i

theorem hit_iff (w : Ω) (i : I) :
    hit deadline provider actions actionCover customers customerCover w i = true ↔
      Qualifies systems budget members deadline w i := by
  simpa only [hit, Dictionary.Cache.get_eq, Qualifies, id] using (provider w).within_iff i (deadline i)

variable [Fintype I] [Fintype Ω]

noncomputable def missMass (law : Law Ω) (systems : Ω → Pipeline.System K)
    (budget : Nat) (members : I → List K) (deadline : I → Nat) (i : I) : ℚ := by
  classical
  exact ∑ w, if Qualifies systems budget members deadline w i then 0 else law.mass w

theorem guarantees (law : Law Ω) {q : ℚ} (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ i, missMass law systems budget members deadline i ≤ q)
    (n : Nat) (s : Finset I) :
    let cached := hit deadline provider actions actionCover customers customerCover
    let p := Obligations.process cached
    p.failureProbability law n s ≤ (s.card : ℚ) * q ^ n ∧
      ((s.card : ℚ) * q ^ n < 1 →
        p.stop (GreedyPolicy.run p id (fun t => (t.card : ℚ)) actions n s) = true) := by
  classical
  let cached := hit deadline provider actions actionCover customers customerCover
  have bound i : Obligations.missMass law cached i ≤ q := by
    convert miss i using 1
    unfold Obligations.missMass missMass
    apply Finset.sum_congr rfl
    intro w _
    simp only [cached, hit_iff deadline provider actions actionCover customers customerCover]
  exact ⟨Obligations.failureProbability_le cached law factor bound n s,
    Obligations.greedy_success cached law factor bound actionCover⟩

variable [Fintype K] [DecidableEq K] [Dictionary.Storage K]

def pipelineHit :=
  hit deadline (fun w => Pipeline.answer (systems w) budget members)
    actions actionCover customers customerCover

theorem pipeline_guarantees (law : Law Ω) {q : ℚ} (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ i, missMass law systems budget members deadline i ≤ q)
    (n : Nat) (s : Finset I) :
    let p := Obligations.process
      (pipelineHit (systems := systems) (budget := budget) (members := members)
        deadline actions actionCover customers customerCover)
    p.failureProbability law n s ≤ (s.card : ℚ) * q ^ n ∧
      ((s.card : ℚ) * q ^ n < 1 →
        p.stop (GreedyPolicy.run p id (fun t => (t.card : ℚ)) actions n s) = true) :=
  guarantees deadline (fun w => Pipeline.answer (systems w) budget members)
    actions actionCover customers customerCover law factor miss n s

end Composite
