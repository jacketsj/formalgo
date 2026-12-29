import Engine.Sampling
import Applications.PipelineSource

namespace Portfolio
open Engine

variable {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq K]
  [Dictionary.Storage A] [Dictionary.Storage B] [Dictionary.Storage K]

variable (systems : A → Pipeline.System K) (limit : Nat) (members : B → List K)
  (deadline : B → Nat)

def meets (a : A) (b : B) : Prop :=
  ∃ t, Pipeline.Feasible (systems a) limit members b t ∧ t ≤ deadline b

def table (rows : Enumeration A) (cols : Enumeration B) : Plan (Tests (meets systems limit members deadline)) :=
  (Decisions.thresholds (fun a => ((systems a).realizes.prepareFilter (Pipeline.constraint limit)).group members) deadline).cache rows cols

theorem failure (rows : Enumeration A) (cols : Enumeration B) (law : Independent.Law A)
    {q : ℚ} (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ b, Tests.miss law (meets systems limit members deadline) b ≤ q)
    (n : Nat) (s : Finset B) :
    law.average n (fun xs => if ((table systems limit members deadline rows cols).sample xs s).value.card = 0 then (0 : ℚ) else 1) ≤ (s.card : ℚ) * q ^ n :=
  (table systems limit members deadline rows cols).sample_failure law factor miss n s

theorem success (rows : Enumeration A) (cols : Enumeration B) (law : Independent.Law A)
    {q : ℚ} (factor : 0 ≤ q ∧ q < 1)
    (miss : ∀ b, Tests.miss law (meets systems limit members deadline) b ≤ q)
    {n : Nat} {s : Finset B} (enough : (s.card : ℚ) * q ^ n < 1) :
    ((table systems limit members deadline rows cols).greedy rows n s).value = ∅ :=
  (table systems limit members deadline rows cols).greedy_success rows law factor miss enough

end Portfolio
