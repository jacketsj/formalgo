import Engine.CapturedLoop

/-! A family of bounded recurrence proofs can be reused when the
environment and argument are both supplied by the input. Capture
preserves the postcondition and the entire budget of the specialized
run, including its initialization and control tests. -/

namespace Engine.repeatWhile

variable {I S B X Z : Type}

/-- Specialize the same family proof at the environment and argument of
each input. The family budget may depend arbitrarily on both. -/
theorem capture_solves (start : X → I → Charged S) (more : S → Prop)
    (step : X → I → S → Charged S) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {spec : X → I → B → Prop} {cost : X → I → Nat}
    (family : ∀ x, (repeatWhile (start x) more (step x) finish).Solves
      (spec x) (cost x)) :
    (repeatWhile (fun z => start (env z) (arg z)) more
      (fun z => step (env z) (arg z)) finish).Solves
      (fun z => spec (env z) (arg z)) (fun z => cost (env z) (arg z)) := by
  intro z
  obtain ⟨b, k, run, post, work⟩ := family (env z) (arg z)
  exact ⟨b, k, (capture_run_iff start more step finish env arg z b k).mpr run,
    post, work⟩

/-- The coefficient must work uniformly across the family. -/
theorem capture_runsIn (start : X → I → Charged S) (more : S → Prop)
    (step : X → I → S → Charged S) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {spec : X → I → B → Prop} {time : X → I → Nat}
    (C : Nat)
    (family : ∀ x, (repeatWhile (start x) more (step x) finish).Solves
      (spec x) (fun i => C * (time x i + 1))) :
    (repeatWhile (fun z => start (env z) (arg z)) more
      (fun z => step (env z) (arg z)) finish).RunsIn
      (fun z => spec (env z) (arg z)) (fun z => time (env z) (arg z)) :=
  ⟨C, capture_solves start more step finish env arg family⟩

/-- Reuse the family's selected outputs as a mathematical function,
with the captured kernel and the family's explicit budget. -/
noncomputable def capture_resultPlan (start : X → I → Charged S) (more : S → Prop)
    (step : X → I → S → Charged S) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {spec : X → I → B → Prop} {cost : X → I → Nat}
    (family : ∀ x, (repeatWhile (start x) more (step x) finish).Solves
      (spec x) (cost x)) :
    Algorithm (fun z => (family (env z)).result (arg z)) :=
  (capture_solves start more step finish env arg
    (fun x => (family x).resultPlan.correct)).algorithm

end Engine.repeatWhile

namespace Engine.consume

variable {I S A B X Z : Type} [Inhabited A]

/-- Capture the environment of a consumer using its specialized proofs. -/
theorem capture_solves (start : X → I → Charged (S × List A))
    (step : X → I → S → A → List A → Charged (S × List A)) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {spec : X → I → B → Prop} {cost : X → I → Nat}
    (family : ∀ x, (consume (start x) (step x) finish).Solves (spec x) (cost x)) :
    (consume (fun z => start (env z) (arg z))
      (fun z => step (env z) (arg z)) finish).Solves
      (fun z => spec (env z) (arg z)) (fun z => cost (env z) (arg z)) :=
  repeatWhile.capture_solves start (fun p => p.2.length ≠ 0)
    (fun x i p => step x i p.1 (p.2.headD default) p.2.tail)
    (fun p => finish p.1) env arg family

/-- Capture a uniform time estimate for a family of consumers. -/
theorem capture_runsIn (start : X → I → Charged (S × List A))
    (step : X → I → S → A → List A → Charged (S × List A)) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {spec : X → I → B → Prop} {time : X → I → Nat}
    (C : Nat)
    (family : ∀ x, (consume (start x) (step x) finish).Solves (spec x)
      (fun i => C * (time x i + 1))) :
    (consume (fun z => start (env z) (arg z))
      (fun z => step (env z) (arg z)) finish).RunsIn
      (fun z => spec (env z) (arg z)) (fun z => time (env z) (arg z)) :=
  ⟨C, capture_solves start step finish env arg family⟩

/-- Keep the captured consumer, its specialized budgets, and the
mathematical output selected by each specialized proof. -/
noncomputable def capture_resultPlan (start : X → I → Charged (S × List A))
    (step : X → I → S → A → List A → Charged (S × List A)) (finish : S → B)
    (env : Z → X) (arg : Z → I)
    {spec : X → I → B → Prop} {cost : X → I → Nat}
    (family : ∀ x, (consume (start x) (step x) finish).Solves (spec x) (cost x)) :
    Algorithm (fun z => (family (env z)).result (arg z)) :=
  (capture_solves start step finish env arg
    (fun x => (family x).resultPlan.correct)).algorithm

end Engine.consume
