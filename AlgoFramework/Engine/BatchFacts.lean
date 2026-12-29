import Init.Data.List.Lemmas

/-! Semantic laws for folding a fixed batch of items. Local rules may use facts
about the full input batch, and the accumulator may have any representation. -/
namespace Engine.BatchFacts

universe u v w z
variable {A : Type u} {S : Type v} {T : Type w} {F : Type z}

/-- Relate each accumulated state to a mathematical summary of the processed
prefix. The summary need only satisfy the local append law on this batch. -/
theorem representsSummary (xs : List A) (update : S → A → S) (initial : S)
    (summary : List A → T) {R : S → T → Prop}
    (start : R initial (summary []))
    (step : ∀ pre state a, a ∈ xs → R state (summary pre) →
      R (update state a) (summary (pre ++ [a]))) :
    R (xs.foldl update initial) (summary xs) := by
  have aux : ∀ rest pre state, xs = pre ++ rest → R state (summary pre) →
      R (rest.foldl update state) (summary xs) := by
    intro rest
    induction rest with
    | nil =>
      intro pre state he hr
      simpa [he] using hr
    | cons a rest ih =>
      intro pre state he hr
      have ha : a ∈ xs := he ▸ List.mem_append_right pre List.mem_cons_self
      exact ih (pre ++ [a]) (update state a) (by simpa [List.append_assoc] using he)
        (step pre state a ha hr)
  exact aux xs [] initial rfl start

/-- Transfer the result of a concrete fold to an abstract fold by a preserved
relation between their accumulators. -/
theorem represents (xs : List A) (update : S → A → S) (initial : S)
    (abstractStep : T → A → T) (abstractInitial : T) {R : S → T → Prop}
    (start : R initial abstractInitial)
    (step : ∀ state abstract a, a ∈ xs → R state abstract →
      R (update state a) (abstractStep abstract a)) :
    R (xs.foldl update initial) (xs.foldl abstractStep abstractInitial) :=
  representsSummary xs update initial (fun pre => pre.foldl abstractStep abstractInitial)
    start (fun pre state a ha hr => by
      simpa [List.foldl_append] using step state (pre.foldl abstractStep abstractInitial) a ha hr)

/-- Functional observation is a special case of relational fold fusion. -/
theorem summarize (xs : List A) (update : S → A → S) (initial : S)
    (observe : S → T) (abstractStep : T → A → T)
    (step : ∀ state a, a ∈ xs → observe (update state a) = abstractStep (observe state) a) :
    observe (xs.foldl update initial) = xs.foldl abstractStep (observe initial) :=
  represents xs update initial abstractStep (observe initial)
    (R := fun state abstract => observe state = abstract) rfl
    (fun state _ a ha h => (step state a ha).trans (congrArg (fun t => abstractStep t a) h))

/-- A batch establishes a fact for every processed item and preserves earlier
facts, while maintaining the accumulator invariant. -/
theorem cover (xs : List A) (update : S → A → S) (initial : S)
    {I : S → Prop} {Q : A → S → Prop} (start : I initial)
    (step : ∀ state a, a ∈ xs → I state → I (update state a) ∧ Q a (update state a))
    (preserve : ∀ state a b, a ∈ xs → b ∈ xs → I state → Q b state → Q b (update state a)) :
    I (xs.foldl update initial) ∧ ∀ a ∈ xs, Q a (xs.foldl update initial) := by
  have h := representsSummary xs update initial id
    (R := fun s pre => I s ∧ (∀ b ∈ pre, b ∈ xs) ∧ ∀ b ∈ pre, Q b s)
    ⟨start, by simp, by simp⟩ (by
      intro pre state a ha hs
      obtain ⟨hi, sub, covered⟩ := hs
      obtain ⟨next, qa⟩ := step state a ha hi
      refine ⟨next, ?_, ?_⟩
      · intro b hb
        rcases List.mem_append.mp hb with hb | hba
        · exact sub b hb
        · exact List.mem_singleton.mp hba ▸ ha
      · intro b hb
        rcases List.mem_append.mp hb with hb | hba
        · exact preserve state a b ha (sub b hb) hi (covered b hb)
        · exact List.mem_singleton.mp hba ▸ qa)
  exact ⟨h.1, h.2.2⟩

/-- Every fact established by the fold was true initially or introduced by
some item of the batch. Facts can be discarded and reintroduced arbitrarily. -/
theorem origins (xs : List A) (update : S → A → S) (initial : S)
    {I : S → Prop} {Q : F → S → Prop} {origin : A → F → Prop} (start : I initial)
    (step : ∀ state a, a ∈ xs → I state → I (update state a))
    (introduced : ∀ state a fact, a ∈ xs → I state →
      ¬ Q fact state → Q fact (update state a) → origin a fact) :
    I (xs.foldl update initial) ∧ ∀ fact, Q fact (xs.foldl update initial) →
      Q fact initial ∨ ∃ a ∈ xs, origin a fact := by
  classical
  refine List.foldlRecOn (motive := fun state => I state ∧ ∀ fact, Q fact state →
    Q fact initial ∨ ∃ a ∈ xs, origin a fact) xs update
    ⟨start, fun _ h => Or.inl h⟩ ?_
  intro state hs a ha
  refine ⟨step state a ha hs.1, ?_⟩
  intro fact hq
  by_cases old : Q fact state
  · exact hs.2 fact old
  · exact Or.inr ⟨a, ha, introduced state a fact ha hs.1 old hq⟩

end Engine.BatchFacts
