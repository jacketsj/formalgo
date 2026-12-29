import Engine.Recurrence
import Engine.Promise

/-! Reason about a loop by a mathematical list of visits. The visit
list occurs only in the invariant. No counter, list of pending actions,
or input copy is needed in the program. -/

namespace Engine.Kernel

variable {A B S T X : Type} {init : A → S} {more : S → Prop}
    {step : S → S} {finish : S → B}

/-- Each transition removes one logical visit. The two lists denote
the already observed prefix and the still outstanding suffix. -/
theorem Repeat.follow (inv : List T → List T → S → Prop)
    (move : ∀ done a rest s, inv done (a :: rest) s →
      more s ∧ inv (done ++ [a]) rest (step s))
    (stop : ∀ done s, inv done [] s → ¬ more s)
    {done rest : List T} {s : S} (start : inv done rest s) :
    ∃ t, Repeat more (act step) s t (2 * rest.length + 1) ∧
      inv (done ++ rest) [] t := by
  induction rest generalizing s done with
  | nil =>
    rw [List.append_nil]
    exact ⟨s, .stop (stop done s start), start⟩
  | cons a rest ih =>
    obtain ⟨go, advance⟩ := move _ _ _ _ start
    obtain ⟨t, run, complete⟩ := ih advance
    refine ⟨t, ?_, by simpa [List.append_assoc] using complete⟩
    rw [List.length_cons, show 2 * (rest.length + 1) + 1 =
      1 + 1 + (2 * rest.length + 1) by omega]
    exact .step go ⟨rfl, rfl⟩ run

/-- Exact work for a specified trace, including the initial and final
operations. The final assertion may refer to the entire logical trace. -/
theorem recurrence_trace (inv : List T → List T → S → Prop)
    (move : ∀ done a rest s, inv done (a :: rest) s →
      more s ∧ inv (done ++ [a]) rest (step s))
    (stop : ∀ done s, inv done [] s → ¬ more s)
    {x : A} {xs : List T} (start : inv [] xs (init x)) :
    ∃ t, (recurrence init more (act step) finish).run x (finish t)
      (2 * xs.length + 3) ∧ inv xs [] t := by
  obtain ⟨t, run, complete⟩ := Repeat.follow inv move stop start
  exact ⟨t, ⟨t, 2 * xs.length + 2, 1,
    ⟨init x, 1, 2 * xs.length + 1, ⟨rfl, rfl⟩, run, by omega⟩, ⟨rfl, rfl⟩, rfl⟩,
    complete⟩

/-- A loop with a different logical trace for each represented input
is a composable subroutine. The context may contain arbitrary evidence. -/
theorem traceTriple {pre : X → A → Prop} {post : X → B → Prop} {work : X → Nat}
    (inv : X → List T → List T → S → Prop)
    (start : ∀ x a, pre x a → ∃ xs, xs.length ≤ work x ∧ inv x [] xs (init a))
    (move : ∀ x done a rest s, inv x done (a :: rest) s →
      more s ∧ inv x (done ++ [a]) rest (step s))
    (stop : ∀ x done s, inv x done [] s → ¬ more s ∧ post x (finish s)) :
    (recurrence init more (act step) finish).Triple pre post work := by
  refine ⟨3, fun x a h => ?_⟩
  obtain ⟨xs, size, first⟩ := start _ _ h
  obtain ⟨t, run, last⟩ := recurrence_trace (finish := finish) (inv x) (move x)
    (fun done s hs => (stop x done s hs).1) first
  exact ⟨_, _, run, (stop x xs t last).2, by omega⟩

/-- The input promise supplies a trace, which determines the iteration
count. Only the public bound needs to be a function of the input. -/
theorem traceFor {valid : A → Prop} {goal : A → B → Prop} {work : A → Nat}
    (inv : A → List T → List T → S → Prop)
    (start : ∀ x, valid x → ∃ xs, xs.length ≤ work x ∧ inv x [] xs (init x))
    (move : ∀ x done a rest s, inv x done (a :: rest) s →
      more s ∧ inv x (done ++ [a]) rest (step s))
    (stop : ∀ x done s, inv x done [] s → ¬ more s ∧ goal x (finish s)) :
    (recurrence init more (act step) finish).RunsFor valid goal work :=
  traceTriple inv (by rintro x _ ⟨rfl, hx⟩; exact start _ hx) move stop

end Engine.Kernel
