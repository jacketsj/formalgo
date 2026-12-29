import Engine.Functional

/-! Carry a description of the original input through a traversal.
All descriptions are proof data. Neither the itinerary nor the split
between past and future is a field of the program state. -/
namespace Engine.Kernel

variable {A B S T : Type} {init : A → S} {more : S → Prop}
    {step : S → S} {finish : S → B}

/-- Prove the postcondition for any mathematical itinerary of the input.
Itineraries may be nonunique. The invariant can omit the connection
between the pieces and the original input, which is supplied in the
step and exit cases. -/
theorem traceAll {work : A → Nat}
    (events : A → List T → Prop) (post : A → List T → B → Prop)
    (inv : A → List T → List T → S → Prop)
    (start : ∀ x xs, events x xs → xs.length ≤ work x ∧ inv x [] xs (init x))
    (move : ∀ x done a rest s, events x (done ++ a :: rest) → inv x done (a :: rest) s →
      more s ∧ inv x (done ++ [a]) rest (step s))
    (stop : ∀ x done s, events x done → inv x done [] s →
      ¬ more s ∧ post x done (finish s)) :
    (recurrence init more (act step) finish).RunsFor
      (fun x => ∃ xs, events x xs) (fun x y => ∀ xs, events x xs → post x xs y) work := by
  apply Functional.all (Functional.recurrence (Functional.act step) init more finish)
    (R := events) (post := post)
  refine ⟨3, ?_⟩
  rintro ⟨x, xs⟩ a ⟨eq, hx⟩
  subst a
  obtain ⟨size, first⟩ := start x xs hx
  let during := fun done rest s => events x (done ++ rest) ∧ inv x done rest s
  have advance : ∀ done a rest s, during done (a :: rest) s →
      more s ∧ during (done ++ [a]) rest (step s) := by
    rintro done a rest s ⟨all, part⟩
    obtain ⟨go, next⟩ := move x done a rest s all part
    exact ⟨go, by simpa using all, next⟩
  have endOf : ∀ done s, during done [] s → ¬ more s := by
    rintro done s ⟨all, part⟩
    exact (stop x done s (by simpa using all) part).1
  obtain ⟨t, run, _, last⟩ := recurrence_trace (finish := finish)
    (init := init) (x := x) (xs := xs) during advance endOf ⟨hx,first⟩
  exact ⟨_, _, run, (stop x xs t hx last).2, by dsimp; omega⟩

end Engine.Kernel
