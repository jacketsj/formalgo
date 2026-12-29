import Engine.MethodLoop

/-! Standard Lean monadic left and right folds also preserve their
traversal structure after service linking and closing a unit-state provider. -/

namespace Engine.Method

variable {Q J A S : Type} {R : Q → Type} {T : J → Type}

theorem foldlM_link (impl : Reduction R T) (step : S → A → Method R S)
    (seed : S) (xs : List A) :
    (xs.foldlM step seed).link impl =
      xs.foldlM (fun s a => (step s a).link impl) seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons a rest ih => simp only [List.foldlM_cons, link_bind, ih]

theorem foldrM_link (impl : Reduction R T) (step : A → S → Method R S)
    (seed : S) (xs : List A) :
    (xs.foldrM step seed).link impl =
      xs.foldrM (fun a s => (step a s).link impl) seed := by
  induction xs with
  | nil => simp only [List.foldrM_nil]; rfl
  | cons a rest ih => simp only [List.foldrM_cons, link_bind, ih]

end Engine.Method

namespace Engine.Provider

variable {Q A S : Type} {R : Q → Type}

/-- Closing a monadic left fold gives the corresponding ordinary fold. -/
theorem unit_execute_foldlM (d : Provider R Unit) (step : S → A → Method R S)
    (seed : S) (xs : List A) :
    (d.execute (xs.foldlM step seed)).value =
      xs.foldl (fun s a => (d.execute (step s a)).value) seed := by
  induction xs generalizing seed with
  | nil => rfl
  | cons a rest ih => simp only [List.foldlM_cons, unit_execute_bind, List.foldl_cons, ih]

/-- Closing a monadic right fold gives the corresponding ordinary fold. -/
theorem unit_execute_foldrM (d : Provider R Unit) (step : A → S → Method R S)
    (seed : S) (xs : List A) :
    (d.execute (xs.foldrM step seed)).value =
      xs.foldr (fun a s => (d.execute (step a s)).value) seed := by
  induction xs with
  | nil => simp only [List.foldrM_nil, List.foldr_nil]; rfl
  | cons a rest ih => simp only [List.foldrM_cons, unit_execute_bind, List.foldr_cons, ih]

/-- The state component of a closed left fold is constant. -/
theorem run_foldlM (d : Provider R Unit) (step : S → A → Method R S)
    (seed : S) (xs : List A) (u : Unit) :
    (d.run (xs.foldlM step seed) u).value =
      (xs.foldl (fun s a => (d.execute (step s a)).value) seed, ()) := by
  cases u
  exact Prod.ext (unit_execute_foldlM d step seed xs) (Subsingleton.elim ..)

/-- The state component of a closed right fold is constant. -/
theorem run_foldrM (d : Provider R Unit) (step : A → S → Method R S)
    (seed : S) (xs : List A) (u : Unit) :
    (d.run (xs.foldrM step seed) u).value =
      (xs.foldr (fun a s => (d.execute (step a s)).value) seed, ()) := by
  cases u
  exact Prod.ext (unit_execute_foldrM d step seed xs) (Subsingleton.elim ..)

end Engine.Provider
