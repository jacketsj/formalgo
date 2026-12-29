import Engine.Library.Extremum

/-! Maximum score selection with an explicit initial candidate. -/
namespace Engine.Extremum
variable {α β γ : Type*} [LinearOrder γ]

/-- One pass over the keys. Store just the current representative. -/
def best (xs : List α) (item : α → β) (score : β → γ) (seed : β) : β :=
  xs.foldl (fun z a => if score z < score (item a) then item a else z) seed

variable (item : α → β) (score : β → γ) (seed : β) {xs : List α}

theorem best_le_iff {b : γ} :
    score (best xs item score seed) ≤ b ↔
      score seed ≤ b ∧ ∀ a ∈ xs, score (item a) ≤ b := by
  induction xs generalizing seed with
  | nil => simp [best]
  | cons a xs ih =>
    have e : best (a :: xs) item score seed =
        best xs item score (if score seed < score (item a) then item a else seed) := rfl
    rw [e, ih]
    simp only [List.forall_mem_cons]
    split
    · rename_i h
      exact ⟨fun ⟨l,r⟩ => ⟨le_trans (le_of_lt h) l,l,r⟩, fun h => h.2⟩
    · rename_i h
      exact ⟨fun ⟨l,r⟩ => ⟨l,le_trans (le_of_not_gt h) l,r⟩, fun h => ⟨h.1,h.2.2⟩⟩

theorem le_best {a : α} (mem : a ∈ xs) :
    score (item a) ≤ score (best xs item score seed) :=
  ((best_le_iff (xs := xs) item score seed).mp le_rfl).2 a mem

theorem seed_le_best : score seed ≤ score (best xs item score seed) :=
  ((best_le_iff (xs := xs) item score seed).mp le_rfl).1

theorem best_mem : best xs item score seed = seed ∨
    ∃ a ∈ xs, best xs item score seed = item a := by
  induction xs generalizing seed with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    let z := if score seed < score (item a) then item a else seed
    have e : best (a :: xs) item score seed = best xs item score z := rfl
    rw [e]
    rcases ih z with h | ⟨u,hu,h⟩
    · rw [h]
      unfold z
      split
      · exact Or.inr ⟨a,List.mem_cons_self,rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,h⟩

end Engine.Extremum
