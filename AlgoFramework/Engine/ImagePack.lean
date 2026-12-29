import Engine.Image

namespace Engine.Access.Offline

private def entriesFor (f : ℕ → ℕ) (keys : List ℕ) : MachineKit.Requests :=
  keys.filterMap fun i => if i = 0 ∨ f i = 0 then none else some (i, f i)

def pack (n : ℕ) (f : ℕ → ℕ) (cursor : ℕ) (out : List ℕ)
    (ho : ∀ i ∈ out, i ≠ 0) : Image where
  capacity := n
  entries := entriesFor f (List.range n)
  cursor := cursor
  output := out
  present := by
    intro e he
    obtain ⟨i, _, h⟩ := List.mem_filterMap.mp he
    split at h
    · contradiction
    · rename_i hn
      injection h with heq
      subst e
      exact ⟨fun hz => hn (Or.inl hz), fun hz => hn (Or.inr hz)⟩
  readable := ho

private theorem load_cell (f : ℕ → ℕ) (keys : List ℕ) (a : Array ℕ) {i : ℕ}
    (hi : i ≠ 0) (hl : i < a.size) :
    cell (load a (entriesFor f keys)) i =
      if i ∈ keys ∧ f i ≠ 0 then f i else cell a i := by
  induction keys generalizing a with
  | nil => simp [entriesFor, load]
  | cons j js ih =>
    by_cases hj : j = 0 ∨ f j = 0
    · rw [entriesFor, List.filterMap_cons, if_pos hj]
      change cell (load a (entriesFor f js)) i = _
      rw [ih a hl]
      by_cases he : j = i
      · subst j
        have hz := hj.resolve_left hi
        simp [hz]
      · simp [List.mem_cons, Ne.symm he]
    · rw [entriesFor, List.filterMap_cons, if_neg hj]
      change cell (load (a.setIfInBounds j (f j)) (entriesFor f js)) i = _
      rw [ih _ (by simpa using hl), cell_write]
      by_cases he : j = i
      · subst j
        have hn : f i ≠ 0 := fun hz => hj (Or.inr hz)
        simp [hl, hn]
      · simp [List.mem_cons, Ne.symm he]

theorem pack_cell {n cursor : ℕ} {f : ℕ → ℕ} {out : List ℕ}
    {ho : ∀ i ∈ out, i ≠ 0} {i : ℕ} (hi : i ≠ 0) (hl : i < n) :
    cell (pack n f cursor out ho).initial i = f i := by
  change cell (load (Array.replicate n 0) (entriesFor f (List.range n))) i = f i
  rw [load_cell _ _ _ hi (by simpa using hl)]
  by_cases hz : f i = 0 <;> simp [hl, hz]

theorem pack_length (n : ℕ) (f : ℕ → ℕ) (cursor : ℕ) (out : List ℕ)
    (ho : ∀ i ∈ out, i ≠ 0) : (pack n f cursor out ho).entries.length ≤ n := by
  simpa [pack, entriesFor] using (List.length_filterMap_le
    (l := List.range n) (f := fun i => if i = 0 ∨ f i = 0 then none else some (i, f i)))

end Engine.Access.Offline
