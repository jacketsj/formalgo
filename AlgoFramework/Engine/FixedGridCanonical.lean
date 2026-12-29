import Engine.FixedGridInteger

/-! Canonical signed word arrays have a unique exact integer
representation. Physical directed floors and exact additions
therefore agree with the primitive canonical encoding of their
represented source vectors. -/

namespace Engine.FixedGrid

-- Sketch: A canonical pair has one zero part. The two integer
-- sign cases recover its original natural magnitude.
theorem canonical_integerParts (p : Parts) (h : canonical p) :
    integerParts (integer p)=p := by
  rcases p with ⟨a,b⟩
  rcases h with h | h
  · change a=0 at h
    subst a
    cases b with
    | zero => rfl
    | succ b =>
      have hn : ¬(0:ℤ)≤-(b+1:ℕ) := by omega
      simp [integerParts,integer,hn] <;> omega
  · change b=0 at h
    subst b
    simp [integerParts,integer]

-- Sketch: Decode each canonical observed part pair and compare
-- the exact original integer at its indexed raw array cell.
theorem IntVectorRep.canonical_eq {n : ℕ} {a : List Parts} {v : Vector ℤ n}
    (h : IntVectorRep a v) (hc : ∀ p∈a,canonical p) :
    a=List.ofFn (fun i : Fin n => integerParts v[i.val]) := by
  apply Coordinates.ext h.length (by simp)
  funext i
  have hi : i.val < a.length := by rw [h.length]; exact i.isLt
  have hh := hc a[i.val] (List.getElem_mem hi)
  have he := h.entry i
  change Coordinates.read a i.val=Coordinates.read (List.ofFn fun j : Fin n => integerParts v[j.val]) i.val
  have hc' : canonical (Coordinates.read a i.val) := by
    simpa [Coordinates.read,List.getElem?_eq_getElem hi] using hh
  have hr : Coordinates.read (List.ofFn fun j : Fin n => integerParts v[j.val]) i.val=integerParts v[i.val] := by
    simp [Coordinates.read,i.isLt]
  rw [hr,←he,canonical_integerParts _ hc']

end Engine.FixedGrid
