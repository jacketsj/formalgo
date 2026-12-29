import Engine.Library.FlatRuns.CSRCorrect

/-! A canonical ordered sparse CSR family has a strictly sorted
labeled-key encoding. This gives a simple ordered identification
principle for radix-produced sparse rows. -/

namespace Engine.Library.FlatRuns.CSR

/-- If each represented row is strictly sorted and fits in the
common radix, the complete labeled encoding is strictly sorted. -/
-- Sketch: Within a row the common label preserves order.
-- Every following row has larger label and all payloads are
-- smaller than one radix, separating consecutive row groups.
theorem encodeRows_sorted (B s : ℕ) (rs : List (List ℕ)) (hB : 0<B)
    (h : ∀ r∈rs, r.Pairwise (· < ·) ∧ ∀ j∈r,j < B) :
    (encodeRows B s rs).Pairwise (· < ·) := by
  induction rs generalizing s with
  | nil => simp [encodeRows]
  | cons r rs ih =>
    simp only [encodeRows,List.pairwise_append]
    refine ⟨?_,ih (s+1) (fun r hr => h r (by simp [hr])),?_⟩
    · rw [List.pairwise_map]
      exact ((h r (by simp)).1).imp (fun h => by omega)
    · intro a ha b hb
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,v,hv,rfl⟩ := (mem_encodeRows B (s+1) rs b).mp hb
      have hj' := (h r (by simp)).2 j hj
      calc
        _ < (s+1)*B := by rw [Nat.succ_mul]; omega
        _ ≤ (s+1+i.val)*B := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _

end Engine.Library.FlatRuns.CSR
