import BlockFlow.Ipm.Saddle
import BlockFlow.Gen.CutOverlap
import BlockFlow.Rbcd.RowSupport

/-!
# L5: price support from cut overlap

Paper §4, construction of M. Each flow or slack row sees only cuts
meeting the endpoints of its split edge. An additional load price
is uniquely determined by the flow group or the load coordinate.
The support bound holds even if some cut weights vanish.
-/

namespace BlockFlow.Ipm.Saddle

open BlockFlow.Ipm.PriceRep BlockFlow.Gen.CutCoords Finset

variable {I : BlockInstance} {𝒞 : List (Finset (Fin (I.n + I.m)))} {L : ℕ}

-- Sketch: Use the midpoint and tail for a flow, or the midpoint and head
-- for a slack. If neither endpoint occurs, the difference is zero.
private theorem cut_support (X : I.Coord → ℝ) (hc : Overlap 𝒞 L) (u : I.Coord) :
    ∃ K : Finset (Fin 𝒞.length), K.card ≤ 2 * L ∧
      ∀ k, I.AT (colQ I X 𝒞 (.inl k)) u ≠ 0 → k ∈ K := by
  let A (v : Fin (I.n + I.m)) := univ.filter fun k => v ∈ 𝒞.get k
  have hA (v w) : (A v ∪ A w).card ≤ 2 * L := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hc v) (hc w))
  rcases u with e | e | j
  · refine ⟨_, hA (Fin.natAdd I.n e) (Fin.castAdd I.m (I.G.tail e)), fun k hk => ?_⟩
    by_contra hn
    simp [A] at hn
    apply hk
    simp [BlockInstance.AT, colQ, priceOf, ind, hn.1, hn.2]
  · refine ⟨_, hA (Fin.natAdd I.n e) (Fin.castAdd I.m (I.G.head e)), fun k hk => ?_⟩
    by_contra hn
    simp [A] at hn
    apply hk
    simp [BlockInstance.AT, colQ, priceOf, ind, hn.1, hn.2]
  · exact ⟨∅, by simp, fun k hk => False.elim (hk rfl)⟩

-- Sketch: A slack sees no load price. For the other two cases the
-- indicated singleton contains every nonzero load entry.
private theorem load_support (X : I.Coord → ℝ) (u : I.Coord) :
    ∃ J : Finset (Fin I.J), J.card ≤ 1 ∧
      ∀ j, I.AT (colQ I X 𝒞 (.inr j)) u ≠ 0 → j ∈ J := by
  rcases u with e | e | i
  · refine ⟨{I.group e}, by simp, fun j hj => ?_⟩
    by_contra hn
    apply hj
    simp [BlockInstance.AT, colQ, loadPrice, Ne.symm (show j ≠ I.group e by simpa using hn)]
  · exact ⟨∅, by simp, fun j hj => False.elim (hj rfl)⟩
  · refine ⟨{i}, by simp, fun j hj => ?_⟩
    by_contra hn
    apply hj
    simp [BlockInstance.AT, colQ, loadPrice, Ne.symm (show j ≠ i by simpa using hn)]

-- Sketch: Inject the nonzero columns into the union of these two sets.
theorem system_rowSupport {X : I.Coord → ℝ} (y : I.Row → ℝ) (st : I.Stage)
    {gC : (Fin I.J → ℝ) → Fin I.J → ℝ} {h α mu : ℝ}
    (hyp : Hyp I X 𝒞 gC h α mu) (hτ : 0 ≤ st.tau) (hc : Overlap 𝒞 L) :
    (system X y st gC 𝒞 hyp hτ).RowSupport (2 * L + 1) := by
  intro c
  let u := (Fintype.equivFin I.Coord).symm c
  let e := (Fintype.equivFin (Fin 𝒞.length ⊕ Fin I.J)).symm
  obtain ⟨K, hK, hk⟩ := cut_support X hc u
  obtain ⟨J, hJ, hj⟩ := load_support (𝒞 := 𝒞) X u
  let T : Finset (Fin 𝒞.length ⊕ Fin I.J) := K.image Sum.inl ∪ J.image Sum.inr
  have hT : T.card ≤ 2 * L + 1 :=
    (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans hK) (card_image_le.trans hJ))
  refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) hT
  intro j hmem
  have hn : X u * I.AT (colQ I X 𝒞 (e j)) u ≠ 0 := (mem_filter.mp hmem).2
  have hne := right_ne_zero_of_mul hn
  change e j ∈ T
  cases hcol : e j with
  | inl k =>
    rw [hcol] at hne
    exact mem_union_left _ (mem_image_of_mem _ (hk k hne))
  | inr i =>
    rw [hcol] at hne
    exact mem_union_right _ (mem_image_of_mem _ (hj i hne))

end BlockFlow.Ipm.Saddle
