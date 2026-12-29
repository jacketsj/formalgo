import BlockFlow.Impl.BuildRat.Primitives

/-!
# Interpreting simultaneous row and column updates

Keep the two views of an entry synchronized. Appending a crossing
edge preserves order on both sides, including the absolute value
stored for the column sampler.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

abbrev Rows (A : Type) (N p : ℕ) := Fin N → List (Fin p × A × A)
abbrev Cols (A : Type) (p q : ℕ) := Fin p → List (Fin q × A)

noncomputable def rowCell (z : Fin p × ℚ × ℚ) : Fin p × ℝ × ℝ := (z.1, z.2.1, z.2.2)
noncomputable def colCell (z : Fin q × ℚ) : Fin q × ℝ := (z.1, z.2)

noncomputable def rowsOf (r : Rows ℚ N p) : Rows ℝ N p := tableMap (List.map rowCell) r
noncomputable def colsOf (c : Cols ℚ p q) : Cols ℝ p q := tableMap (List.map colCell) c

noncomputable def pair (z : Rows ℚ N p × Cols ℚ p q) := (rowsOf z.1, colsOf z.2)

noncomputable def state (z : Rows ℚ N p × Cols ℚ p q × (Fin p → ℚ)) :=
  (rowsOf z.1, colsOf z.2.1, tableMap liftQ z.2.2)

theorem extend (r : Rows ℚ N p) (c : Cols ℚ p q)
    (i : Fin N) (j : Fin p) (k : Fin q) (v a : ℚ) :
    Mapped pair
      (pure (Function.update r i (r i ++ [(j, v, a)]), Function.update c j (c j ++ [(k, a)])))
      (pure (Function.update (rowsOf r) i (rowsOf r i ++ [(j, (v : ℝ), (a : ℝ))]),
        Function.update (colsOf c) j (colsOf c j ++ [(k, (a : ℝ))]))) := by
  unfold Mapped
  apply RatLink.pure
  simp only [pair, rowsOf, colsOf, tableMap_update, List.map_append, List.map_cons, List.map_nil]
  rfl

variable (r : Rows ℚ (m + (m + J)) (L + J))
variable (c : Cols ℚ (L + J) (m + (m + K)))

theorem crossFlow (k : Fin L) (d : ℚ) (e : Fin m) :
    Mapped pair (l3a_crossFlowUpdate x k d r c e)
      (l3a_crossFlowUpdate x.real k d (rowsOf r) (colsOf c) e) := by
  unfold l3a_crossFlowUpdate
  refine (div (x.flow e) d).bind fun v => ?_
  refine (abs v).bind fun a => ?_
  exact extend r c (l3a_cFlow e) (l3a_pCut k) (l3a_bFlow e) v a

theorem crossSlack (k : Fin L) (d : ℚ) (e : Fin m) :
    Mapped pair (l3a_crossSlackUpdate x k d r c e)
      (l3a_crossSlackUpdate x.real k d (rowsOf r) (colsOf c) e) := by
  unfold l3a_crossSlackUpdate
  refine (div (x.slack e) d).bind fun v => ?_
  refine (abs v).bind fun a => ?_
  exact extend r c (l3a_cSlack e) (l3a_pCut k) (l3a_bSlack e) v a

end BlockFlow.Impl.BuildRat
