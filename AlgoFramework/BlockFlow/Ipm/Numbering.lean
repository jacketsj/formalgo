import BlockFlow.Impl.BuildData

/-!
# Computable numberings of the saddle system (PLAN D78)

`Fintype.equivFin` is an arbitrary choice, so no fixed program can be proved to lay out
tables in its order. These are the explicit numberings `numC`/`numP`/`numB` of
`Impl/BuildData`, with their codomains restated as `Fin (Fintype.card _)` so that they fit
`Saddle.systemWith`. The underlying index is unchanged.
-/
namespace BlockFlow.Ipm.Saddle

open BlockFlow

variable (I : BlockInstance)

theorem card_coord : I.m + (I.m + I.J) = Fintype.card I.Coord := by
  simp only [Fintype.card_sum, Fintype.card_fin]

theorem card_cut (l : ℕ) : l + I.J = Fintype.card (Fin l ⊕ Fin I.J) := by
  simp only [Fintype.card_sum, Fintype.card_fin]

theorem card_block : I.m + (I.m + I.K) = Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) := by
  simp only [Fintype.card_sum, Fintype.card_fin]

/-- Coordinates: flows, slacks, loads. -/
def coordNum : I.Coord ≃ Fin (Fintype.card I.Coord) :=
  (Impl.numC I).trans (finCongr (card_coord I))

/-- Price columns: cuts, then loads. -/
def cutNum (l : ℕ) : (Fin l ⊕ Fin I.J) ≃ Fin (Fintype.card (Fin l ⊕ Fin I.J)) :=
  (Impl.numP I l).trans (finCongr (card_cut I l))

/-- Blocks: flows, slacks, cost blocks. -/
def blockNum : (Fin I.m ⊕ Fin I.m ⊕ Fin I.K) ≃
    Fin (Fintype.card (Fin I.m ⊕ Fin I.m ⊕ Fin I.K)) :=
  (Impl.numB I).trans (finCongr (card_block I))

@[simp] theorem coordNum_val (c : I.Coord) : (coordNum I c).val = (Impl.numC I c).val := rfl

@[simp] theorem cutNum_val (l : ℕ) (c : Fin l ⊕ Fin I.J) :
    (cutNum I l c).val = (Impl.numP I l c).val := rfl

@[simp] theorem blockNum_val (c : Fin I.m ⊕ Fin I.m ⊕ Fin I.K) :
    (blockNum I c).val = (Impl.numB I c).val := rfl

end BlockFlow.Ipm.Saddle
