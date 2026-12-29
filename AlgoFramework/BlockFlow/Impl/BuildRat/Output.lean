import BlockFlow.Impl.BuildRat.Coefficients
import BlockFlow.Impl.BuildRat.Prefix

/-!
# Reinterpreting the builder result

Lengths, block indices and column positions are preserved. The
prefix reader includes the default value, so this simulation is
independent of bounds on the stored arrays.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

variable (x : IpmIn ℚ n m J L K)

variable (r : Rows ℚ (m + (m + J)) (L + J))
variable (c : Cols ℚ (L + J) (m + (m + K)))

noncomputable def output (z : SysData ℚ N p q × FCoefs ℚ N) :=
  (z.1.real, realCoefs z.2)

theorem getD (l : List ℚ) (i : ℕ) (z : ℚ) :
    (l.map liftQ).getD i (liftQ z) = liftQ (l.getD i z) := by
  simp only [List.getD, List.getElem?_map]
  cases l[i]? <;> rfl

private theorem cells {A : Type} {a b : Fin N → ℕ}
    {f : (i : Fin N) → Fin (a i) → A} {g : (i : Fin N) → Fin (b i) → A}
    (h : ∀ i, a i = b i) (he : ∀ i j, f i j = g i (j.cast (h i))) :
    HEq f g := by
  have e := funext h
  subst b
  exact heq_of_eq (funext fun i => funext fun j => he i j)

-- Sketch: Open only the constructors and commute casts with list
-- reads. All dependent length fields are shared after simplification.
theorem finish (z lo : ℚ) (f : Fin (m + (m + J)) → ℚ × ℚ × ℚ)
    (v : Fin (m + (m + K)) → ℚ) (g : Fin (L + J) → ℚ)
    (pre : Fin (L + J) → List ℚ) :
    output (l3a_mkOut x z lo f v g r c pre) =
      l3a_mkOut x.real (liftQ z) (liftQ lo) (tableMap triple f) (tableMap liftQ v) (tableMap liftQ g)
        (rowsOf r) (colsOf c) (tableMap (List.map liftQ) pre) := by
  simp only [output, l3a_mkOut, SysData.real, rowsOf, colsOf, tableMap, List.length_map,
    List.get_eq_getElem, List.getElem_map, getD]
  congr 2
  all_goals first | (funext i; simp) | (refine cells (by intro i; simp) ?_; intros; rfl)

end BlockFlow.Impl.BuildRat
