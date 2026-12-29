import BlockFlow.Impl.BuildRat.Crossing

/-!
# Sorted columns and prefix tables

The comparator sees only block indices. Casting values commutes with
the sort and preserves the length-indexed prefix arrays.
-/

namespace BlockFlow.Impl.BuildRat

open Engine BlockFlow.Spec

variable {n m J L K N p q : ℕ}

noncomputable def prefixes (vs : List ℚ) (s : {l : List ℚ // l.length = vs.length + 1}) :
    {l : List ℝ // l.length = (vs.map liftQ).length + 1} :=
  ⟨s.1.map liftQ, by simp [s.2]⟩

theorem scan (z : ℚ) (vs : List ℚ) :
    Mapped (prefixes vs) (l3a_prefixLoopM z vs) (l3a_prefixLoopM (liftQ z) (vs.map liftQ)) := by
  induction vs generalizing z with
  | nil => exact Mapped.pure _
  | cons a vs ih =>
    refine (add z a).bind fun u => ?_
    exact (ih u).bind fun t => Mapped.pure _

def sorted {V : Type} (c : Cols V p q) : Cols V p q :=
  fun j => (c j).mergeSort fun a b => a.1 ≤ b.1

theorem sorted_eq (c : Cols ℚ p q) : colsOf (sorted c) = sorted (colsOf c) := by
  funext j
  exact List.map_mergeSort (fun _ _ _ _ => rfl)

theorem weights_eq (c : Cols ℚ p q) (j : Fin p) :
    (colsOf c j).map Prod.snd = ((c j).map Prod.snd).map liftQ := by
  simp only [colsOf, tableMap, List.map_map]
  rfl

theorem scanValues (z : ℚ) (c : Cols ℚ p q) (j : Fin p) :
    Mapped (List.map liftQ)
      (do let s ← l3a_prefixLoopM z ((c j).map Prod.snd); pure s.1)
      (do let s ← l3a_prefixLoopM (liftQ z) ((colsOf c j).map Prod.snd); pure s.1) := by
  rw [weights_eq]
  exact (scan z _).bind fun s => Mapped.pure _

end BlockFlow.Impl.BuildRat
