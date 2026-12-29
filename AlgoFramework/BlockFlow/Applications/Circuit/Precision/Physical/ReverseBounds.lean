import BlockFlow.Applications.Circuit.Precision.Physical.ReverseScan
import BlockFlow.Applications.Circuit.Precision.Physical.ForwardCorrect
import Engine.FixedGridBounds

/-! Local cap sufficiency for a reverse update. Each normalized
contribution has magnitude at most the consumed adjoint. A first
update can therefore require twice the current magnitude cap and
a second update three times that cap, even at a repeated address.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical
open Engine Engine.FixedGrid FloatWords

variable {n : Nat}

theorem parts_fit_of_magnitude (C : Nat) (t : Parts) (h : magnitude t ≤ C) : FitsParts C t :=
  ⟨(part_le_magnitude t).1.trans h,(part_le_magnitude t).2.trans h⟩

theorem transfer_magnitude_le (S r : Nat) (t : Parts) (hr : r ≤ S) :
    magnitude (transferWords S t r) ≤ magnitude t := by
  unfold transferWords ofRatio trunc Engine.FixedGrid.scale magnitude
  have h (a : Nat) : r*a/S ≤ a := by
    by_cases hz : S=0
    · simp [hz]
    · apply (Nat.div_le_iff_le_mul (Nat.pos_of_ne_zero hz)).mpr
      have hh := Nat.mul_le_mul_right a hr
      rw [Nat.mul_comm S a] at hh
      omega
  exact (Nat.add_le_add (h _) (h _)).trans (normalize_magnitude t)

theorem bump_bound (a : Vector Parts n) (i : Fin n) (t : Parts) (U T : Nat)
    (ha : ∀ j : Fin n, magnitude a[j.val] ≤ U) (ht : magnitude t ≤ T) :
    ∀ j : Fin n, magnitude (bumpWords a i t)[j.val] ≤ U+T := by
  intro j
  by_cases he : i=j
  · subst j
    rw [bumpWords,Vector.getElem_set_self]
    exact (add_magnitude _ _).trans (Nat.add_le_add (ha i) ht)
  · rw [bumpWords,Vector.getElem_set_ne _ _ (fun hh => he (Fin.ext hh))]
    exact (ha j).trans (Nat.le_add_right _ _)

theorem bump_padded (C U T : Nat) (a : Vector Parts n) (tail : List Parts)
    (i : Fin n) (t : Parts) (ha : ∀ j : Fin n, magnitude a[j.val] ≤ U)
    (ht : magnitude t ≤ T) (hC : U+T ≤ C) :
    bump C (a.toList++tail) i.val t=(bumpWords a i t).toList++tail := by
  unfold bump bumpWords
  rw [read_padded,List.set_append_left _ _ (by simpa using i.isLt),Vector.toList_set]
  rw [clampParts_exact _ _ (parts_fit_of_magnitude _ _
    ((add_magnitude _ _).trans ((Nat.add_le_add (ha i) ht).trans hC)))]

theorem two_bumps (C U : Nat) (a : Vector Parts n) (tail : List Parts)
    (i j : Fin n) (s t : Parts) (ha : ∀ k : Fin n, magnitude a[k.val] ≤ U)
    (hs : magnitude s ≤ U) (ht : magnitude t ≤ U) (hC : 3*U ≤ C) :
    bump C (bump C (a.toList++tail) i.val s) j.val t =
      (bumpWords (bumpWords a i s) j t).toList++tail := by
  rw [bump_padded C U U a tail i s ha hs (by omega)]
  exact bump_padded C (U+U) U _ tail j t (bump_bound a i s U U ha hs) ht (by omega)

end BlockFlow.Applications.Circuit.Precision.Physical
