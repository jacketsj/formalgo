import Engine.RationalFloorFoldWord
import BlockFlow.Impl.Projection.RationalFloorWord

/-! # Exact guarded floor traversal on a normalized vector

The input and expected rounded result each fit the public cap.
The indexed traversal overwrites one cell at a time, so every
floor sees its original rational operand.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Approx BlockFlow.Gen

variable {n : Nat}

def floorPrefix (D i : Nat) (a : Fin n → ℚ) : List Words :=
  List.ofFn (fun j => encode (if j.val < i then gridFloorRat D (a j) else a j))

private theorem floorWithin {w : Nat} {a : ℚ} (h : RatWidth w a) :
    Guard.within (2^w) (encode a) :=
  Guard.within_of_fits (Finite.RationalService.width_fits h) le_rfl

-- Sketch: The next untouched cell contains the original operand.
-- The compiled signed floor has the expected canonical result,
-- and both representations fit the guard.
theorem floorStep {w D i : Nat} (hi : i < n) (a : Fin n → ℚ)
    (ha : RatWidth w (a ⟨i,hi⟩)) (hz : RatWidth w (gridFloorRat D (a ⟨i,hi⟩))) :
    FloorFold.step (2^w,D,n) (1,floorPrefix D i a) i = (1,floorPrefix D (i+1) a) := by
  let j : Fin n := ⟨i,hi⟩
  have hr : ScatterFold.read (floorPrefix D i a) i = encode (a j) := by
    simp [ScatterFold.read,floorPrefix,hi,j]
  have hfloor : gridFloor (D,encode (a j)) = encode (gridFloorRat D (a j)) :=
    gridFloor_encode D (a j)
  have hg := FloorGuard.run_exact (x := (2^w,D,encode (a j))) (floorWithin ha)
    (by rw [hfloor]; exact floorWithin hz)
  unfold FloorFold.step FloorFold.request
  dsimp only
  rw [hr,hg,hfloor]
  change (1,(floorPrefix D i a).set i (encode (gridFloorRat D (a j)))) = _
  congr 1
  apply List.ext_getElem
  · simp [floorPrefix]
  · intro k hk hk'
    by_cases hki : k = i
    · subst k
      simp [floorPrefix,j]
    · have he : k ≤ i ↔ k < i := by omega
      rw [List.getElem_set_ne (Ne.symm hki)]
      simp [floorPrefix,he]

-- Sketch: Each exact prefix step advances one cell while
-- retaining the success flag. The full prefix is the desired
-- pointwise canonical floor.
theorem floorOutput_exact {w D : Nat} (a : Fin n → ℚ)
    (ha : ∀ i, RatWidth w (a i)) (hz : ∀ i, RatWidth w (gridFloorRat D (a i))) :
    (FloorFold.output ((2^w,D,n),1,List.ofFn (encode ∘ a))).2 =
      (1,List.ofFn (fun i => encode (gridFloorRat D (a i)))) := by
  let p := (2^w,D,n)
  have h (j : Nat) (hj : j ≤ n) :
      (List.range j).foldl (FloorFold.step p) (1,List.ofFn (encode ∘ a)) =
        (1,floorPrefix D j a) := by
    induction j with
    | zero => simp [floorPrefix,Function.comp_def]
    | succ j ih =>
      have hi : j < n := by omega
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih hi.le]
      exact floorStep hi a (ha ⟨j,hi⟩) (hz ⟨j,hi⟩)
  change (List.range n).foldl (FloorFold.step p) (1,List.ofFn (encode ∘ a)) = _
  rw [h n le_rfl]
  simp [floorPrefix]

end BlockFlow.Impl.Projection.ReplayWords
