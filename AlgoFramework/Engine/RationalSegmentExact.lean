import Engine.RationalSegmentData

/-!
# Exactness of the segmented accumulator

The safety bound can come from a shared denominator or from
a short membership list. Rows may overlap.
-/

namespace Engine.RationalWords.SegmentSums

variable {n m C : Nat} {r : Fin n → List (Fin m)} {f : Fin m → ℚ}

def accum (f : Fin m → ℚ) (xs : List (Fin m)) (i : Nat) :=
  ((xs.take i).map f).sum

/-- Bound exactly the values that the guarded service stores. -/
structure Safe (r : Fin n → List (Fin m)) (f : Fin m → ℚ) (C : Nat) : Prop where
  cell : ∀ i, Guard.within C (encode (f i))
  partials : ∀ j i, Guard.within C (encode (accum f (r j) i))

-- Sketch: Append the next indexed value after the existing prefix.
theorem accum_succ (xs : List (Fin m)) (i : Nat) (hi : i < xs.length) :
    accum f xs (i+1) = accum f xs i + f xs[i] := by
  unfold accum
  rw [List.take_succ_eq_append_getElem hi,List.map_append,List.sum_append]
  simp

theorem accum_final (xs : List (Fin m)) : accum f xs xs.length = (xs.map f).sum := by
  simp [accum]

-- Sketch: Match the guarded loop with the sum of every prefix,
-- then use the final guard to return the unchanged canonical word.
theorem row_exact (h : Safe r f C) (j : Fin n) :
    RowBatch.rowResult size term view post (pack r f C) j.val =
      (1, encode ((r j).map f).sum) := by
  let p := view (pack r f C).2.1 (RowBatch.header (pack r f C) j.val)
  let ref (i : Nat) := encode (accum f (r j) i)
  have hs : size p = (r j).length := row_size r f C j
  have ht (i : Nat) (hi : i < size p) : Guard.within C (term p i).2 := by
    rw [hs] at hi
    dsimp only [p]
    rw [term_eq r f C j i hi]
    exact h.cell _
  have hr (i : Nat) (hi : i < size p) :
      Service.reply ((term p i).1,ref i,(term p i).2) = Service.scalar (ref (i+1)) := by
    rw [hs] at hi
    dsimp only [p,ref]
    rw [term_eq r f C j i hi]
    simp [Service.reply, add_encode, accum_succ _ i hi]
  have hf := IndexFold.output_exact size term ((C,p),(1,zero)) ref
    (by simp [ref,accum,show zero=encode 0 from rfl]) (fun i _ => h.partials j i) ht hr
  let z := encode ((r j).map f).sum
  have hz : Guard.within C z := by
    simpa only [accum_final] using h.partials j (r j).length
  have hg : Guard.run (C,0,z,zero) = Service.scalar z := by
    rw [Guard.run_exact (x := (C,0,z,zero)) hz (Guard.zero_within _) hz]
    rfl
  have ho : IndexFold.output size term (RowBatch.rowInput view (pack r f C) j.val) =
      (1,z) := by
    change IndexFold.output size term ((C,p),(1,zero)) = _
    rw [hf,hs]
    dsimp only [ref]
    rw [accum_final]
  unfold RowBatch.rowResult
  rw [ho]
  change (min 1 (Guard.run (C,0,z,zero)).1,(Guard.run (C,0,z,zero)).2.1) = _
  rw [hg]
  rfl

-- Sketch: Extract the final shared-array cells from the row batch.
theorem build_exact (h : Safe r f C) :
    (build (pack r f C)).2 = List.ofFn (fun j => (1,encode ((r j).map f).sum)) := by
  unfold build RowBatch.build
  rw [RowBatch.output_rows _ _ _ _ _ (by simp [RowBatch.allocated])]
  apply List.ext_getElem
  · simp [RowBatch.allocated,pack]
  · intro i h₁ h₂
    let j : Fin n := ⟨i,by simpa using h₂⟩
    simpa [RowBatch.allocated,pack,j] using row_exact h j

end Engine.RationalWords.SegmentSums
