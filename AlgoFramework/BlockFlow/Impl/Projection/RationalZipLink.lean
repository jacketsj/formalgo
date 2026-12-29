import Engine.RationalZipFold
import BlockFlow.Impl.Finite.RationalService

/-! # Link an aligned physical rational update

The scatter pass changes each left operand once, in vertex order.
When the operands and exact result fit the common cap, the
result is the canonical pointwise product or quotient of the two
source arrays. The proof uses an exact prefix of updated cells.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n : Nat}

def zipValue (tag : Nat) (a b : ℚ) : ℚ := if tag = 3 then a*b else a/b

def zipInput (cap tag : Nat) (a b : Fin n → ℚ) : ZipFold.Input :=
  ((cap,n,tag,List.ofFn (encode ∘ b)),1,List.ofFn (encode ∘ a))

private theorem zip_reply {tag : Nat} (htag : tag = 3 ∨ tag = 4) (a b : ℚ) :
    Service.reply (tag,encode a,encode b) = Service.scalar (encode (zipValue tag a b)) := by
  rcases htag with rfl | rfl <;> simp [Service.reply,zipValue,mul_encode,div_encode]

private theorem zipWithin {w : Nat} {a : ℚ} (h : RatWidth w a) :
    Guard.within (2^w) (encode a) :=
  Guard.within_of_fits (Finite.RationalService.width_fits h) le_rfl

def zipPrefix (tag i : Nat) (a b : Fin n → ℚ) : List Words :=
  List.ofFn (fun j => encode (if j.val < i then zipValue tag (a j) (b j) else a j))

-- Sketch: At the next target index, the prefix table still
-- stores its original left operand. All three checked words
-- meet the public bound, so one guarded update writes the
-- exact result at that index and preserves all other cells.
theorem zipStep {w tag i : Nat} (htag : tag = 3 ∨ tag = 4) (hi : i < n)
    (a b : Fin n → ℚ) (ha : RatWidth w (a ⟨i,hi⟩)) (hb : RatWidth w (b ⟨i,hi⟩))
    (hz : RatWidth w (zipValue tag (a ⟨i,hi⟩) (b ⟨i,hi⟩))) :
    ScatterFold.step ZipFold.term (2^w,n,tag,List.ofFn (encode ∘ b))
      (1,zipPrefix tag i a b) i = (1,zipPrefix tag (i+1) a b) := by
  let j : Fin n := ⟨i,hi⟩
  have hr : ScatterFold.read (zipPrefix tag i a b) i = encode (a j) := by
    simp [ScatterFold.read,zipPrefix,hi,j]
  have hs : ScatterFold.read (List.ofFn (encode ∘ b)) i = encode (b j) := by
    simp [ScatterFold.read,hi,j]
  have hq := zip_reply htag (a j) (b j)
  have hg := Guard.run_exact (x := (2^w,tag,encode (a j),encode (b j)))
    (zipWithin ha) (zipWithin hb) (by rw [hq]; exact zipWithin hz)
  unfold ScatterFold.step ScatterFold.request ZipFold.term
  dsimp only
  rw [hr,hs,hg,hq]
  change (1,(zipPrefix tag i a b).set i (encode (zipValue tag (a j) (b j)))) = _
  congr 1
  apply List.ext_getElem
  · simp [zipPrefix]
  · intro k hk hk'
    have hkn : k < n := by simpa [zipPrefix] using hk'
    by_cases hki : k = i
    · subst k
      simp [zipPrefix,j,hi]
    · have he : k ≤ i ↔ k < i := by omega
      rw [List.getElem_set_ne (Ne.symm hki)]
      simp [zipPrefix,he]

-- Sketch: Induct on the cursor through the exact prefix of
-- already replaced cells. At n every vertex has been updated.
theorem zipOutput_exact {w tag : Nat} (htag : tag = 3 ∨ tag = 4)
    (a b : Fin n → ℚ) (ha : ∀ i, RatWidth w (a i)) (hb : ∀ i, RatWidth w (b i))
    (hz : ∀ i, RatWidth w (zipValue tag (a i) (b i))) :
    (ZipFold.output (zipInput (2^w) tag a b)).2 =
      (1,List.ofFn (fun i => encode (zipValue tag (a i) (b i)))) := by
  let p := (2^w,n,tag,List.ofFn (encode ∘ b))
  have h (j : Nat) (hj : j ≤ n) :
      (List.range j).foldl (ScatterFold.step ZipFold.term p)
        (1,List.ofFn (encode ∘ a)) = (1,zipPrefix tag j a b) := by
    induction j with
    | zero => simp [zipPrefix,Function.comp_def]
    | succ j ih =>
      have hi : j < n := by omega
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih hi.le]
      exact zipStep htag hi a b (ha ⟨j,hi⟩) (hb ⟨j,hi⟩) (hz ⟨j,hi⟩)
  have hfinal : zipPrefix tag n a b =
      List.ofFn (fun i => encode (zipValue tag (a i) (b i))) := by
    simp [zipPrefix]
  change (List.range n).foldl (ScatterFold.step ZipFold.term p) (1,List.ofFn (encode ∘ a)) = _
  rw [h n le_rfl,hfinal]

end BlockFlow.Impl.Projection.ReplayWords
