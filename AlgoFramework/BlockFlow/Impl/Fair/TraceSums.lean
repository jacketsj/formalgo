import BlockFlow.Gen.GridValue
import BlockFlow.Gen.RatWidthLinear
import BlockFlow.Spec.GridScan
import BlockFlow.Spec.RationalRun
import BlockFlow.Impl.Fair.RowsMeasure

/-!
# Operand bounds for both kinds of fair-cut scans

Long incidence scans start with data on one common grid. Their
magnitude pays only logarithmically for the number of terms.
Potential scans may have unrelated denominators but see only
the rows containing the current vertex.
-/

namespace BlockFlow.Impl.Fair.Trace

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E w v d l W : ℕ}

def Cells (D w : ℕ) (f : Fin m → ℚ) := ∀ i, GridValue D w (f i)

variable {X : Type} {f : X → ℚ}

-- Sketch: Apply the count-indexed grid scan at exact length,
-- then enlarge both its operand and final magnitude bounds.
theorem common (xs : List X) (h : ∀ x, GridValue D w (f x))
    (hd : GridSize d D) (hl : xs.length ≤ 2 ^ l) (hW : d + (l + w) + 1 ≤ W) :
    RatRun W (sumListM 0 f xs) (GridValue D (l + w)) := by
  have hm : xs.length * 2 ^ w ≤ 2 ^ (l+w) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hl
  have hs := gridSum (M := 2 ^ w) xs f
    (fun x => ⟨(h x).grid, by exact_mod_cast (h x).mag⟩) hd.1
  refine ⟨ratWidthTrace_mono hs.1 (le_trans ?_ hW), ?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hd.2)
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hm)) 1
  · exact hs.2.mono fun a ha => ⟨ha.1, ha.2.trans (by exact_mod_cast hm)⟩

-- Sketch: Add a single new denominator at each incidence.
-- Each accumulator in a prefix has width at most the final width.
theorem sparse (xs : List X) (h : ∀ x, RatWidth w (f x))
    (hW : 1 + xs.length * (w + 1) ≤ W) :
    RatRun W (sumListM 0 f xs) (RatWidth W) := by
  let I := fun j => RatWidth (1 + j * (w + 1))
  have ht : ∀ j ≤ xs.length, 1 + j * (w + 1) ≤ W :=
    fun j hj => (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _).trans hW
  have hr : ∀ j < xs.length, ∀ a x, I j a →
      RatBounded (OpWidth W) (Method.ask (R := OpRet ℚ) (.add a (f x))) (I (j+1)) := by
    intro j hj a x ha
    have he := ht (j+1) hj
    rw [Nat.succ_mul] at he
    have ha' : RatWidth (1 + j * (w + 1)) a := ha
    have hp : OpWidth W (.add a (f x)) :=
      ⟨ha'.mono (ht _ hj.le), (h x).mono (by omega)⟩
    have hb := widthBounded_ask W (.add a (f x)) hp rfl
    refine hb.mono fun b hb => ?_
    subst b
    exact (ha'.add_tight (h x)).mono (by rw [Nat.succ_mul]; omega)
  have hz : I 0 0 := by simp only [I, RatWidth, Nat.zero_mul, Nat.add_zero]; decide
  have hs := RatBounded.foldCount xs.length 0 xs (by simp) hr hz
  rw [Nat.zero_add] at hs
  exact ⟨hs.1, hs.2.mono fun _ hi => RatWidth.mono hi hW⟩

end BlockFlow.Impl.Fair.Trace
