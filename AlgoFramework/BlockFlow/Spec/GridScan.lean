import BlockFlow.Spec.RationalScanBound

/-!
# Common-grid scalar and vector scans

The operand width is computed from the declared shared denominator
and absolute-magnitude allowance. Scan proofs combine exact checked
queries with the same-grid arithmetic invariants.
-/

namespace BlockFlow.Spec

open Engine BlockFlow.Gen

/-- Canonical rational width of the specified grid and magnitude. -/
def gridWidth (D M : ℕ) : ℕ := Nat.clog 2 D + Nat.clog 2 M + 1

-- Sketch: Ceiling logarithms give the two powers in the width theorem.
theorem gridWidth_of {D M : ℕ} {a : ℚ} (h : GridBound D M a) (hD : 0 < D) :
    RatWidth (gridWidth D M) a :=
  h.width hD (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

-- Sketch: Increasing the denominator and magnitude enlarges width.
theorem gridWidth_le {D E M N : ℕ} (hD : D ≤ E) (hM : M ≤ N) :
    gridWidth D M ≤ gridWidth E N := by
  unfold gridWidth
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.clog_mono_right 2 hD)
    (Nat.clog_mono_right 2 hM)) 1

variable {D M N K : ℕ} {a b : ℚ}

-- Sketch: Exact same-grid addition adds the magnitude allowances.
theorem gridAdd (ha : GridBound D M a) (hb : GridBound D N b) (hD : 0 < D)
    (hK : M+N ≤ K) :
    WidthBounded (gridWidth D K) (Method.ask (R := OpRet ℚ) (.add a b))
      (GridBound D (M+N)) := by
  have hwa := gridWidth_of (ha.mono dvd_rfl (by omega : M ≤ K)) hD
  have hwb := gridWidth_of (hb.mono dvd_rfl (by omega : N ≤ K)) hD
  exact (widthBounded_ask _ (.add a b) ⟨hwa,hwb⟩ rfl).mono
    (fun _ h => h.symm ▸ ha.add hb)

-- Sketch: Exact same-grid subtraction uses the same allowance.
theorem gridSub (ha : GridBound D M a) (hb : GridBound D N b) (hD : 0 < D)
    (hK : M+N ≤ K) :
    WidthBounded (gridWidth D K) (Method.ask (R := OpRet ℚ) (.sub a b))
      (GridBound D (M+N)) := by
  have hwa := gridWidth_of (ha.mono dvd_rfl (by omega : M ≤ K)) hD
  have hwb := gridWidth_of (hb.mono dvd_rfl (by omega : N ≤ K)) hD
  exact (widthBounded_ask _ (.sub a b) ⟨hwa,hwb⟩ rfl).mono
    (fun _ h => h.symm ▸ ha.sub hb)

/-- Pointwise signed common-grid vector bound. -/
def VectorGrid {n : ℕ} (D M : ℕ) (v : Vector ℚ n) : Prop :=
  ∀ i : Fin n, GridBound D M (v[i.val])

namespace VectorGrid

variable {n : ℕ} {v : Vector ℚ n}

-- Sketch: Every vector cell inherits the widened common bound.
theorem mono (h : VectorGrid D M v) (hm : M ≤ N) : VectorGrid D N v :=
  fun i => (h i).mono dvd_rfl hm

-- Sketch: A vector set changes exactly the selected indexed cell.
theorem set (h : VectorGrid D M v) (i : Fin n) (ha : GridBound D M a) :
    VectorGrid D M (v.set i.val a) := by
  intro j
  change GridBound D M (Method.readVector (v.set i.val a) j)
  rw [Method.readVector_set]
  by_cases hj : j = i
  · simpa [hj] using ha
  · simpa [Function.update_of_ne hj, Method.readVector] using h j

-- Sketch: The initialized vector has pointwise checked entries.
theorem ofFn (f : Fin n → ℚ) (h : ∀ i, GridBound D M (f i)) :
    VectorGrid D M (Vector.ofFn f) := by
  intro i; simpa using h i

-- Sketch: Each replicated zero retains its common denominator.
theorem zero (n D : ℕ) : VectorGrid D 0 (Vector.replicate n (0 : ℚ)) := by
  intro i; simpa using GridBound.zero D 0

end VectorGrid

-- Sketch: Each sum step adds at most M to the magnitude bound,
-- retaining the common denominator. The full length fixes a
-- uniform bound for every intermediate accumulator.
theorem gridSum {X : Type} (xs : List X) (f : X → ℚ) (h : ∀ x, GridBound D M (f x))
    (hD : 0 < D) :
    WidthBounded (gridWidth D (xs.length*M))
      (xs.foldlM (fun a x => Method.ask (R := OpRet ℚ) (.add a (f x))) 0)
      (GridBound D (xs.length*M)) := by
  simpa only [Nat.zero_add] using
    (RatBounded.foldCount (P := OpWidth (gridWidth D (xs.length*M)))
      (inv := fun j a => GridBound D (j*M) a) xs.length 0 xs (by simp)
      (fun j hj a x ha => (gridAdd ha (h x) hD (by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))).mono
        (fun y hy => by simpa [Nat.succ_mul] using hy))
      (a := (0 : ℚ)) (by simpa using GridBound.zero D 0))

end BlockFlow.Spec
