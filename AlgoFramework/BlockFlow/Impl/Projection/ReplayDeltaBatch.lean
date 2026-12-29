import BlockFlow.Impl.Projection.ReplayDeltaWord
import BlockFlow.Impl.Projection.RationalUpdateBound

/-! # Whole matching delta pass

Every record's difference uses the immutable old projection. The
shared magnitude and denominator envelope covers the difference,
raw half-amount and final product for every matching record.
-/

namespace BlockFlow.Impl.Projection.ReplayWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen

variable {n E F M Z A K : Nat}

-- Sketch: Dividing the amount by two adds a grid factor of two,
-- and subtracting the old coordinates doubles their magnitude.
-- Their product uses the common accumulator denominator.
theorem delta_grid (p : Fin n → ℚ) (e : Edge ℚ n)
    (hp : ∀ u, GridBound F Z (p u)) (he : GridBound E M e.amount) :
    GridBound (E*2*F) (2*M*Z) (delta p e) := by
  have hh : GridBound (E*2) M (e.amount/2) := by
    refine ⟨he.1.div_nat 2,?_⟩
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℚ) ≤ 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans he.2
  have hd : GridBound F (2*Z) (p e.head-p e.tail) := by
    simpa [two_mul] using (hp e.head).sub (hp e.tail)
  unfold delta
  convert hh.mul hd using 1 <;> ring

-- Sketch: The row controller's result list has exactly the given
-- header order. Apply each record's exact three-call proof at
-- the common width.
theorem batch_exact (p : Fin n → ℚ) (es : List (Edge ℚ n))
    (hA : 0 < A) (hdiv : E*2*F ∣ A)
    (hM : M ≤ K) (hZ : 2*Z ≤ K) (hprod : 2*M*Z ≤ K)
    (hp : ∀ u, GridBound F Z (p u)) (he : ∀ e ∈ es, GridBound E M e.amount) :
    (ReplayDelta.output (input (2^(gridWidth A K+1)) p es)).2 =
      es.map (fun e => (1,encode (delta p e))) := by
  have hFd : F ∣ A := (dvd_mul_left _ _).trans hdiv
  have hEd : E ∣ A := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdiv)
  rw [ReplayDelta.output,RowBatch.output_rows _ _ _ _ _ (by simp [input,env])]
  apply List.ext_getElem
  · simp [input,env]
  · intro i hi hj
    have h : i < es.length := by simpa using hj
    let e := es[i]
    have hr := he e (List.getElem_mem h)
    have hh := gridWidth_of ((hp e.head).mono hFd (by omega : Z ≤ K)) hA
    have ht := gridWidth_of ((hp e.tail).mono hFd (by omega : Z ≤ K)) hA
    have hdif : GridBound F (2*Z) (p e.head-p e.tail) := by
      simpa [two_mul] using (hp e.head).sub (hp e.tail)
    have hd := gridWidth_of (hdif.mono hFd hZ) hA
    have hamount := gridWidth_of (hr.mono hEd hM) hA
    have hz := gridWidth_of ((delta_grid p e hp hr).mono hdiv hprod) hA
    simp only [List.getElem_map,List.getElem_range]
    exact row_exact p es i h hh ht hd hamount hz

end BlockFlow.Impl.Projection.ReplayWords
