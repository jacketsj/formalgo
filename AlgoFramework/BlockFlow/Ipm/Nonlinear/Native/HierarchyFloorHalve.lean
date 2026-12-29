import BlockFlow.Ipm.Nonlinear.Native.HierarchyFloorGrow

/-! # Native integer bracket refinement

The lower endpoint and interval width remain exact integral reals.
At each positive power-of-two width, the native comparison selects
the half containing the target on a half-open interval. Width one
identifies the floor even for negative and exact-integer targets.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor

open Engine NativeReal LocalCode RegisterProgram

noncomputable def nextLo (z : ℝ) (lo : ℤ) (k : ℕ) : ℤ :=
  if z < (lo:ℝ)+(2:ℝ)^k then lo else lo+2^k

variable {b D k : ℕ} {x : ℝ} {lo : ℤ} {v : Bank}

-- Sketch: The first division halves a positive dyadic width exactly.
-- The native less flag has value one on the left half and zero on
-- the right half; subtract from one to select the new lower endpoint.
private theorem Bracket.step (h : Bracket b D x lo (k+1) v) :
    Bracket b D x (nextLo ((D:ℝ)*x) lo k) k (RegisterProgram.run halve v) := by
  have hhalf : (2:ℝ)^(k+1)/2=2^k := by rw [pow_succ]; ring
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp [halve,Step.run,Step.target,Step.value,evalOp,h.input.budget,h.input.denom,
      h.input.point,h.scaled,h.lower,h.width,h.one,h.two,hhalf]
  by_cases hm : (D:ℝ)*x < (lo:ℝ)+(2:ℝ)^k <;> simp [nextLo,hm,Int.cast_add,Int.cast_pow]

-- Sketch: Choosing the left half leaves the lower endpoint fixed;
-- choosing the right half adds one half-width. In either case the
-- half-open interval still contains the scaled input.
private theorem nextLo_bounds {z : ℝ} (hl : (lo:ℝ) ≤ z) (hu : z < (lo:ℝ)+(2:ℝ)^(k+1)) :
    (nextLo z lo k:ℝ) ≤ z ∧ z < (nextLo z lo k:ℝ)+(2:ℝ)^k := by
  by_cases hm : z < (lo:ℝ)+(2:ℝ)^k
  · simpa [nextLo,hm] using And.intro hl hm
  · simp only [nextLo,if_neg hm,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
    rw [pow_succ] at hu
    constructor <;> linarith

-- Sketch: The physical loop checks width equal to one. At every
-- earlier exponent this check fails, and the six-instruction body
-- halves the width. The terminal unit interval identifies the floor.
theorem Bracket.runs (h : Bracket b D x lo k v)
    (hl : (lo:ℝ) ≤ (D:ℝ)*x) (hu : (D:ℝ)*x < (lo:ℝ)+(2:ℝ)^k) :
    ∃ u, LocalCode.Runs halveLoop v u (7*k+1) ∧ Bracket b D x ⌊(D:ℝ)*x⌋ 0 u := by
  induction k generalizing lo v with
  | zero =>
    have hlo : ⌊(D:ℝ)*x⌋ = lo := Int.floor_eq_iff.mpr ⟨hl,by simpa using hu⟩
    have he : v 6 = v 8 := by rw [h.width,h.one,pow_zero]
    exact ⟨v,LocalCode.stop 6 8 _ he,hlo.symm ▸ h⟩
  | succ k ih =>
    have he : v 6 ≠ v 8 := by
      rw [h.width,h.one,pow_succ]
      have hpow : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      linarith
    obtain ⟨hlo,hhi⟩ := nextLo_bounds hl hu
    obtain ⟨u,hu',hs⟩ := ih h.step hlo hhi
    refine ⟨u,?_,hs⟩
    rw [show 7*(k+1)+1 = 6+(7*k+1)+1 by omega]
    exact LocalCode.more he (emit_runs halve v) hu'

end BlockFlow.Ipm.Nonlinear.Native.HierarchyFloor
