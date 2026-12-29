import BlockFlow.Rbcd.BlockSolver.Lipschitz
import BlockFlow.Rbcd.BlockSolver.Strong

/-! # A domain separator and a fully specified probe

Test the finitely many barrier coordinates before the residual is
evaluated. Cut on the first violated lower bound.
-/
namespace BlockFlow.Rbcd.BlockSolver

open Finset Metric Ellipsoid.Solver
open scoped RealInnerProductSpace

variable (S : SaddleSystem) (i : Fin S.q)

noncomputable def bad (x : Space S i) :=
  univ.filter fun c : Fiber S i => x (.inr c) ≤ S.lo c.val

noncomputable def domain (x : Space S i) : Option (Space S i) :=
  if h : (bad S i x).Nonempty then
    some (EuclideanSpace.single (.inr ((bad S i x).min' h)) (-1))
  else none

-- Sketch: Every interior point lies strictly on the side of the
-- hyperplane that increases the first violated coordinate.
theorem separate (x : Space S i) :
    match domain S i x with
    | none => Interior S i x
    | some a => a ≠ 0 ∧ ∀ z, Interior S i z → ⟪a,z-x⟫ ≤ 0 := by
  unfold domain
  by_cases h : (bad S i x).Nonempty
  · rw [dif_pos h]
    let c := (bad S i x).min' h
    have hc : x (.inr c) ≤ S.lo c.val := (mem_filter.mp (min'_mem _ h)).2
    constructor
    · simp
    · intro z hz
      have hh := hz c
      change ⟪EuclideanSpace.single (.inr c) (-1 : ℝ),z-x⟫ ≤ 0
      simp [EuclideanSpace.inner_single_left]
      linarith
  · rw [dif_neg h]
    intro c
    exact lt_of_not_ge fun he => h ⟨c, mem_filter.mpr ⟨mem_univ _,he⟩⟩

noncomputable def probe (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (R ω : ℝ) :
    ProbeData (Space S i) where
  center := 0
  radius := R
  tolerance := ω
  domain := domain S i
  gradient := residual S i r v

end BlockFlow.Rbcd.BlockSolver
