import BlockFlow.Impl.Finite.AttemptRep
import BlockFlow.Impl.Finite.ResidualSettings

/-!
# Interface for a funded finite attempt

Separate the mathematical description of the inputs from the
witnesses used to justify success. The actual algorithm receives
only primitive words, the three check thresholds and the tape.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Rbcd.SaddleSystem
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Gen.NaturalSampler
open BlockFlow.Algo Finset

structure AttemptSpec (S : SaddleSystem) (D : ℕ) where
  a : ScalarData S
  d : SysData ℝ S.N S.p S.q
  R : ℝ
  k : ℕ
  g : ℕ
  n : ℕ
  s : ℕ
  U : ℝ
  Bmin : ℝ
  Bmax : ℝ
  η : ℝ
  K : ℕ

namespace AttemptSpec

variable {S : SaddleSystem} {D : ℕ} (c : AttemptSpec S D)

noncomputable def θ := ScalarData.margin c.U c.s c.Bmin c.Bmax

noncomputable def τ := residualSlack c.a c.U c.s c.Bmin c.Bmax c.η

abbrev Tape (D : ℕ) := List (Fin D × Fin D)

noncomputable def input (xs : Tape D) :=
  attemptInput c.a c.d c.R c.k c.g c.n c.U c.s c.Bmin c.Bmax c.θ c.η c.τ xs

noncomputable def accepts (xs : Tape D) := (Attempt.result (c.input xs)).2

noncomputable def answer (xs : Tape D) :=
  decoded c.n (coordinates S (Attempt.result (c.input xs)).1)

/-- Public magnitude and grid bounds, independent of the solution. -/
structure Sized : Prop where
  rep : c.d.Rep S
  scale : 2 ≤ c.R
  positive : 1 ≤ c.U
  dimension : (S.N : ℝ) + S.p ≤ c.U
  upper : c.U ≤ dyadicScale c.R ^ (c.k + 20)
  sparse : (c.s : ℝ) ≤ dyadicScale c.R ^ (c.k + 2)
  row : ∀ i, ∑ j, |S.M i j| ≤ c.s
  support : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ c.s
  one : 1 ≤ (c.s : ℝ)
  step : 1 / dyadicScale c.R ^ 85 ≤ c.a.h
  small : c.a.h ≤ 15
  bounds : c.a.Bounds c.Bmin c.Bmax
  lower : 1 / dyadicScale c.R ^ (c.k + 10) ≤ c.Bmin
  ceiling : c.Bmax ≤ dyadicScale c.R ^ 87
  tolerance : 1 / dyadicScale c.R ^ (5 * c.k + 201) ≤ c.η
  grid : blockGridMin c.R c.k ≤ c.n
  limit : c.n ≤ BlockFlow.Ipm.GridTrim.gridAt c.R c.g

variable [NeZero D]

/-- The solution and response witnesses appear only in the proof.
The primal and price start at zero. -/
structure Funded (rs : Fin S.N → ℝ) (vs : Fin S.p → ℝ) (ε ζ : ℝ) : Prop extends c.Sized where
  solution : S.IsSolution rs vs
  initial : Initial S rs vs c.U
  error : 1 / dyadicScale c.R ^ (33 * c.k + 1366) ≤ ε
  budget : TrialBudget S c.U c.s (c.a.priceBound (cutoff c.U))
    (c.a.radius c.U c.s c.Bmin c.Bmax) (c.a.lipschitz c.U c.s c.Bmin c.Bmax)
    c.η ζ ε c.s D c.K
  responses : ∃ resp : (Fin S.N → ℝ) → (Fin S.p → ℝ) → Fin S.q → Fin S.N → ℝ,
    ∀ r v, S.Dom r → ∀ i, S.IsBlockResponse r v i (resp r v i)

-- Sketch: The same grid pays for the final guard and threshold.
omit [NeZero D] in
theorem residual (h : c.Sized) :
    ResidualBudget c.a c.n c.U c.θ c.η c.τ (blockMagnitude c.R c.k) :=
  residualBudget_public c.a h.scale h.positive h.upper h.dimension (Nat.cast_nonneg _)
    h.sparse h.step h.small h.bounds h.lower h.ceiling h.tolerance h.grid

-- Sketch: The represented check uses precisely these thresholds.
theorem sound (h : c.Sized) (xs : Tape D) :
    c.accepts xs = true → Passes S c.η (c.answer xs) :=
  attempt_sound c.a h.rep c.R c.k c.g (zero_lt_one.trans_le h.positive)
    (Nat.cast_nonneg _) c.Bmin c.Bmax (c.residual h) xs

end AttemptSpec

end BlockFlow.Impl.Finite
