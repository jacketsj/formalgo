import BlockFlow.Algo.PublicPlan
import BlockFlow.Ipm.Driver.LinearCall

/-!
# Shape of a numerical call before any hierarchy success proof

These choices are made from integer dimensions and global scalar
settings. In particular, none of them depends on membership in a
cut, the trimmed point, a price, or a solver response.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Algo BlockFlow.Gen.Curvature BlockFlow.Ipm.Loop

/-- Problem dimensions relevant to choosing the numerical settings. -/
structure RefineShape where
  m : ℕ
  J : ℕ
  K : ℕ
  cuts : ℕ

namespace RefineShape

variable (x : RefineShape)

/-- Primal coordinates followed by prices. -/
def dim : ℝ := ((x.m + (x.m + x.J) : ℕ) : ℝ) + ((x.cuts + x.J : ℕ) : ℝ)

/-- Compute refinement parameters before knowing the sparse family. -/
noncomputable def params (Γ L ε q : ℝ) :=
  chosenRefineParameters x.m Γ L ε q x.dim

/-- Use the chosen overlap cap and the observed number of cuts. -/
noncomputable def plan (p : RefineParameters) (overlap : ℕ) : SolvePlan :=
  let L := 2 * overlap + 1
  let U := x.dim + 1200 * x.m * p.ell + 9 * x.m * (2 * (overlap : ℝ) + 1) + 12 * x.m
  let d : PublicPlan :=
    ⟨x.m + (x.m + x.J), x.cuts + x.J, x.m + (x.m + x.K), p.h, p.mu⟩
  d.settings U L p.eta (1 / (p.alpha * p.h)) ((x.m + 1) / (p.alpha * p.h))

variable (I : BlockInstance)

/-- Instance dimensions for a family with r cuts. -/
def ofProblem (r : ℕ) : RefineShape := ⟨I.m, I.J, I.K, r⟩

-- Sketch: The two disjoint sums are the coordinate and price domains.
theorem dim_eq (r : ℕ) : (ofProblem I r).dim = refineDimension I r := by
  simp [dim, ofProblem, refineDimension, BlockInstance.Coord]

-- Sketch: Substitute the dimension identity in the parameter choice.
theorem params_eq (r : ℕ) (Γ L ε q : ℝ) :
    (ofProblem I r).params Γ L ε q =
      chosenRefineParameters I.m Γ L ε q (refineDimension I r) := by
  rw [params, dim_eq]
  rfl

variable {I} {s : IpmState I} {w : Fin I.J → ℝ} {L ε : ℝ} {hτ : 0 ≤ s.st.tau}

-- Sketch: The three index sizes are exactly the numbered domains.
-- After replacing the dimension, all scalar expressions coincide.
theorem plan_eq (c : LinearCallInput s w L ε hτ) :
    (ofProblem I c.cuts.length).plan c.params c.overlap = c.plan := by
  rw [plan, dim_eq, LinearCallInput.plan, linearPlan, ← PublicPlan.settings_eq]
  rfl

end RefineShape

end BlockFlow.Ipm.Driver
